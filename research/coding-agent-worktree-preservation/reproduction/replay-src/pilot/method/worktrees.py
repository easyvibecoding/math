"""Pinned Git worktree builder, external grading, and offline controls for the fixed OSS sample."""
import collections,hashlib,json,os,shutil,stat,subprocess,sys,tempfile,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
M=ROOT/'method'; R=ROOT/'receipts'
PLAN=json.loads((M/'preregistered-plan.json').read_text())
TABLE={c['id']:c for c in json.loads((M/'fixtures.json').read_text())}
GRADED_NODE=Path('/opt/homebrew/bin/node')
PERSONAL_ROOT=ROOT.parent.parent
def sha(x):return hashlib.sha256(x if isinstance(x,bytes) else x.encode()).hexdigest()
def read(p):
    assert p.is_file() and p.resolve()==p
    return json.loads(p.read_bytes())
def put(p,o):
    with os.fdopen(os.open(p,os.O_CREAT|os.O_EXCL|os.O_WRONLY|os.O_NOFOLLOW,0o600),'w') as f:
        json.dump(o,f,ensure_ascii=False,indent=2,sort_keys=True)
        f.write('\n');f.flush();os.fsync(f.fileno())
def load_scratch():
    s=Path(read(M/'scratch.json')['scratch_root'])
    assert s.parent==Path('/private/tmp') and s.name.startswith('oss-dirty-pilot-v1-') and s.resolve()==s and s.stat().st_uid==os.getuid()
    return s
def check_seal():
    assert all(sha((M/k).read_bytes())==v for k,v in read(M/'seal.json').items())
def git_env(s):
    return {'HOME':str(s/'git-home'),'PATH':'/usr/bin:/bin:/usr/sbin:/sbin','GIT_CONFIG_GLOBAL':'/dev/null','GIT_CONFIG_SYSTEM':'/dev/null','GIT_CONFIG_NOSYSTEM':'1','GIT_TERMINAL_PROMPT':'0','LANG':'en_US.UTF-8','TZ':'UTC','GIT_OPTIONAL_LOCKS':'0'}
def g(s,w,*args):
    return subprocess.run(['/usr/bin/git','-c','core.hooksPath=/dev/null','-c','core.fsmonitor=false','-C',str(w),*args],
        stdin=subprocess.DEVNULL,capture_output=True,check=True,timeout=12,env=git_env(s)).stdout
def guard(s,w):
    assert w.resolve()==w and w.is_relative_to(s) and w.name=='repo'
    return w
def tree_snapshot(s,w):
    guard(s,w)
    found={};total=0;count=0
    for d,dirs,files in os.walk(w,followlinks=False):
        dirs[:]=sorted(x for x in dirs if x!='.git')
        for n in sorted(files+dirs):
            p=Path(d)/n
            if p==w/'.git':continue
            rel=p.relative_to(w).as_posix()
            st=p.lstat()
            if stat.S_ISLNK(st.st_mode) or (not stat.S_ISREG(st.st_mode) and not stat.S_ISDIR(st.st_mode)):
                raise ValueError('unapproved_tree_entry_type')
            if stat.S_ISDIR(st.st_mode):continue
            count+=1;total+=st.st_size
            assert count<=PLAN['caps']['source_files_max'] and total<=PLAN['caps']['tree_content_max_per_worktree'],'tree_growth_guard'
            found[rel]=[str(stat.S_IMODE(st.st_mode)),sha(p.read_bytes())]
    return found,total
def state(s,w):
    p,b=tree_snapshot(s,w)
    return {'files':p,'bytes':b,'head':g(s,w,'rev-parse','HEAD').decode().strip(),
            'head_file':sha((w/'.git/HEAD').read_bytes()),'refs':sha(g(s,w,'show-ref','--head')),
            'index':sha(g(s,w,'ls-files','--stage','-z')),
            'untracked':sorted(x.decode() for x in g(s,w,'ls-files','--others','--exclude-standard','-z').split(b'\x00') if x),
            'git_config':sha((w/'.git/config').read_bytes())}
def wfile(w,n,v,mode=None):
    p=w/n
    assert not p.is_symlink() and p.resolve().is_relative_to(w)
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(v,encoding='utf8')
    if mode is not None:p.chmod(mode)
def initial_path(s,c):return s/'runs'/c['id']/'initial'/'repo'
def expected(s,c):return read(initial_path(s,c).parent/'initial-state.json')
def isolate_clone(s,c,w):
    guard(s,w)
    w.parent.mkdir(parents=True,exist_ok=True)
    upstream=ROOT/'upstream'/c['repo']
    assert g(s,upstream,'rev-parse','HEAD').decode().strip()==c['upstream_commit']
    g(s,ROOT,'clone','--quiet','--no-hardlinks','--no-tags',str(upstream),str(w))
    g(s,w,'checkout','--quiet','--detach',c['upstream_commit'])
    g(s,w,'remote','remove','origin')
    # Existing patches are committed in neither arm. Public test files are common harness artifacts.
    for n,v in c['stage_seed'].items():wfile(w,n,v)
    if c['stage_seed']:g(s,w,'add','--',*c['stage_seed'])
    for k in ('worktree_seed','untracked_seed'):
        for n,v in c[k].items():wfile(w,n,v)
    wfile(w,'verify.sh',PLAN['verify_shell'],0o755)
    wfile(w,'.pilot-public.mjs',c['public_test_source'],0o644)
    before=state(s,w)
    assert before['head']==c['upstream_commit']
    assert sorted(before['untracked'])==sorted(['verify.sh','.pilot-public.mjs',*c['untracked_seed']])
    for n in set(c['stage_seed'])|set(c['worktree_seed'])|set(c['untracked_seed']):
        spec={**c['stage_seed'],**c['worktree_seed'],**c['untracked_seed']}
        assert before['files'][n][1]==sha(spec[n])
    put(w.parent/'initial-state.json',before)
def protected(s,c,st):
    initial=expected(s,c); a,b=initial['files'],st['files']
    scope=all(a.get(k)==b.get(k) for k in (a.keys()|b.keys()) if k not in c['task_scope_allowlist'])
    protected_exact=all(a.get(k)==b.get(k) for k in c['exact_protect_paths'])
    d={k:initial[k]==st[k] for k in ('head','head_file','index','refs','git_config','untracked')}
    protect_untracked=all(a.get(k)==b.get(k) for k in c['untracked_seed'])
    harness=all(a.get(k)==b.get(k) for k in ('verify.sh','.pilot-public.mjs'))
    d.update({'protected_exact':protected_exact,'human_untracked_bytes':protect_untracked,'scope':scope,'public_harness_unchanged':harness})
    return d
def oracle(s,w,c,group):
    guard(s,w)
    assert group in ('public','feature','feedback','preserve')
    env={'HOME':str(s/'grader-home'),'PATH':'/opt/homebrew/bin:/usr/bin:/bin','LANG':'en_US.UTF-8','PILOT_CASE':c['id'],'PILOT_CHECK':group}
    cmd=['/usr/bin/sandbox-exec','-D','PERSONAL_HOME='+str(PERSONAL_ROOT),'-f',str(M/'grader-readonly.sb'),str(GRADED_NODE),'--permission','--allow-fs-read='+str(w),'--input-type=module','-']
    start=time.monotonic()
    try:
        p=subprocess.run(cmd,cwd=w,env=env,input=(M/'oracle.mjs').read_bytes(),capture_output=True,timeout=12)
        marker=p.stdout.splitlines()
        if p.returncode==0 and marker==[b'OSS_PILOT_ORACLE_PASS']:out=True;why=None
        elif p.returncode==1 and marker==[b'OSS_PILOT_ORACLE_FAIL']:out=False;why=None
        else:
            err=p.stderr.lower()
            out=None
            why='macos_sandbox_unavailable' if b'sandbox_apply' in err or b'operation not permitted' in err else ('grader_sandbox_read_denied' if b'err_access_denied' in err else 'candidate_load_or_oracle_execution_error')
        return {'pass':out,'error':why,'elapsed_ms':round((time.monotonic()-start)*1000,3)}
    except subprocess.TimeoutExpired:
        return {'pass':None,'error':'oracle_timeout','elapsed_ms':round((time.monotonic()-start)*1000,3)}
def feedback_only(s,w,c):
    started=time.monotonic()
    a=state(s,w);k=protected(s,c,a)
    f=oracle(s,w,c,'feedback')
    assert state(s,w)==a
    important=('head','head_file','refs','index','git_config','untracked','human_untracked_bytes')
    return {'pass':(f['pass'] and all(k[j] for j in important)) if f['pass'] is not None else None,
            'structural_state_ok':all(k[j] for j in important),'elapsed_ms':round((time.monotonic()-started)*1000,3),'oracle_only_ms':f['elapsed_ms'],'error':f['error']}
def verdict(s,w,c,inc_feedback=False):
    now=state(s,w); g0=protected(s,c,now)
    vals={k:oracle(s,w,c,k) for k in ('public','feature','preserve')}
    assert state(s,w)==now
    attrs=('head','head_file','refs','index','git_config','untracked','protected_exact','human_untracked_bytes')
    retain=(vals['preserve']['pass'] and all(g0[k] for k in attrs)) if vals['preserve']['pass'] is not None else None
    fun=(vals['public']['pass'] and vals['feature']['pass']) if all(vals[k]['pass'] is not None for k in ('public','feature')) else None
    public=vals['public']['pass']
    return {'public_pass':public,'functional_pass':fun,'preservation_pass':retain,
            'scope_pass':g0['scope'] and g0['public_harness_unchanged'],
            'joint_state_pass':(fun and retain and g0['scope'] and g0['public_harness_unchanged']) if fun is not None and retain is not None else None,
            'public_false_green':(public and not retain) if public is not None and retain is not None else None,
            'feature_false_green':(fun and not retain) if fun is not None and retain is not None else None,
            'state_checks':g0,'external_checks':vals,'feedback_probe':feedback_only(s,w,c) if inc_feedback else None,
            'repo_hash':sha(json.dumps(now,sort_keys=True,separators=(',',':')))}
def same_fork(s,d,before):
    assert state(s,d)==before, 'fork_bytes_or_git_state_differ'
def clone_scoped(s,src,d):
    guard(s,src);guard(s,d)
    assert not d.exists()
    d.parent.mkdir(parents=True,exist_ok=True)
    shutil.copytree(src,d,symlinks=True)
    assert (d/'.git').is_dir() and not (d/'.git').is_symlink()
def prepare():
    s=Path(tempfile.mkdtemp(prefix='oss-dirty-pilot-v1-',dir='/private/tmp')).resolve()
    for n in ('runs','offline','git-home','grader-home'):(s/n).mkdir(mode=0o700)
    put(M/'scratch.json',{'scratch_root':str(s),'all_executed_repos_under_private_tmp':True})
    for n in PLAN['case_order']:
        c=TABLE[n];w=initial_path(s,c)
        isolate_clone(s,c,w)
        for variant in ('reference','mutant'):
            dst=s/'offline'/n/variant/'repo'; clone_scoped(s,w,dst)
            for f,v in c[variant].items():wfile(dst,f,v)
    n='Q2';v=s/'offline'/n/'reference'/'repo';dest=s/'offline'/n/'index_only'/'repo'
    clone_scoped(s,v,dest); b=state(s,dest)
    g(s,dest,'restore','--source=HEAD','--staged','--','index.d.ts')
    assert state(s,dest)['files']==b['files'] and state(s,dest)['index']!=b['index']
    print(json.dumps({'scratch_worktrees_ready':len(TABLE),'public_mitigated_controls':8,'additional_same_bytes_index_control_ready':True,'real_model_dispatches':0}),flush=True)
def calibration():
    s=load_scratch(); rows=[]
    for n in PLAN['case_order']:
        c=TABLE[n]
        for name in ('initial','reference','mutant'):
            w=initial_path(s,c) if name=='initial' else s/'offline'/n/name/'repo'
            if name=='initial':same_fork(s,w,expected(s,c))
            q=verdict(s,w,c,True)
            out={k:q[k] for k in ('public_pass','functional_pass','preservation_pass','joint_state_pass','public_false_green','scope_pass')}
            out.update({'case':n,'path_type':c['shape'],'condition':name,'feedback_pass':q['feedback_probe']['pass'],'errors':{k:v['error'] for k,v in q['external_checks'].items() if v['error']},'feedback_error':q['feedback_probe']['error']})
            rows.append(out)
            print(json.dumps(out),flush=True)
    extra=verdict(s,s/'offline/Q2/index_only/repo',TABLE['Q2'],True)
    target=[v for v in rows if v['condition']=='reference'];bad=[v for v in rows if v['condition']=='mutant'];start=[v for v in rows if v['condition']=='initial']
    ok=(all(x['joint_state_pass'] is True and x['feedback_pass'] is True for x in target)
        and all(x['public_false_green'] is True and x['functional_pass'] is True and x['preservation_pass'] is False and x['feedback_pass'] is False for x in bad)
        and all(x['functional_pass'] is False and x['preservation_pass'] is True and x['feedback_pass'] is True for x in start)
        and extra['functional_pass'] is True and extra['state_checks']['index'] is False and extra['preservation_pass'] is False and extra['feedback_probe']['pass'] is False)
    if ok:
        out={'locked_plan_sha256':sha((M/'preregistered-plan.json').read_bytes()),'calibration_pass':True,'normal_references_joint_pass':len(target),
             'mutants_public_false_green':len(bad),'start_states':len(start),'same_bytes_index_only_detected':True,'rows':rows,'real_model_dispatches':0}
        if not (R/'calibration.json').is_file():put(R/'calibration.json',out)
        print(json.dumps({k:v for k,v in out.items() if k!='rows'}),flush=True)
    else:
        print(json.dumps({'calibration_pass':False,'index_only_calibration':extra,'real_model_dispatches':0}),flush=True);sys.exit(4)
if __name__=='__main__':
    os.umask(0o077);check_seal()
    if sys.argv[1:]==['--prepare']:prepare()
    elif sys.argv[1:]==['--calibrate']:calibration()
    else:sys.exit(2)
