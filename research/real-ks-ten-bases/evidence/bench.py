import subprocess,sys,json,hashlib,statistics
from pathlib import Path
from itertools import combinations
def parse(line):
    n,m,*s=line.split()
    e={tuple(sorted(map(int,x.split('-')))) for x in s}
    assert len(e)==int(m)
    return int(n),e
def load(p):return [parse(l) for l in Path(p).read_text().splitlines()]
def run(p,h,all_hits=False):
    r=subprocess.run(['./match',p,h,'all' if all_hits else 'first'],capture_output=True,text=True,check=True)
    hosts=load(h);pats=load(p)
    hits={}
    for l in r.stdout.splitlines():
        i,j,*img=map(int,l.split())
        n,ee=pats[j];m,hh=hosts[i]
        assert len(img)==len(set(img))==n and all(0<=a<m for a in img)
        assert all(tuple(sorted((img[a],img[b]))) in hh for a,b in ee)
        hits[str((i,j))]=img
    return dict(seconds=float(r.stderr),maps=hits)
def save(p,g):
    Path(p).write_text(''.join(str(n)+' '+str(len(es))+' '+' '.join(f'{i}-{j}' for i,j in sorted(es))+'\n' for n,es in g))
def main(up,stream,model):
    sys.path.insert(0,str(Path(model).resolve()));from verify import graph_edges
    save('d.txt',[(3*m,graph_edges(m)) for m in range(5,9)])
    save('stream.txt',[(25,{tuple(map(int,t.split('-'))) for t in l.split()[1:]}) for l in Path(stream).read_text().splitlines()])
    Path('legacy-plus-d.txt').write_bytes(Path(up).read_bytes()+Path('d.txt').read_bytes())
    r=dict(legacy_in_d=run(up,'d.txt',True),d_in_legacy=run('d.txt',up,True),d_in_d=run('d.txt','d.txt',True),d_in_stream=run('d.txt','stream.txt',True))
    assert set(r['d_in_d']['maps'])=={str((i,i)) for i in range(4)}
    def timed(i):return run([up,'legacy-plus-d.txt'][i],'stream.txt')
    warm=[timed(i) for i in (0,1)]
    times=[[],[]];delta=[]
    for k in range(6):
        pair={}
        for i in ([0,1] if k%2==0 else [1,0]):
            t=timed(i);times[i].append(t['seconds']);pair[i]=t['seconds'];assert t['maps']==warm[i]['maps']
        delta.append(pair[1]-pair[0])
    r.update(warmed_maps=[w['maps'] for w in warm],ordered_times=times,paired_delta=delta,paired_median_added_seconds=statistics.median(delta),stream_input_sha=hashlib.sha256(Path(stream).read_bytes()).hexdigest(),legacy_sha=hashlib.sha256(Path(up).read_bytes()).hexdigest(),legacy_count=len(load(up)),stream_count=len(load('stream.txt')))
    print(json.dumps(r,indent=2))
if __name__=='__main__':main(*sys.argv[1:])
