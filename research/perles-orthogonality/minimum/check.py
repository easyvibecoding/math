"""Independent replay using the Python standard library and nauty's geng."""
import argparse
from collections import Counter
import hashlib
from itertools import combinations
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
EXPECTED_CATALOGUE_SHA256 = '78057cb44c36f84f30846f3f4df9741c325e0f21e575fcee4fd0b469973bb3f4'
EXPECTED_CORE_COUNTS = {n: count for n,count in zip(range(4,13),(0,0,0,0,0,0,5,9,57),strict=True)}
FORCED_EXTRA_CODE = 'K?ABEagE`gH`'


def require(guard, detail):
    if not guard:
        raise ValueError(detail)


def graph6(code):
    cells = [ord(c)-63 for c in code]
    n = cells[0]
    require(1 <= n <= 12 and all(0 <= c < 64 for c in cells), 'graph6 header/data')
    bits = [ (cell >> k) & 1 for cell in cells[1:] for k in range(5,-1,-1)]
    need = n*(n-1)//2
    require(len(bits)-5 <= need <= len(bits) and not any(bits[need:]), 'graph6 length')
    ns = [set() for _ in range(n)]
    for (a,b),present in zip(((a,b) for b in range(n) for a in range(b)), bits):
        if present:
            ns[a].add(b)
            ns[b].add(a)
    return tuple(frozenset(neighbours) for neighbours in ns)


def is_core(g):
    if min(map(len,g)) < 3:
        return False
    if any(len(g[a] & g[b]) > 1 for a,b in combinations(range(len(g)),2)):
        return False
    todo = [0]
    seen = {0}
    while todo:
        choices = g[todo.pop()]-seen
        seen.update(choices)
        todo.extend(choices)
    return len(seen)==len(g)


def cross(a,b):
    x,y,z=a
    u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def validate(g,rays,*,faithful):
    if len(rays)!=len(g) or any(len(v)!=3 or any(type(x) is not int for x in v) or not any(v)
                              for v in rays):
        return False
    for a,b in combinations(range(len(g)),2):
        if not any(cross(rays[a],rays[b])):
            return False
        edge=b in g[a]
        zero=dot(rays[a],rays[b])==0
        if edge and not zero or faithful and edge!=zero:
            return False
    return True


def parse_obstruction(s):
    n,m,*edges=s.split()
    n,m=int(n),int(m)
    endpoints={tuple(sorted(map(int,e.split('-')))) for e in edges}
    require(len(endpoints)==m and all(0 <= a < b < n for a,b in endpoints), 'bad catalogue line')
    return n,endpoints


def validate_obstruction(g,order,s):
    n,endpoints=parse_obstruction(s)
    require(len(order)==n and len(set(order))==n and all(type(x) is int and 0<=x<len(g) for x in order),
            'malformed obstacle injection')
    require(all(order[b] in g[order[a]] for a,b in endpoints),'injection misses an edge')


def successors(g):
    for a,b in combinations(range(len(g)),2):
        if g[a] & g[b]:
            continue
        w=len(g)
        g1=tuple(y|{w} if i in (a,b) else y for i,y in enumerate(g))+(frozenset((a,b)),)
        yield g1,(a,b)


def cover_extensions(g, options, d, context):
    if not d:
        return 1
    count=0
    for g1,(a,b) in successors(g):
        extended=[rays + [cross(rays[a],rays[b])] for rays in options]
        extended=[vectors for vectors in extended if validate(g1,vectors,faithful=True)]
        require(extended, ('uncovered rigid attachment',context,(a,b)))
        count+=cover_extensions(g1,extended,d-1,(*context,(a,b)))
    return count


def run(data, catalogue=None, geng=None):
    require(data['nauty']=='2.8.8','unexpected enumeration version')
    require(data['catalogue_sha256']==EXPECTED_CATALOGUE_SHA256,'unexpected catalogue hash')
    if catalogue is not None:
        blob=Path(catalogue).read_bytes()
        require(hashlib.sha256(blob).hexdigest()==EXPECTED_CATALOGUE_SHA256,'unrecognized catalogue')
        source=blob.decode().splitlines()
        require(all(source[int(l)-1]==s for l,s in data['catalogue_lines'].items()),'embedded catalogue mismatch')
    census={}
    kinds=Counter()
    rigid=Counter()
    for key,item in sorted(data['cores'].items()):
        n,i=map(int,key.split('-'))
        g=graph6(item['graph6'])
        require(len(g)==n and is_core(g),('not an admissible core',key))
        census.setdefault(n,{})[i]=item['graph6']
        kind=item['status']
        kinds[kind]+=1
        if kind=='obstruction':
            validate_obstruction(g,item['embedding'],data['catalogue_lines'][str(item['catalogue_line'])])
        elif kind=='forced_extra':
            require(item['graph6']==FORCED_EXTRA_CODE and item['pair']==[7,8],'unexpected forced-extra graph')
            require(8 not in g[7] and dot(item['vectors'][7],item['vectors'][8])==0,'failed forced-extra control')
            require(validate(g,item['vectors'],faithful=False),'broken edge-only witness')
        elif kind=='faithful':
            options=[item['vectors']]
            if 'alternate_vectors' in item:
                options.append(item['alternate_vectors'])
            require(all(validate(g,v,faithful=True) for v in options),('broken faithful core',key))
            for d in range(1,13-n):
                count=cover_extensions(g,options,d,(key,))
                require(item['rigid_attachment_counts'][str(d)]==count,'incorrect attachment count')
                rigid[d]+=count
        else:
            raise ValueError(kind)
    for n,count in EXPECTED_CORE_COUNTS.items():
        have=census.get(n,{})
        require(set(have)==set(range(count)) and len(set(have.values()))==count, ('bad census records',n))
        if geng is not None:
            result=subprocess.run([geng,'-q','-cf','-d3',str(n)],check=True,capture_output=True,text=True)
            require(Counter(result.stdout.splitlines())==Counter(have.values()),('geng differs',n))
    require(kinds==Counter(faithful=41,forced_extra=1,obstruction=29),'incorrect classification totals')
    require(rigid==Counter({1:96,2:648}),'incorrect attachment totals')
    return {'core_counts':EXPECTED_CORE_COUNTS,'classification':dict(kinds),'rigid_attachments':dict(rigid),
            'regenerated_census':geng is not None,'pinned_catalogue_checked':catalogue is not None}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--geng',required=True,help='path to geng from nauty 2.8.8')
    parser.add_argument('--catalogue',required=True,help='path to the pinned KS24 libstarstar.txt')
    args=parser.parse_args()
    data=json.loads((HERE/'certificate.json').read_text())
    print(json.dumps(run(data,args.catalogue,args.geng),indent=2,sort_keys=True))


if __name__=='__main__':
    main()
