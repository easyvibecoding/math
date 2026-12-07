from fractions import Fraction as Q
from itertools import combinations, product, permutations

BASIC = (
 ('twisted', '012345', '6027461753', [-65,-121,129,105,138,-69,69,-142], [124,-11,26,-93,-25,66,9,104]),
 ('private-I', '7012743', '502645163', [131,51,58,-79,40,45,-124,-24], [63,119,-125,90,-128,-21,7,18]),
 ('private-II', '7012734', '502645163', [8,-36,81,35,37,26,146,-5], [-140,47,-3,64,18,22,105,149]),
)

def profile(words):
 E=set(); blocks={}
 for word in words:
  seq=list(map(int,word)); n=len(seq)
  for i,v in enumerate(seq):
   a,b=seq[i-1],seq[(i+1)%n]
   assert v not in (a,b) and a!=b
   key=tuple(sorted((v,b)))
   assert key not in E
   E.add(key)
   blocks.setdefault(v,[]).append(tuple(sorted((a,b))))
 assert all(len(p)==2 and set(p[0]).isdisjoint(p[1]) for p in blocks.values())
 return {v:tuple(sorted(z)) for v,z in blocks.items()},E

def cross(a,b,p):
 return (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])

def in_segment(a,b,p):
 return cross(a,b,p)==0 and all(min(a[i],b[i]) <= p[i] <= max(a[i],b[i]) for i in range(2))

def check_base(tag,red,blue,ms,bs):
 blocks,E=profile((red,blue)); n=len(ms)
 assert set(blocks)==set(range(n)) and len(set(ms))==n
 def pt(i,x): return (x,ms[i]*x+bs[i])
 def pair(i,j): return tuple(sorted((i,j)))
 intersections={ (i,j):pt(i,Q(bs[j]-bs[i],ms[i]-ms[j])) for i,j in combinations(range(n),2) }
 assert len(set(intersections.values()))==len(intersections)
 marked={e:intersections[e] for e in E}; segments={}
 for v,(a,b) in blocks.items():
  ar=sorted(marked[pair(v,w)][0] for w in a); br=sorted(marked[pair(v,w)][0] for w in b)
  if ar[0]>br[0]: ar,br=br,ar
  lo,hi=ar[-1],br[0]; assert lo<hi
  xs=[lo+(hi-lo)*Q(j,100) for j in range(1,100)]
  forbid={p[0] for e,p in intersections.items() if v in e}
  p,q=[x for x in xs if x not in forbid][:2]
  marked['pin1',v]=pt(v,p); marked['pin2',v]=pt(v,q)
  for j,blk in enumerate((a,b)):
   own={pair(v,w) for w in blk}|{('pin1',v),('pin2',v)}
   bounds=sorted(marked[key] for key in own)
   segments[v,j]=bounds[0],bounds[-1],own
 assert len(set(marked.values()))==len(marked)
 assert len({(a,b) for a,b,_ in segments.values()})==len(segments)
 for a,b,own in segments.values():
  assert len(own)==4
  assert all(in_segment(a,b,p)==(key in own) for key,p in marked.items())
 assert all(sum(k in own for _,_,own in segments.values())==2 for k in marked)
 print(f'{tag}: {len(marked)} points, {len(segments)} segments, {len(segments)*len(marked)} exact point/segment checks, all intersections generic')
 return blocks

def strip_blocks(paths, opposite, red_match=None, w=None):
 u,v=6,7
 out={}
 def put(line,a,b): out.setdefault(line,[]).append(tuple(sorted((a,b))))
 for idx,path in enumerate(paths):
  for pole,shortcuts in [(u,path[:2]),(v,path[-2:])]:
   if idx and pole==u and opposite[0]: shortcuts=shortcuts[::-1]
   if idx and pole==v and opposite[1]: shortcuts=shortcuts[::-1]
   for j,a in enumerate(shortcuts): out.setdefault(('tmp',pole,j),[]).append(a)
  for j,a in enumerate(path):
   put(a,path[j-2] if j>=2 else u,path[j+2] if j+2<len(path) else v)
 for pole in (u,v):
  for j in range(2): put(pole,*out.pop(('tmp',pole,j)))
 if w is None:
  cycle=paths[0]+paths[1]
  for i,a in enumerate(cycle): put(a,cycle[i-1],cycle[(i+1)%len(cycle)])
 else:
  for path in paths:
   for j,a in enumerate(path): put(a,path[j-1] if j else w,path[j+1] if j+1<len(path) else w)
  a,b=(paths[1][0],paths[1][-1]) if not red_match else (paths[1][-1],paths[1][0])
  put(w,paths[0][0],a); put(w,paths[0][-1],b)
 return {v:tuple(sorted(z)) for v,z in out.items()}

def isomorphic(A,B):
 av=sorted(A); bv=sorted(B)
 for reorder in permutations(bv):
  f=dict(zip(av,reorder))
  if all(tuple(sorted(tuple(sorted(f[x] for x in block)) for block in A[i])) == B[f[i]] for i in av):
   return True
 return False

found=[check_base(*z) for z in BASIC]
# For k=2 a three-tap path's second blue-link arrival order is swapped
# at the other pole, since its endpoint-neighbor lists are [a,b] and [b,c].
# Both cases at any given pole are obtained by choosing `opposite`; to
# impose different partitions of links, account for each strip's length parity.
for t in ((0,1),(1,0)):
 A=strip_blocks(([0,1,2],[3,4,5]),t)
 assert isomorphic(A,found[0])
for t in ((0,0),(1,1)):
 outcomes=[]
 for wmatch in (0,1):
  A=strip_blocks(([0,1,2],[3,4]),t,wmatch,5)
  hits=[name for name,b in zip(('I','II'),found[1:]) if isomorphic(A,b)]
  outcomes.append(hits)
 assert sorted(outcomes)==[['I'],['II']]
 print(f'one-private enumeration pole match {t}: {outcomes}')

# Refute the published seven-support obstruction using [3] determinant-sign constraints.
N=7; labels=range(N+1); triples=list(combinations(labels,3))
mask={t:1<<i for i,t in enumerate(triples)}
obs={i:((i^1,6),(4,5)) for i in range(4)}
obs.update({4:((0,2),(1,3)),5:((0,3),(1,2)),6:((0,2),(1,3))})
def red(m,b,basis):
 for pivot,(pm,pb) in sorted(basis.items(),reverse=True):
  if m & (1<<pivot): m,b=m^pm,b^pb
 return m,b

def add(m,b,basis):
 m,b=red(m,b,basis)
 if not m: return not b
 basis[m.bit_length()-1]=(m,b)
 return True

def det(a,b,c):
 return mask[tuple(sorted((a,b,c)))], (int(a>b)+int(a>c)+int(b>c))%2

def pair(a,b): return mask[min(a,b),max(a,b),N]

def expr(*xs):
 out=(0,0)
 for m,b in xs: out=(out[0]^m,out[1]^b)
 return out

basis={}
for i,(s,t) in obs.items():
 for a,b in product(s,t):
  eq=(mask[tuple(sorted((i,a,b)))]^pair(i,a)^pair(i,b)^(1<<(len(triples)+i)),int(a>b))
  assert add(*eq,basis)
checks=[]
for i in labels:
 for a,b,c,d in combinations([x for x in labels if x!=i],4):
  terms=(expr(det(i,a,b),det(i,c,d)),expr(det(i,a,c),det(i,b,d),(0,1)),expr(det(i,a,d),det(i,b,c)))
  checks.append(((i,a,b,c,d),expr(terms[0],terms[1]),expr(terms[0],terms[2])))

def solve(basis):
 focus=None; used=[]
 while True:
  unit=None
  for name,l1,l2 in checks:
   r1,r2=red(*l1,basis),red(*l2,basis)
   if (0,1) in (r1,r2): continue
   if r1==r2==(0,0): return False,used+[('contradiction',name)]
   if (0,0) in (r1,r2) or r1==r2:
    active=r1 if r1!=(0,0) else r2
    unit=(name,active)
    break
   focus=(name,r1)
  if unit is None: break
  name,(m,b)=unit
  assert add(m,1^b,basis)
  used.append(('forced',name))
 if focus is None: return True,used
 name,(m,b)=focus
 for bit in (0,1):
  br=basis.copy(); assert add(m,bit^b,br)
  possible,steps=solve(br)
  if possible: return True,used+[('branch',name,bit)]+steps
 return False,used+[('both branches impossible',name)]

possible,steps=solve(basis)
assert not possible
print(f'obstruction: 28 block comparisons; {len(checks)} necessary three-term disjunctions; {steps}')

# Independent tied-tap example. Precisely the direct-graph interpolation case:
# path U--D--V, with U,V fixed and ordinates -7,8 different from y0=2.
eps=Q(1,100); y0=2
u=(-7,1+eps*(-7-y0)); v=(8,1-eps*(8-y0))
a=Q(v[1]-u[1],v[0]-u[0]); b=u[1]-a*u[0]
shared=[(-1,0),(1,0),(2,10),(3,-10)]
ms=[Q(q-p,2) for p,q in shared]+[1/eps,-1/eps,1/a]
bs=[Q(q+p,2) for p,q in shared]+[y0-1/eps,y0+1/eps,-b/a]
check_base('tied-direct-path','0213','4056241536',ms,bs)

# Independent weighted mixed pair on seven shared supports. c=1/2 fails
# on (A0,B0,A1); c=-1/2 and the listed rational red-run gaps pass.
p=[0,Q(9,5),Q(57,5),Q(2,5),10,-2,1]; q=[0,1,2,-Q(1,2),Q(1,2),-100,100]
red='0315426'; blue='70128674385'
for word,redcolor in ((red,True),(blue,False)):
 for i,j in zip(word,word[1:]+word[:1]):
  i,j=int(i),int(j)
  if max(i,j)>=7: continue
  assert (abs(p[i]-p[j])<abs(q[i]-q[j])) if redcolor else (abs(q[i]-q[j])<abs(p[i]-p[j]))
eps=Q(1,10**6)
ms=[Q(a-b,2) for a,b in zip(q,p)]+[1/eps,-1/eps]
bs=[Q(a+b,2) for a,b in zip(q,p)]+[-1/eps-10,1/eps-20]
check_base('weighted-mixed','0315426','70128674385',ms,bs)
