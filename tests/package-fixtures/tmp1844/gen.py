import random,sys,os
M=(1<<64)-1
PRE='''struct Inner {
  c: Box<u64>;
  v: Array<u64, 4>;
}

struct Node {
  a: u64;
  b: Box<u64>;
  arr: Box<Array<u64, 8>>;
  n: Box<Inner>;
}

fn make_inner(value: u64) -> result: Box<Inner> pure {
  let leaf = box_new::<u64>(value: value);
  let body = array_filled::<u64, 4>(value: value);
  let inner = Inner(c: move leaf, v: body);
  let boxed = box_new::<Inner>(value: move inner);
  return move boxed;
}

fn make(value: u64) -> result: Node pure {
  let leaf = box_new::<u64>(value: value);
  let cells = array_filled::<u64, 8>(value: value);
  let run = box_new::<Array<u64, 8>>(value: cells);
  let inner = make_inner(value: value);
  return Node(a: value, b: move leaf, arr: move run, n: move inner);
}

fn touch(x: &u64, seed: u64) -> result: u64 pure {
  if seed < 2_u64 {
    return seed;
  }
  let less = seed -wrap 1_u64;
  let least = seed -wrap 2_u64;
  let left = touch(x: x, seed: less);
  let right = touch(x: x, seed: least);
  return left +wrap right;
}

fn touch_run(x: &[u64]) -> result: u64 pure {
  return 1_u64;
}

fn touch_inner(x: &Inner) -> result: u64 pure {
  return touch(x: &x^.c.inner, seed: 4_u64);
}

fn read(x: &u64) -> result: u64 reads(x) {
  return x^;
}

fn sum(x: &[u64]) -> result: u64 reads(x) {
  let total = 0_u64;
  let count = x^.len;
  for (i in 0_u64..count) {
    set total = total +wrap x^[i];
  }
  return total;
}

fn read_inner(x: &Inner) -> result: u64 reads(x) {
  return x^.c.inner +wrap x^.v[1_u64];
}

fn same(x: u64, n: u64) -> result: Bool pure {
  return x == n;
}

fn count(x: &[u64]) -> result: u64 reads(x.len) {
  return x^.len;
}

'''
TOUCH={'U':('touch',', seed: 4_u64',3),'R':('touch_run','',1),'I':('touch_inner','',3)}
class G:
  def __init__(s,r): s.r=r; s.n=0
  def ref(s,k,sc):
    r=s.r; al=[n for n,kk in sc if kk==k]
    if al and r.random()<.3: return ('alias',r.choice(al))
    ins=[n for n,kk in sc if kk=='I']
    rt=r.choice('rq')
    if k=='I': return ('n',rt)
    if k=='R':
      lo=r.randrange(0,4); hi=r.randrange(lo,5)
      if ins and r.random()<.4: return ('iv',r.choice(ins),lo,hi)
      return ('arr',rt,lo,hi)
    if ins and r.random()<.5: return (r.choice(['ic','ie']),r.choice(ins))
    return (r.choice(['a','b','nc','ae']),rt)
  def block(s,sc,d,loop,m):
    r=s.r; sc=list(sc); out=[]
    for _ in range(m):
      x=r.random()
      if x<.32 or not sc:
        s.n+=1; k=r.choice('UUURRI'); n='v%d'%s.n
        out.append(('let',n,k,s.ref(k,sc))); sc.append((n,k))
      elif x<.42:
        n,k=r.choice(sc); out.append(('set',n,k,s.ref(k,sc)))
      elif x<.68: n,k=r.choice(sc); out.append(('touch',n,k))
      elif x<.76: n,k=r.choice(sc); out.append(('read',n,k))
      elif x<.80:
        c=[n for n,k in sc if k=='R']
        if c: out.append(('count',r.choice(c)))
      elif d<2 and x<.9:
        out.append(('if',loop if loop and r.random()<.6 else 'c',r.randrange(3),s.block(sc,d+1,loop,r.randrange(1,4)),s.block(sc,d+1,loop,r.randrange(1,4))))
      elif d<2:
        s.n+=1; i='k%d'%s.n
        out.append(('for',i,r.randrange(1,5),s.block(sc,d+1,i,r.randrange(1,5))))
    return out
def cu(b): # fresh-name env copy
  return dict(b)
def join(a,b): return {k:a[k]|b[k] for k in a if k in b}
def flow(st,env,row):
  for s in st:
    t=s[0]
    if t in('let','set'):
      e=s[3]; env[s[1]]=set(env[e[1]]) if e[0] in('alias','iv','ic','ie') else {e[1]}
    elif t=='read': row|=env[s[1]]
    elif t=='count': row|=env[s[1]]
    elif t=='if':
      a=dict(env); b=dict(env); flow(s[3],a,row); flow(s[4],b,row)
      for k in env: env[k]=a[k]|b[k]
    elif t=='for':
      while True:
        a=dict(env); flow(s[3],a,row); new={k:env[k]|a[k] for k in env}
        if new==env: break
        env.clear(); env.update(new)
def text(e):
  k=e[0]
  return {'alias':lambda:e[1],'n':lambda:'&%s^.n.inner'%e[1],'iv':lambda:'&%s^.v[%d_u64..%d_u64]'%e[1:],'arr':lambda:'&%s^.arr.inner[%d_u64..%d_u64]'%e[1:],
   'ic':lambda:'&%s^.c.inner'%e[1],'ie':lambda:'&%s^.v[2_u64]'%e[1],'a':lambda:'&%s^.a'%e[1],'b':lambda:'&%s^.b.inner'%e[1],
   'nc':lambda:'&%s^.n.inner.c.inner'%e[1],'ae':lambda:'&%s^.arr.inner[5_u64]'%e[1]}[k]()
N=[0]
def show(st,ind,o):
  p=' '*ind
  for s in st:
    t=s[0]
    if t=='let': o.append(p+'let %s = %s;'%(s[1],text(s[3])))
    elif t=='set': o.append(p+'set %s = %s;'%(s[1],text(s[3])))
    elif t in('touch','read','count'):
      N[0]+=1; z='z%d'%N[0]
      if t=='touch': f,x,_=TOUCH[s[2]]
      elif t=='read': f,x={'U':'read','R':'sum','I':'read_inner'}[s[2]],''
      else: f,x='count',''
      o.append(p+'let %s = %s(x: %s%s);'%(z,f,s[1],x)); o.append(p+'set total = total +wrap %s;'%z)
    elif t=='if':
      o.append(p+'if same(x: %s, n: %d_u64) {'%(s[1],s[2])); show(s[3],ind+2,o)
      if s[4]:
        o.append(p+'} else {')
        if len(s[4])==1 and s[4][0][0]=='if': o.append(p+'  set total = total +wrap 0_u64;')
        show(s[4],ind+2,o)
      o.append(p+'}')
    elif t=='for':
      o.append(p+'for (%s in 0_u64..%d_u64) {'%(s[1],s[2])); show(s[3],ind+2,o); o.append(p+'}')
    elif t=='write': o.append(p+'set w^.n = move fresh;')
def run(st,env,val,c):
  tot=0
  for s in st:
    t=s[0]
    if t in('let','set'):
      e=s[3]; k=e[0]
      if k=='alias': env[s[1]]=env[e[1]]
      elif k in('iv','ic','ie'): b=env[e[1]][0]; env[s[1]]=(b,e[3]-e[2] if k=='iv' else 0)
      else: env[s[1]]=(val[e[1]],e[3]-e[2] if k=='arr' else 0)
    elif t=='touch': tot+=TOUCH[s[2]][2]
    elif t=='read':
      v,l=env[s[1]]; tot+={'U':v,'R':v*l,'I':2*v}[s[2]]
    elif t=='count': tot+=env[s[1]][1]
    elif t=='if':
      x=c if s[1]=='c' else env[s[1]]; tot+=run(s[3] if x==s[2] else s[4],env,val,c)
    elif t=='for':
      for i in range(s[2]): env[s[1]]=i; tot+=run(s[3],env,val,c)
  return tot
def gen(seed):
  r=random.Random(seed); g=G(r); st=g.block([],0,None,r.randrange(5,13)); N[0]=0
  at=r.randrange(0,len(st)+1); row=set(); flow(st,{},row); full=st[:at]+[('write',)]+st[at:]
  o=[]; show(full,2,o)
  rows=''.join('reads(%s), '%x for x in 'rq' if x in row)+'writes(w)'
  s=PRE+'fn f(r: &Node, q: &Node, w: &Node, fresh: Box<Inner>, c: u64) -> result: u64 '+rows+' {\n  let total = 0_u64;\n'+'\n'.join(o)+'\n  return total;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  let one = make(value: 10_u64);\n  let two = make(value: 1000_u64);\n  let three = make(value: 77_u64);\n'
  free=[x for x in 'rq' if x not in row]; code=0
  for c in range(3):
    w=r.choice(free+['w']) if free else 'w'; name={'r':'one','q':'two','w':'three'}[w]
    # an aliased owner's n is replaced: its later reads would differ, so it is never read (its row names nothing)
    e=run(st,{},{'r':10,'q':1000},c)&M; code+=1
    s+='  let fresh%d = make_inner(value: %d_u64);\n  let got%d = f(r: &one, q: &two, w: &%s, fresh: move fresh%d, c: %d_u64);\n  if got%d != %d_u64 {\n    return std::process::exit_status(code: %d_u8);\n  }\n'%(c,{'r':10,'q':1000,'w':5}[w],c,name,c,c,c,e,code)
  return s+'  return std::process::exit_status(code: 0_u8);\n}\n'
d=sys.argv[1]; os.makedirs(d,exist_ok=True)
for i in range(int(sys.argv[2]),int(sys.argv[3])): open('%s/g%04d.wf'%(d,i),'w').write(gen(i))
