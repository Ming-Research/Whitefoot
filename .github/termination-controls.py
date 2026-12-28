"""Independent source controls for the candidate, with isolated boundary replay."""
from pathlib import Path
import os, subprocess, runpy, re, sys
tmp=Path(os.environ['RUNNER_TEMP'])
examples=Path('research/investigations/termination/examples')
cases=Path('tests/conformance/cases')
api=runpy.run_path('.github/termination-report.py')
problems=[]
def require(label,condition):
    if not condition: problems.append(label)
def check(name,src,measure='',extra='',rule=None,expected=None):
    file=tmp/(name+'.wf')
    file.write_text(src)
    env=dict(os.environ, WF_CENSUS='1',WF_STUDY='on',WF_MEASURES=measure,WF_EXTRA=extra,WF_ROWS='1')
    p=subprocess.run(['compiler/target/gate/whitefootc','--check',str(file)],capture_output=True,text=True,env=env)
    lines=(p.stdout+p.stderr).splitlines()
    rows=[s for s in lines if s.startswith('STUDY ')]
    errors=[s for s in lines if 'error[' in s]
    print(name,p.returncode,rows,[s[:190] for s in errors[:2]],flush=True)
    for s in lines:
        if s.startswith('ORIGIN '): print(s[:450])
    if p.returncode and not errors: print(lines[-3:])
    require(name,p.returncode==int(rule is not None) and (not rule or any('['+rule+']' in e for e in errors)))
    if expected is not None: require(name+' results',sorted(rows)==sorted(expected))
    return lines

# Equal first coordinate, then smaller second, and decreasing first with reset second.
lex="""fn pair(x: u64, y: u64) -> result: unit pure {
  if y > 0_u64 {
    let rest = y - 1_u64;
    return pair(x: x, y: rest);
  }
  if x > 0_u64 {
    let rest = x - 1_u64;
    return pair(x: rest, y: 9_u64);
  }
  return unit;
}
"""
check('lex',lex,'pair:call:p0,p1',expected=['STUDY pair call Proved']*2)
reset="""fn reset(n: u64) -> result: unit pure {
  let now = n;
  if n < 100_u64 {
    set now = 100_u64;
    let rest = now - 1_u64;
    return reset(n: rest);
  }
  return unit;
}
"""
check('reset',reset,'reset:call:p0',expected=['STUDY reset call Refuted'])
nested="""fn nested(n: u64, early: Bool) -> result: unit pure {
  let rest = n;
  loop @outer {
    if rest == 0_u64 {
      break @outer;
    }
    set rest = rest - 1_u64;
    loop @inner {
      if early {
        continue @outer;
      }
      break @inner;
    }
  }
  return unit;
}
"""
check('nested',nested,'nested:loop:l0',expected=['STUDY nested loop Proved']*2)
check('even',(cases/'share2-pos-entries-reference-through-mutual-calls-one-object.wf').read_text(),
      'even:transfer:p4;odd:transfer:p4',expected=['STUDY even call Proved','STUDY odd call Proved'])
for name,f,proof in [('recursive_tree','count',[True,True]),('tail_list','drain',[True]),('fresh-child','grow_branch',[False]),('window','count_owned',[True])]:
    file=(examples if '-' in name or name=='window' else Path('tests/programs'))/(name+'.wf')
    check(name,file.read_text(),f+':tree:p0',expected=['STUDY '+f+' tree '+str(x).lower() for x in proof])
tree=(examples/'fresh-child.wf').read_text().split('fn grow_branch')[0]+"""fn follow(tree: &Box<Tree>) -> result: unit writes(tree) {
  match tree^.inner {
    Leaf() => {
      return unit;
    }
    Branch(left: child, right: sibling) => {
      let replacement = leaf();
      set sibling^ = move replacement;
      return musttail follow(tree: child);
    }
  }
}
"""
check('preserved',tree,'follow:tree:p0',expected=['STUDY follow tree true'])
check('replaced',tree.replace('set sibling','set child'),'follow:tree:p0',expected=['STUDY follow tree false'])

# The measured component can use n alone. The second coordinate is a
# field at entry and is defined for every Pair. Replay each footprint.
helper="""struct Pair {
  marker: u64;
  value: u64;
}

fn step(n: u64, frame: &Pair, other: &Pair) -> result: unit writes(other.value) {
  if n == 0_u64 {
    set other^.value = 1_u64;
    return unit;
  }
  let rest = n - 1_u64;
  return step(n: rest, frame: frame, other: other);
}
"""
caller="""
fn outside() -> result: unit pure {
  let object = Pair(marker: 0_u64, value: 0_u64);
  step(n: 2_u64, frame: &object, other: &object);
  return unit;
}
"""
apart=caller.replace('  step(', '  let separate = Pair(marker: 0_u64, value: 0_u64);\n  step(').replace('other: &object','other: &separate')
forward="""
fn outer(frame: &Pair, other: &Pair) -> result: unit writes(other.value) {
  step(n: 2_u64, frame: frame, other: other);
  return unit;
}
"""
formal="""
fn apply<fn visit(n: u64, frame: &Pair, other: &Pair) -> result: unit writes(other.value)>(frame: &Pair, other: &Pair) -> result: unit writes(other.value) {
  visit(n: 2_u64, frame: frame, other: other);
  return unit;
}
"""
named=' contract {\n  requires frame^.value <= 18446744073709551615_u64;\n}'
widened=formal.replace('value)>','value)'+named+'>').replace('value) {\n  visit','value)'+named+' {\n  visit')
def apply(src): return src.replace('step(n: 2_u64, ','apply::<fn step>(')
trials=[
    ('alias',caller,'step:1.1','EFF-5'),
    ('marker',caller,'step:1.0',None),
    ('apart',apart,'step:1.1',None),
    ('unnamed',forward,'step:1.1','EFF-5'),
    ('named',forward,'step:1.1;outer:0.1',None),
    ('uncovered',formal+apply(apart),'step:1.1','FN-4'),
    ('covered',widened+apply(apart),'step:1.1',None),
    ('wider-alias',widened+apply(caller),'step:1.1','EFF-5')]
observed={}
for name,body,extra,rule in trials:
    first=['STUDY step call Proved']
    base=check(name+'-ordinary',helper+body,'step:call:p0',rule=rule if name=='wider-alias' else None,
               expected=None if name=='wider-alias' else first)
    replay=check(name,helper+body,'step:call:p0',extra,rule,expected=None if rule else first)
    if not rule:
        effects=lambda log: sorted(line for line in log if line.startswith('EFFECT '))
        require(name+' effects',effects(base) and effects(base)==effects(replay))
    reason={'alias':'OverlappingCallEffects','wider-alias':'OverlappingCallEffects',
            'unnamed':'UnpassedContractRead','uncovered':'UnnamedSuppliedRead'}.get(name)
    if reason:
        require(name+' reason',any('error[' in line and reason in line for line in replay))
    observed[name]=any(line.startswith('READ step ') for line in replay)
require('read observed',all(observed.values()))

window=(examples/'window.wf').read_text()
fresh=window.replace('        let leaves =', '''        let next = boxed_tip();
        place_back(window: &entries, value: move next);
        let leaves =''')
check('restocked',fresh,'count_owned:tree:p0',expected=['STUDY count_owned tree false'])
for name in ['uncovered','alias','unnamed','wider-alias']:
    expected={n for n,*_ in trials}
    def accounted(rows):
        return set(rows)==expected and all(rows.values())
    require('complete',accounted(observed))
    require('missing caller',not accounted({k:v for k,v in observed.items() if k!=name}))
    require('omitted read',not accounted(dict(observed,**{name:False})))

# Entry n is unconstrained in both formal and actual signatures. Their
# proposed n+k coordinates agree for every n iff the constants agree.
def binding(formal, actual):
    return formal is not None and formal==actual
require('schema',binding((0,0),(0,0)) and not binding((0,0),(0,3)) and not binding(None,(0,0)))
absent_rows=absent=check('no-measure-input',lex,'pair:call:p7')
require('unavailable',any(x.startswith('STUDY pair unavailable') for x in absent))
os.environ['WF_INCONSISTENT']='1'
inconsistent=check('inconsistent',lex,'pair:call:p0,p1',expected=['STUDY pair call Contradictory']*2)
del os.environ['WF_INCONSISTENT']
# Omit the lower bound on n from the halving proof without making a
# partial operation unsafe. At zero halving is not a strict decrease.
half="""fn halve(n: u64) -> result: unit pure {
  let rest = n / 2_u64;
  return halve(n: rest);
}
"""
open_rows=check('without-bound',half,'halve:call:p0')
require('without-bound open',any(x.startswith('STUDY halve call Open') for x in open_rows))

waits="""fn maybe(cell: &Shared<u64>, skip: Bool) -> result: unit reads(cell) waits {
  if skip {
    return unit;
  }
  atomic value = &cell^ {
    set value^ = 1_u64;
  }
  return unit;
}

fn bypass(cell: Shared<u64>, skip: Bool) -> result: unit pure waits {
  loop @again {
    if skip {
      continue @again;
    }
    atomic value = &cell {
      set value^ = 2_u64;
    }
  }
}

fn via(cell: Shared<u64>, skip: Bool) -> result: unit pure waits {
  loop {
    maybe(cell: &cell, skip: skip);
  }
}

fn child() -> result: unit pure waits {
  return unit;
}

fn bound() -> result: unit pure waits {
  loop {
    let pending = spawn child();
    let later = 7_u64;
  }
}

fn detached() -> result: unit pure waits {
  loop {
    spawn child();
  }
}
"""
wait_log=check('waits',waits)
if not problems or any(s.startswith('BEGIN_GRAPH') for s in wait_log):
    views=list(api['graphs'](wait_log))
    if views:
        r=api['analyse']('probe',{'probe/w':views})
        for f,bits in [('via',(3,3)),('bypass',(3,3)),('bound',(2,2)),('detached',(1,1))]:
            require(f+' wait',r['waits'][('probe/w/'+f,'L0')]=={bits})
        for s in wait_log:
            if s.startswith('TRACE '): print(s[:380])
guard="""fn spin(value: &u64) -> result: Bool reads(value) {
  loop @spin {
    if value^ == 0_u64 {
      break @spin;
    }
  }
  return True();
}

fn guarded(cell: Shared<u64>) -> result: unit pure waits {
  atomic value = &cell when spin(value: value) {
    let observed = spin(value: value);
  }
  return unit;
}
"""
rows=check('guard',guard)
require('guard graph',any(s.startswith('BEGIN_GRAPH') for s in rows))
if any(s.startswith('BEGIN_GRAPH') for s in rows):
    r=api['analyse']('probe',{'probe/g':list(api['graphs'](rows))})
    require('guard and block',r['bad']=={'g':1,'b':1} and len(r['failures'])==1)

# Bounded work is a behavioral change, even if a test only needs enough
# work to keep the context busy until a peer is ready.
busy=Path('tests/programs/busy_ring_receive.wf').read_text()
for label,src in [('held',busy),('limited',busy.replace('loop @computing {','for @computing (attempt in 0_u64..1024_u64) {'))]:
    rows=check(label,src)
    if any(s.startswith('BEGIN_GRAPH') for s in rows):
        r=api['analyse']('probe',{'probe/'+label:list(api['graphs'](rows))})
        require('cap '+label,bool(r['failures'])==(label=='held'))
judge=runpy.run_path('.github/termination-decision.py')
decide,transfers=judge['decide'],judge['transfers']
def full(rows):
    return max(api['graphs'](rows),key=len)

def answers(rows):
    return ['unavailable' if s.split()[2]=='unavailable' else s.split()[3] for s in rows if s.startswith('STUDY ')]

work="""fn work(n: u64) -> result: unit pure {
  if n == 0_u64 {
    loop {
    }
  }
  loop {
  }
}
"""
for position in [None,'L1']:
    trace=check('work',work,'work:loop@L1:p0' if position else '')
    g=full(trace)
    r=api['analyse']('probe',{'probe/work':[g]})
    declared={} if position is None else {('probe/work/work',position):answers(trace)}
    absent=set(r['loops'])-declared.keys()
    marked=api['closure']({d for d,k in absent},r['users'])
    errors={site:decide(v) for site,v in declared.items() if decide(v)!='confirmed'}
    print('SUPPLIED',position,absent,marked,errors)
    assert len(r['loops'])==2 and ('probe/work/work','L0') in absent and 'probe/work/work' in marked
    assert errors==({('probe/work/work','L1'):'Refuted'} if position else {})

# Use the graph without the extra read as the independent demand set.
# Accepted replay supplies a positive result only for observed transfers.
for tag,body in [('apart',apart),('covered',widened+apply(apart))]:
    before=check('base-'+tag,helper+body,'step:call:p0')
    replay=check('read-'+tag,helper+body,'step:call:p0','step:1.1')
    def relevant(rows):
        return {t for t in transfers(full(rows)) if t[3] in ('step','apply')}
    expected=relevant(before)
    read=any(s.startswith('READ step ') for s in replay)
    found={k:True for k in relevant(replay)}
    assert read and answers(replay)==['Proved']
    assert decide(answers(replay),read,expected,found)=='confirmed'
    assert {k[1] for k in expected}==({'outside','step','apply'} if tag=='covered' else {'outside','step'})
    if tag=='covered': assert {k[0] for k in expected}=={'call','bind','formal'}
    for key in sorted(expected):
        partial=found.copy()
        del partial[key]
        outcome=decide(answers(replay),read,expected,partial)
        print('DROPPED',tag,key,len(partial),'read',read,outcome)
        assert partial and outcome=='missing-boundary'

for name,log,expected in [('without-bound',open_rows,'Open'),('missing',absent_rows,'unavailable'),
                          ('inconsistent',inconsistent,'Contradictory')]:
    result=decide(answers(log))
    print('CLASSIFY',name,result)
    assert result==expected
assert decide(['Proved'],False)=='premise-gap' and decide([])=='no-answer'

import shutil
for client in ['client.wf','client-recursive.wf.in']:
    path=tmp/client
    shutil.copytree(examples/'callback',path)
    (path/'client.wf').write_bytes((path/client).read_bytes())
    env=dict(os.environ,WF_STUDY='on',WF_CENSUS='1',
             WF_MEASURES='apply:transfer:p0;apply_smaller:transfer:p0;visit_smaller:transfer:p0;visit_client:transfer:p0')
    p=subprocess.run(['compiler/target/gate/whitefootc','--check','--graph',str(path/'modules.wfg'),'--entry','callback'],
                     capture_output=True,text=True,env=env)
    rows=p.stderr.splitlines()
    got=set(s for s in rows if s.startswith('STUDY '))
    print(client,p.returncode,sorted(got))
    exact={'STUDY apply call Refuted','STUDY apply_smaller call Proved','STUDY visit_smaller call Proved'}
    if client.endswith('.in'): exact.add('STUDY visit_client call Proved')
    require(client,p.returncode==0 and exact==got)
    # Bind the same source actual twice to the observed ordinal, changing
    # only its proposed affine coordinate. n=0 witnesses the mismatch.
    edges=set(transfers(full(rows)))
    pairs={k for k in edges if k[0]=='bind' and k[1].endswith('.apply_smaller')}
    assert pairs=={('bind','library.apply_smaller','0','visit_smaller')},edges
    proof=sorted(s.split()[3] for s in got if s.split()[1] in ('apply_smaller','visit_smaller'))
    assert proof==['Proved','Proved']
    for offset in (0,3):
        formals={('library.apply_smaller','0'):(0,0)}
        actuals={'visit_smaller':(0,offset)}
        results={edge:binding(formals[edge[1:3]],actuals[edge[3]]) for edge in pairs}
        verdict=decide(proof,True,pairs,results)
        print('BINDING',client,offset,results,verdict)
        assert verdict==('confirmed' if offset==0 else 'boundary-failure')
        assert decide(proof,True,pairs,{})=='missing-boundary'
print('problems',problems)
assert not problems
