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
    observed[name]=any(line.startswith('READ step ') for line in replay)
require('read observed',all(observed.values()))
print('problems',problems)
assert not problems
