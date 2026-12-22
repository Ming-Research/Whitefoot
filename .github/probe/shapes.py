"""Temporary (#1765): programs whose references take one of two places at each level."""
import sys
def fields(n, local=False):
    t=''.join('struct T%d {\n  a: %s;\n  b: %s;\n}\n\n'%(k,*(('u64' if k==1 else 'T%d'%(k-1),)*2)) for k in range(1,n+1))
    s=''.join('  let q%d = &q%d^.a;\n  if n > %d_u64 {\n    set q%d = &q%d^.b;\n  }\n'%(k,k+1,k,k,k+1) for k in reversed(range(n)))
    return t+'fn descents(root: &T%d, n: u64) -> result: unit writes(root) {\n  let q%d = root;\n%s  set q0^ = 5_u64;\n  return unit;\n}\n'%(n,n,s)
def elements(n, tail, head='', callee=''):
    ty='u64'
    for _ in range(n+1): ty='Array<%s, 2>'%ty
    ps=''.join(', x%d: u64, y%d: u64'%(k,k) for k in range(n))
    rq=''.join('  requires x%d < 2_u64;\n  requires y%d < 2_u64;\n'%(k,k) for k in range(n))
    def down(v,top):
        s='  let %s%d = &root^[%s];\n'%(v,n,top)
        for k in reversed(range(n)):
            s+='  let %s%d = &%s%d^[x%d];\n  if n > %d_u64 {\n    set %s%d = &%s%d^[y%d];\n  }\n'%(v,k,v,k+1,k,k,v,k,v,k+1,k)
        return s
    return callee+'fn elements(root: &%s, n: u64%s, lo: u64, hi: u64) -> result: unit writes(root) contract {\n%s  requires lo < hi;\n  requires hi < 2_u64;\n} {\n%s%s  return unit;\n}\n'%(ty,ps,rq,down('p','lo')+(down('q','hi') if 'q0' in tail else ''),tail)
put='fn put(first: &u64, second: &u64) -> result: unit writes(first), writes(second) {\n  set first^ = 1_u64;\n  set second^ = 2_u64;\n  return unit;\n}\n\n'
def reset(n):
    ty='u64'
    for _ in range(n): ty='Array<%s, 2>'%ty
    z='[0_u64]'*n
    return 'fn reset(row: &%s) -> result: unit writes(row) {\n  set row^%s = 1_u64;\n  return unit;\n}\n\n'%(ty,z)
shape,n=sys.argv[1],int(sys.argv[2])
print({'fields':lambda:fields(n),
 'write':lambda:elements(n,'  set p0^ = 5_u64;\n'),
 'call':lambda:elements(n,'  put(first: p0, second: q0);\n',callee=put),
 'keep':lambda:elements(n,'  reset(row: &root^[hi]);\n  set p0^ = 5_u64;\n',callee=reset(n)),
}[shape](),end='')
