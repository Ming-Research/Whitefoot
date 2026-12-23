import sys,os
T='''struct Inner {
  c: Box<u64>;
  v: Array<u64, 4>;
}

struct Two {
  a: u64;
  b: Box<Inner>;
}

fn make(value: u64) -> result: Two pure {
  let leaf = box_new::<u64>(value: value);
  let body = array_filled::<u64, 4>(value: value);
  let inner = Inner(c: move leaf, v: body);
  let boxed = box_new::<Inner>(value: move inner);
  return Two(a: value, b: move boxed);
}

fn count(x: &[u64]) -> result: u64 reads(x.len) {
  return x^.len;
}

fn touch(x: &u64) -> result: u64 pure {
  return 1_u64;
}

fn touch_run(x: &[u64]) -> result: u64 pure {
  return 1_u64;
}

fn read(x: &u64) -> result: u64 reads(x) {
  return x^;
}

'''
def main(body): return 'fn main() -> status: std::process::ExitStatus pure {\n'+body+'  if got != %s {\n    return std::process::exit_status(code: 1_u8);\n  }\n  return std::process::exit_status(code: 0_u8);\n}\n'
MK='  let one = make(value: 7_u64);\n'
P={}
rows=['pure','reads(r.b.inner.v.len)','reads(r.b.inner.v)','reads(r)']
def add(n,src,rows=('',)):
  for i,x in enumerate(rows): P[n+('.%d'%i if len(rows)>1 else '')]=src.replace('@ROW@',x)
add('len_helper',T+'fn f(r: &Two) -> result: u64 @ROW@ {\n  return count(x: &r^.b.inner.v[0_u64..2_u64]);\n}\n\n'+main(MK+'  let got = f(r: &one);\n')%'2_u64',rows)
add('len_direct',T+'fn f(r: &Two) -> result: u64 @ROW@ {\n  let part = &r^.b.inner.v[0_u64..2_u64];\n  return part^.len;\n}\n\n'+main(MK+'  let got = f(r: &one);\n')%'2_u64',rows)
add('len_ends',T+'fn f(r: &Two, lo: u64, hi: u64) -> result: u64 @ROW@ contract {\n  requires lo <= hi;\n  requires hi <= 4_u64;\n} {\n  return count(x: &r^.b.inner.v[lo..hi]);\n}\n\n'+main(MK+'  let got = f(r: &one, lo: 1_u64, hi: 4_u64);\n')%'3_u64',rows+['reads(r.b.inner.v[lo..hi].len)'])
W=[x+', writes(p)' if x!='pure' else 'writes(p)' for x in rows]
add('len_stale',T+'fn f(p: &Two, r: &Two, fresh: Two) -> result: u64 @ROW@ {\n  let part = &r^.b.inner.v[0_u64..2_u64];\n  set p^ = move fresh;\n  return count(x: part);\n}\n\n'+main(MK+'  let two = make(value: 9_u64);\n  let got = f(p: &one, r: &one, fresh: move two);\n')%'2_u64',W)
MAP='''const names: Array<u8, 2> =[97_u8, 98_u8];

fn many(es: &Entries<u8>) -> result: u64 reads(es.len) {
  return es^.len;
}

fn touch_entry(e: &Option<u8>) -> result: u64 pure {
  return 1_u64;
}

fn touch_entries(es: &Entries<u8>) -> result: u64 pure {
  return 1_u64;
}

'''
def mmain(call,exp,chk=''): return 'fn main() -> status: std::process::ExitStatus pure waits {\n  let store = shared_map_new::<u8>(capacity: 4_u64);\n  let keys = key_set_new(capacity: 2_u64);\n  key_set_insert(keys: &keys, key: &names[0_u64..1_u64]);\n  key_set_insert(keys: &keys, key: &names[1_u64..2_u64]);\n  let got = 0_u64;\n  atomic t = &store {\n    set got = '+call+';\n  }\n'+chk+'  if got != '+exp+' {\n    return std::process::exit_status(code: 1_u8);\n  }\n  return std::process::exit_status(code: 0_u8);\n}\n'
mr=['reads(keys)','reads(m), reads(keys)','reads(m)','reads(m.len), reads(keys)','reads(keys.len)']
add('entries_len_helper',MAP+'fn f(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: u64 @ROW@ {\n  return many(es: &m^[keys^]);\n}\n\n'+mmain('f(m: t, keys: &keys)','2_u64'),mr)
add('entries_len_direct',MAP+'fn f(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: u64 @ROW@ {\n  let es = &m^[keys^];\n  return es^.len;\n}\n\n'+mmain('f(m: t, keys: &keys)','2_u64'),mr)
add('entries_slot_unused',MAP+'fn f(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: u64 @ROW@ {\n  let es = &m^[keys^];\n  if 1_u64 < es^.len {\n    return touch_entry(e: &es^[1_u64]);\n  }\n  return 9_u64;\n}\n\n'+mmain('f(m: t, keys: &keys)','1_u64'),mr)
add('entries_loop',MAP+'fn f(es: &Entries<u8>, m: &ConcurrentHashMap<u8>, out: &[u64]) -> result: u64 @ROW@ {\n  let n = out^.len;\n  let key = &names[0_u64..1_u64];\n  for (i in 0_u64..n) {\n    let z = touch_entries(es: es);\n    let y = touch_entry(e: &m^[key]);\n    set out^[i] = z +wrap y;\n  }\n  return 5_u64;\n}\n\nfn g(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: u64 reads(keys) {\n  let cells = array_filled::<u64, 64>(value: 0_u64);\n  let a = f(es: &m^[keys^], m: m, out: &cells[0_u64..64_u64]);\n  return a +wrap cells[63_u64];\n}\n\n'+mmain('g(m: t, keys: &keys)','7_u64'),['writes(out)'])
add('entry_write_unused',MAP+'fn put(e: &Option<u8>) -> result: u64 writes(e) {\n  set e^ = Some<u8>(value: 3_u8);\n  return 1_u64;\n}\n\nfn f(m: &ConcurrentHashMap<u8>, key: &[u8], other: &[u8], c: u64) -> result: u64 reads(key), reads(other), writes(m) {\n  let e = &m^[key];\n  let d = &m^[other];\n  let z = touch_entry(e: d);\n  if c == 1_u64 {\n    return put(e: e);\n  }\n  return z;\n}\n\n'+mmain('f(m: t, key: &names[0_u64..1_u64], other: &names[1_u64..2_u64], c: 1_u64)','1_u64','  atomic u = &store {\n    match u^[&names[0_u64..1_u64]] {\n      Some(value: b) => {\n        if b^ != 3_u8 {\n          return std::process::exit_status(code: 2_u8);\n        }\n      }\n      None() => {\n        return std::process::exit_status(code: 3_u8);\n      }\n    }\n    match u^[&names[1_u64..2_u64]] {\n      Some(..) => {\n        return std::process::exit_status(code: 4_u8);\n      }\n      None() => {\n      }\n    }\n  }\n'))
for k in ('return','musttail return'):
  w=k.split()[0]
  add('tail_'+w,T+'fn f(r: &Two, x: &u64, part: &[u64], n: u64) -> result: u64 pure {\n  if n == 0_u64 {\n    return touch(x: x);\n  }\n  let rest = n - 1_u64;\n  '+k+' f(r: r, x: &r^.b.inner.c.inner, part: &r^.b.inner.v[0_u64..2_u64], n: rest);\n}\n\n'+main(MK+'  let got = f(r: &one, x: &one.a, part: &one.b.inner.v[0_u64..1_u64], n: 9_u64);\n')%'1_u64')
  add('tail_used_'+w,T+'fn f(r: &Two, x: &u64, y: &u64, n: u64) -> result: u64 reads(r.b.inner.c.inner), reads(x) {\n  if n == 0_u64 {\n    return read(x: x);\n  }\n  let rest = n - 1_u64;\n  '+k+' f(r: r, x: &r^.b.inner.c.inner, y: x, n: rest);\n}\n\n'+main(MK+'  let got = f(r: &one, x: &one.a, y: &one.a, n: 9_u64);\n')%'7_u64')
add('guarded',T+'''fn heavy(x: &u64, seed: u64) -> result: u64 pure {
  if seed < 2_u64 {
    return seed;
  }
  let less = seed -wrap 1_u64;
  let least = seed -wrap 2_u64;
  let left = heavy(x: x, seed: less);
  let right = heavy(x: x, seed: least);
  return left +wrap right;
}

fn put(out: &u64, x: &u64, part: &[u64]) -> result: unit writes(out) {
  set out^ = heavy(x: x, seed: 12_u64);
  return unit;
}

fn f(p: &Two, r: &Two, a: &u64, b: &u64, fresh: Two, c: u64) -> result: unit writes(p), writes(a), writes(b) {
  let q = &r^.b.inner;
  set p^ = move fresh;
  if c == 1_u64 {
    put(out: a, x: &q^.c.inner, part: &q^.v[0_u64..2_u64]);
  }
  put(out: b, x: &q^.c.inner, part: &q^.v[1_u64..2_u64]);
  return unit;
}

'''+main(MK+'  let two = make(value: 9_u64);\n  let a = 0_u64;\n  let b = 0_u64;\n  f(p: &one, r: &one, a: &a, b: &b, fresh: move two, c: 1_u64);\n  let got = a +wrap b;\n')%'288_u64')
n=14
wide=T+'fn f(r: &Two, out: &[u64]) -> result: u64 @ROW@ {\n'
for i in range(n): wide+='  let a%d = box_array_filled::<u64>(count: 4_u64, value: %d_u64);\n  let b%d = box_new::<u64>(value: %d_u64);\n  let s%d = box_slots_new::<u64>(capacity: 2_u64);\n  let q%d = &r^.b.inner.v[0_u64..%d_u64];\n'%(i,i,i,i,i,i,i%5)
wide+='  let n = out^.len;\n  for (i in 0_u64..n) {\n    let t0 = 0_u64;\n'
for i in range(n):
  a,b=('read(x: &b%d.inner)'%i,'count(x: q%d)'%i) if i%2 else ('touch(x: &b%d.inner)'%i,'touch_run(x: q%d)'%i)
  wide+='    let x%d = %s;\n    let y%d = %s;\n    set t0 = t0 +wrap x%d;\n    set t0 = t0 +wrap y%d;\n'%(i,a,i,b,i,i)
  if i%3==0: wide+='    let w%d = a%d.inner.len;\n    set t0 = t0 +wrap w%d;\n'%(i,i,i)
  if i%3==1: wide+='    let w%d = s%d.inner.len;\n    set t0 = t0 +wrap w%d;\n'%(i,i,i)
exp=sum((i+i%5) if i%2 else 2 for i in range(n))+sum(4 for i in range(n) if i%3==0)
wide+='    set out^[i] = t0;\n  }\n  return 0_u64;\n}\n\n'+main(MK+'  let cells = array_filled::<u64, 64>(value: 0_u64);\n  let z = f(r: &one, out: &cells[0_u64..64_u64]);\n  let got = cells[63_u64] +wrap z;\n')%('%d_u64'%exp)
add('wide',wide,['writes(out)','reads(r.b.inner.v), writes(out)','reads(r), writes(out)','reads(r.b.inner.v.len), writes(out)'])
add('nested',T+'''fn f(p: &Two, r: &Two, fresh: Two) -> result: u64 writes(p) {
  let q = &r^.b.inner;
  let x = &q^.c.inner;
  let part = &q^.v[1_u64..4_u64];
  set p^ = move fresh;
  let total = 0_u64;
  for (i in 0_u64..64_u64) {
    let o = touch(x: x);
    set total = total +wrap o;
    for (j in 0_u64..64_u64) {
      let k = touch(x: &q^.c.inner);
      let l = touch_run(x: part);
      let kl = k +wrap l;
      set total = total +wrap kl;
    }
  }
  return total;
}

'''+main(MK+'  let two = make(value: 9_u64);\n  let got = f(p: &one, r: &one, fresh: move two);\n')%'8256_u64')
add('nested_split',T+'''fn row(q: &Inner, out: &[u64]) -> result: unit writes(out) {
  let n = out^.len;
  for (j in 0_u64..n) {
    let k = touch(x: &q^.c.inner);
    set out^[j] = k;
  }
  return unit;
}

fn f(p: &Two, r: &Two, fresh: Two, out: &[u64]) -> result: u64 writes(p), writes(out) contract {
  requires out^.len == 64_u64;
} {
  let q = &r^.b.inner;
  set p^ = move fresh;
  for (i in 0_u64..8_u64) {
    let lo = i * 8_u64;
    let hi = lo + 8_u64;
    let inner = &q^.c.inner;
    row(q: q, out: &out^[lo..hi]);
    let z = touch(x: inner);
  }
  return 1_u64;
}

'''+main(MK+'  let two = make(value: 9_u64);\n  let cells = array_filled::<u64, 64>(value: 0_u64);\n  let z = f(p: &one, r: &one, fresh: move two, out: &cells[0_u64..64_u64]);\n  let got = cells[63_u64] +wrap z;\n')%'2_u64')
add('fn_param',T+'fn apply<fn g(x: &u64) -> result: u64 reads(x)>(r: &Two) -> result: u64 reads(r.b.inner.c.inner) {\n  return g(x: &r^.b.inner.c.inner);\n}\n\n'+main(MK+'  let a = apply::<touch>(r: &one);\n  let b = apply::<read>(r: &one);\n  let got = a +wrap b;\n')%'8_u64')
add('payload','''struct Item {
  o: Option<Box<u64>>;
  k: u64;
}

fn touch(x: &u64) -> result: u64 pure {
  return 1_u64;
}

fn f(p: &Item, r: &Item, fresh: Option<Box<u64>>) -> result: u64 reads(r.k), writes(p.o) {
  let o = &r^.o;
  set p^.o = move fresh;
  return r^.k;
}

fn g(r: &Item) -> result: u64 reads(r.o) {
  match &r^.o {
    Some(value: b) => {
      return touch(x: &b^.inner);
    }
    None() => {
      return 0_u64;
    }
  }
}

'''+main('  let b = box_new::<u64>(value: 3_u64);\n  let o = Some<Box<u64>>(value: move b);\n  let one = Item(o: move o, k: 5_u64);\n  let c = box_new::<u64>(value: 4_u64);\n  let e = Some<Box<u64>>(value: move c);\n  let a = f(p: &one, r: &one, fresh: move e);\n  let d = g(r: &one);\n  let got = a +wrap d;\n')%'6_u64')
PG='''fn count(x: &Run<u64>) -> result: u64 reads(x.len) {
  return x^.len;
}

fn touch(x: &Run<u64>) -> result: u64 pure {
  return 1_u64;
}

fn first(x: &Run<u64>) -> result: u64 reads(x) {
  let total = 0_u64;
  let n = x^.len;
  for (i in 0_u64..n) {
    set total = total +wrap x^[i];
  }
  return total;
}

fn f(p: &Box<Paged<u64>>, lo: u64, hi: u64) -> result: u64 @ROW@ contract {
  requires lo <= hi;
  requires hi <= p^.inner.len;
} {
  @BODY@
}

'''
PM='''  let p = box_paged_new::<u64>(capacity: 2000_u64);
  for (
    i in 0_u64..1500_u64,
    invariant length: p.inner.len == i,
    invariant room: p.inner.cap >= 2000_u64
  ) {
    place_back(window: &p.inner, value: i);
  }
  let got = f(p: &p, lo: 511_u64, hi: 1027_u64);
'''
add('paged_len',PG.replace('@BODY@','return count(x: &p^.inner[lo..hi]);')+main(PM)%'516_u64',['pure','reads(p.inner[lo..hi].len)','reads(p.inner)','reads(p.inner.len)','reads(p.inner[lo..hi])'])
add('paged_unused',PG.replace('@BODY@','return touch(x: &p^.inner[lo..hi]);')+main(PM)%'1_u64',['pure'])
add('paged_used',PG.replace('@BODY@','let sub = &p^.inner[lo..hi];\n  let a = first(x: sub);\n  let b = touch(x: sub);\n  return a +wrap b;')+main(PM)%('%d_u64'%(sum(range(511,1027))+1)),['reads(p.inner[lo..hi])'])
d=sys.argv[1]; os.makedirs(d,exist_ok=True)
for n,s in P.items(): open(d+'/h_'+n+'.wf','w').write(s)
