module

public import Whitefoot.Relation
public import Whitefoot.Equality
public import Whitefoot.Interface.Deref

/-!
# What a relation means (REL-1, REL-2, REL-4, MSR-3)

A relation is read in a frame: the stores at the function's entry and at the
point it is owed, what each root holds at its version, and the values of a
range clause's bound variables. A read follows the machine's own values and
places: a field or a payload is a part of an `Owned` aggregate, a variant is
its tag, and a referent selection follows the place a reference root holds
into a store, or, for a range reference, the element places it holds
(`derefStep`). A relation evaluates nothing: its meaning is a function of the
frame, which returns no store and makes no access.
-/

@[expose] public section


namespace Kernel

/-- A root a relation reads, with what it holds at the version its place
reads it at and its type. `root` is where the machine holds it, which
reference validity reads. -/
structure RootEntry (σ : RelSetting) where
  name : String
  root : Root
  held : Held
  ty : σ.Ty

-- spec MSR-3 f83387b44b002104
/-- What a relation is read in. `roots` gives each root what it holds at the
version its place reads it at [REL-3]: a parameter its value at the
function's entry, so that a parameter passed by value is the value its caller
passed, the places below it included, and a reference parameter the place it
names; a result binder its value at the exit; a binding its current value.
`entry` is the store at the function's entry and `now` the store at the
point, which a referent selection reads. -/
structure RelFrame (σ : RelSetting) where
  entry : Store
  now : Store
  history : σ.History
  roots : List (RootEntry σ)
  bound : List (String × Int) := []

namespace RelFrame

variable {σ : RelSetting}

/-- The root of a name. -/
def lookup (f : RelFrame σ) (x : String) : Option (RootEntry σ) :=
  f.roots.find? (·.name == x)

/-- The count of a retained argument [REF-4, EFF-5]. A keyed selection
also stores an ordered list, but its length depends on its KeySet [PRE-1].
The two versions of the argument agree on its count [MSR-3]. -/
def retainedLength (f : RelFrame σ) (x : String) : Option Int := do
  guard (List.lookup x f.bound).isNone
  let e ← f.lookup x
  let _ ← σ.referent e.ty
  let .range b es _ := e.held | none
  guard (!b.keyed)
  return Int.ofNat es.length

theorem retainedLength_of_range {f : RelFrame σ} {x : String} {e : RootEntry σ}
    {ty : σ.Ty} {b : RunBase} {es ks : List Place}
    (free : List.lookup x f.bound = none) (found : f.lookup x = some e)
    (ref : σ.referent e.ty = some ty) (held : e.held = .range b es ks) (ordinary : b.keyed = false) :
    f.retainedLength x = some (Int.ofNat es.length) := by
  unfold retainedLength
  rw [free, found]
  simp [guard, ref, held, ordinary]

theorem retainedLength_stores (f : RelFrame σ) (x : String) (before after : Store) (trace : σ.History) :
    ({ f with entry := before, now := after, history := trace } : RelFrame σ).retainedLength x =
      f.retainedLength x := rfl

/-- The frame with a range clause's bound variable taking a value. -/
def bind (f : RelFrame σ) (x : String) (z : Int) : RelFrame σ :=
  { f with bound := (x, z) :: f.bound }

/-- The type of a root or a bound variable. A bound variable is an integer;
its type is an integer type, which no rule reads beyond that. -/
def tyOf (f : RelFrame σ) (x : String) : Option σ.Ty :=
  match List.lookup x f.bound with
  | some _ => some (σ.int 64 true)
  | none =>
    match f.lookup x with
    | some e => some e.ty
    | none => (σ.constant x).map (·.1)

end RelFrame

/-- The index of a name in a list. -/
def indexIn (x : String) : List String → Option Nat
  | [] => none
  | y :: ys => if y == x then some 0 else (indexIn x ys).map (· + 1)

/-- The tag of an aggregate: a struct's 0, or the number of the variant an
enum value holds [EXEC-1]. -/
def Owned.tag? : Owned → Option Nat
  | .agg _ t _ => some t
  | _ => none

/-- The truth value a value of the prelude's `Bool` is, as the machine
represents it (`Owned.bool`). -/
def Owned.bool? (v : Owned) : Option Bool :=
  if eqValue v (Owned.bool true) then some true
  else if eqValue v (Owned.bool false) then some false
  else none

-- spec REL-1 034d5d52dedbc631
/-- REL-1's `==` between two values of one equality type: OP-16's one value
equality, `eqValue` of part L3, which compares the variant tags the two
values hold and then their corresponding parts pairwise, integer parts by
mathematical value, an array read whole by its elements, so each part of a payload is compared only where both
values hold its variant. -/
def Owned.valueEq (a b : Owned) : Bool := eqValue a b

/-- What the comparison of two stored payloads asks beside their parts: under a
filled default, one tree. -/
def EntryDefault.sameEntry : EntryDefault → Parts → Parts → Bool
  | .map _, _, _ => true
  | .filled _, p, q => decide (p = q)

mutual
/-- Whether two values are the same tree, of any type: the comparison
`P unchanged` makes [MSR-3]. Integers compare by their mathematical values,
as a relation reads every integer [REL-2]. -/
def Owned.same : Owned → Owned → Bool
  | .int _ _ x, .int _ _ y => x == y
  | .float w x, .float w' y => w == w' && x == y
  | .unit, .unit => true
  | .handle o, .handle o' => o == o'
  | .agg h t ps, .agg h' t' ps' => h == h' && t == t' && Parts.same ps ps'
  | .keyed a, .keyed b => Sparse.same a b
  | _, _ => false

/-- Whether two parts lists are the same, in order. -/
def Parts.same : Parts → Parts → Bool
  | .nil, .nil => true
  | .full v r, .full v' r' => Owned.same v v' && Parts.same r r'
  | .vacant r, .vacant r' => Parts.same r r'
  | _, _ => false

/-- Whether two maps' slots are the same, each at its index, with one default.
Under a filled default, which only a member's copy has, a payload's exact tree
tells what the entry holds (`Sparse.present`). -/
def Sparse.same : Sparse → Sparse → Bool
  | .nil b, .nil b' => b == b'
  | .cell g p r, .cell g' p' r' => g == g' && (Parts.same p p' && r.numbers.sameEntry p p') && Sparse.same r r'
  | _, _ => false
end

/-- Where a read has got to: a root and what it holds, a part of a value, a
place of a store, which a referent selection reaches, or the referent of a
range reference in a store, which only a subscript or its `len` reads
[REF-4]. -/
inductive Cursor where
  | held (r : Root) (h : Held)
  | value (v : Owned)
  | place (s : Store) (p : Place)
  | through (s : Store) (h : Held)

namespace Cursor

/-- The value a cursor reads, when it holds one. -/
def value? : Cursor → Option Owned
  | .held _ (.owned v) => some v
  | .held _ _ => none
  | .value v => some v
  | .place s p =>
    match s.get? p with
    | some (.owned v) => some v
    | _ => none
  | .through _ _ => none

/-- Part `i` beneath the given prefix, when it holds a value. -/
def part (c : Cursor) (i : Nat) (pre : Path := []) : Option Cursor :=
  match c with
  | .held _ (.owned v) => (v.at? (pre ++ [i])).map Cursor.value
  | .held _ _ => none
  | .value v => (v.at? (pre ++ [i])).map Cursor.value
  | .place s p =>
    let q : Place := ⟨p.root, p.path ++ (pre ++ [i])⟩
    if (s.get? q).isSome then some (.place s q) else none
  | .through _ _ => none

/-- The measure `m` of what a cursor reads, of type `ty`: a value's measure,
or the `len` of a range reference's referent, the number of its elements
[REF-4]. -/
def measure (σ : RelSetting) (c : Cursor) (ty : σ.Ty) (m : String) : Option Int :=
  match c with
  | .through _ h =>
    match m, derefStep h .len with
    | "len", some (.inr k) => some (k : Int)
    | _, _ => none
  | c => c.value?.bind (σ.measure ty m)

end Cursor

/-- A read so far: its cursor, its type, and whether the entry former appears
on its spine. -/
abbrev ReadSoFar (σ : RelSetting) := Cursor × σ.Ty × Bool

-- spec REL-4 79e40798593bfbfa
/-- A field selection: the declared field's part, accessible or not, which
formation judges. -/
def stepField (σ : RelSetting) (fl : String) (r : ReadSoFar σ) : Option (ReadSoFar σ) :=
  let (c, ty, e) := r
  match σ.field ty fl with
  | some (i, ty') => (c.part i).map fun c' => (c', ty', e)
  | none => none

/-- A payload selection `.V.f`: defined only where the value holds the
variant V, its tag being V's number in declaration order, and then the
field's part [REL-4]. -/
def stepPayload (σ : RelSetting) (v fl : String) (r : ReadSoFar σ) : Option (ReadSoFar σ) :=
  let (c, ty, e) := r
  match σ.variants ty, c.value? with
  | some vs, some w =>
    match indexIn v vs, w.tag?, σ.payloadField ty v fl with
    | some n, some tag, some (i, ty') =>
      if tag == n then (c.part i).map fun c' => (c', ty', e) else none
    | _, _, _ => none
  | _, _ => none

-- spec MSR-3 dc1ae5fc8e19624a
/-- A referent selection: defined only where the reference the root holds is
valid [REF-2], and then, read by `derefStep`, the place a plain reference
names, or the referent of a range reference, whose elements a subscript
selects; either in the store at the function's entry when the entry former is
on the read's spine, and otherwise in the store at the point. Only a root
holds a reference, since no value holds one [EXEC-1]. -/
def stepDeref (σ : RelSetting) (f : RelFrame σ) (atEntry : Bool) (r : ReadSoFar σ) :
    Option (ReadSoFar σ) :=
  let (c, ty, e) := r
  let s := if atEntry || e then f.entry else f.now
  match c, σ.referent ty with
  | .held root h, some ty' =>
    if σ.refValid f.history root then
      match derefStep h .whole, h with
      | some (.inl p), _ => some (.place s p, ty', e)
      | _, .range _ _ _ => some (.through s h, ty', e)
      | _, _ => none
    else none
  | _, _ => none

/-- A subscript by a value: defined only where TYPE-12's slot map gives an
existing slot of the subscripted value [REL-4], or, through a range
reference, where the offset selects one of its elements, which `derefStep`
gives in logical order and the store holds. -/
def stepIndex (σ : RelSetting) (z : Int) (r : ReadSoFar σ) : Option (ReadSoFar σ) :=
  let (c, ty, e) := r
  match c with
  | .through s h =>
    match σ.element ty, derefStep h (.index z.toNat) with
    | some ty', some (.inl p) =>
      if decide (0 ≤ z) && (s.get? p).isSome then some (.place s p, ty', e) else none
    | _, _ => none
  | c =>
    match σ.element ty, c.value? with
    | some ty', some w =>
      match σ.slot ty w z with
      | some k => (c.part k (σ.slotsPath ty)).map fun c' => (c', ty', e)
      | none => none
    | _, _ => none

/-- A read rooted at a named const: its place `Root.constant` in the store at
the function's entry when the entry former encloses the read, and otherwise
in the store at the point, where that store holds its value. A const never
changes, so the two stores hold one value (`ConstantsInStore`). A name with
no such place, an integer const generic, starts no read. -/
def constRead (σ : RelSetting) (f : RelFrame σ) (atEntry : Bool) (x : String) :
    Option (ReadSoFar σ) :=
  match σ.constant x with
  | some (ty, _) =>
    let s := if atEntry then f.entry else f.now
    let p : Place := ⟨.constant x, []⟩
    if (s.get? p).isSome then some (.place s p, ty, false) else none
  | none => none

mutual
/-- A term's type, read from the roots' types and the setting. A sum,
difference or product of integers is a mathematical integer; its type is its
left side's, which no rule reads beyond being an integer. -/
def typeOf (σ : RelSetting) (tyOf : String → Option σ.Ty) : Term → Option σ.Ty
  | .lit b s _ => some (σ.int b s)
  | .flt w _ => σ.float w
  | .name x => tyOf x
  | .entry t => typeOf σ tyOf t
  | .field t fl => (typeOf σ tyOf t).bind fun ty => (σ.field ty fl).map (·.2)
  | .payload t v fl => (typeOf σ tyOf t).bind fun ty => (σ.payloadField ty v fl).map (·.2)
  | .deref t => (typeOf σ tyOf t).bind σ.referent
  | .index t _ => (typeOf σ tyOf t).bind σ.element
  | .measure t m =>
    (typeOf σ tyOf t).bind fun ty => if σ.hasMeasure ty m then some (σ.int 64 false) else none
  | .row r tys args =>
    match tys.mapM σ.named, typesOf σ tyOf args with
    | some ts, some ats => σ.rowType r ts ats
    | _, _ => none
  | .add a _ => typeOf σ tyOf a
  | .sub a _ => typeOf σ tyOf a
  | .mul a _ => typeOf σ tyOf a

/-- The types of operands, in order. -/
def typesOf (σ : RelSetting) (tyOf : String → Option σ.Ty) : Terms → Option (List σ.Ty)
  | .nil => some []
  | .cons t r =>
    match typeOf σ tyOf t, typesOf σ tyOf r with
    | some ty, some tys => some (ty :: tys)
    | _, _ => none
end

-- spec REL-2 b931245dc786543e
-- spec REL-2 dcf96ead427a1ba8
-- spec REL-2 0ec33feae4a8f0c7
-- spec REL-2 b170446c0ce6d27a
-- spec MSR-3 4453b32a20e27e4c
mutual
/-- A read's cursor, type, and whether the entry former is on its spine.
`atEntry` says the former encloses it. The steps inside the former apply
before those after it, and either way the whole read is at its entry
version, so `entry(buf^.len)` and `entry(buf)^.len` are one read. A range
clause's bound variable is an integer, which no place holds, so no read
begins at it [REL-3]; it hides a root of its name. -/
def readAt (σ : RelSetting) (f : RelFrame σ) (atEntry : Bool) : Term → Option (ReadSoFar σ)
  | .name x =>
    match List.lookup x f.bound with
    | some _ => none
    | none =>
      match f.lookup x with
      | some e => some (.held e.root e.held, e.ty, false)
      | none => constRead σ f atEntry x
  | .entry t => (readAt σ f true t).map fun (c, ty, _) => (c, ty, true)
  | .field t fl => (readAt σ f atEntry t).bind (stepField σ fl)
  | .payload t v fl => (readAt σ f atEntry t).bind (stepPayload σ v fl)
  | .deref t => (readAt σ f atEntry t).bind (stepDeref σ f atEntry)
  | .index t i =>
    match (evalVal σ f i).bind Val.asInt with
    | some z => (readAt σ f atEntry t).bind (stepIndex σ z)
    | none => none
  | _ => none

/-- A term's value: a constant, a read, a row's Result value at values of its
operands' types, or
an affine expression over values, whose `+`, `-` and `*` are the
mathematical operations and owe no domain. Every integer value is its
mathematical value. A named const is read at its place in the store, and an
integer const generic, which has no place, is the integer it folds to. An
entry former inside an entry former is one former, as formation's form
reads it (`Term.normAt`) [MSR-3]. -/
def evalVal (σ : RelSetting) (f : RelFrame σ) : Term → Option Val
  | .lit _ _ z => some (.int z)
  | .flt w b => some (.other (.float w b))
  | .name x =>
    match List.lookup x f.bound with
    | some z => some (.int z)
    | none =>
      match f.lookup x with
      | some e =>
        match e.held with
        | .owned v => some (Val.ofOwned v)
        | _ => none
      | none =>
        match constRead σ f false x with
        | some (c, _, _) => c.value?.map Val.ofOwned
        | none => ((σ.constant x).bind (·.2)).map Val.int
  | .entry (.entry t) => evalVal σ f (.entry t)
  | .entry (.measure t m) =>
    match readAt σ f true t with
    | some (c, ty, _) => (c.measure σ ty m).map Val.int
    | none => none
  | .entry t => ((readAt σ f true t).bind fun (c, _, _) => c.value?).map Val.ofOwned
  | .field t fl =>
    (((readAt σ f false t).bind (stepField σ fl)).bind fun (c, _, _) => c.value?).map Val.ofOwned
  | .payload t v fl =>
    (((readAt σ f false t).bind (stepPayload σ v fl)).bind fun (c, _, _) => c.value?).map
      Val.ofOwned
  | .deref t =>
    (((readAt σ f false t).bind (stepDeref σ f false)).bind fun (c, _, _) => c.value?).map
      Val.ofOwned
  | .index t i =>
    match (evalVal σ f i).bind Val.asInt with
    | some z =>
      (((readAt σ f false t).bind (stepIndex σ z)).bind fun (c, _, _) => c.value?).map
        Val.ofOwned
    | none => none
  | .measure t m =>
    match readAt σ f false t with
    | some (c, ty, _) => (c.measure σ ty m).map Val.int
    | none => none
  | .row r tys args =>
    match tys.mapM σ.named, typesOf σ f.tyOf args, evalVals σ f args with
    | some ts, some ats, some vs => σ.rowValue r ts ats vs
    | _, _, _ => none
  | .add a b =>
    match (evalVal σ f a).bind Val.asInt, (evalVal σ f b).bind Val.asInt with
    | some x, some y => some (.int (x + y))
    | _, _ => none
  | .sub a b =>
    match (evalVal σ f a).bind Val.asInt, (evalVal σ f b).bind Val.asInt with
    | some x, some y => some (.int (x - y))
    | _, _ => none
  | .mul a b =>
    match (evalVal σ f a).bind Val.asInt, (evalVal σ f b).bind Val.asInt with
    | some x, some y => some (.int (x * y))
    | _, _ => none

/-- The values of a row's operands, in order. -/
def evalVals (σ : RelSetting) (f : RelFrame σ) : Terms → Option (List Val)
  | .nil => some []
  | .cons t r =>
    match evalVal σ f t, evalVals σ f r with
    | some v, some vs => some (v :: vs)
    | _, _ => none
end

/-- The named consts a frame's stores hold agree with the setting: each
const's place holds one value in the store at the function's entry and in
the store at the point, and where the setting folds the const to an integer,
the value there is that integer. -/
def ConstantsInStore (σ : RelSetting) (f : RelFrame σ) : Prop :=
  ∀ x ty k, σ.constant x = some (ty, k) →
    f.entry.get? ⟨.constant x, []⟩ = f.now.get? ⟨.constant x, []⟩ ∧
    ∀ z h, k = some z → f.now.get? ⟨.constant x, []⟩ = some h → ∃ b s, h = .owned (.int b s z)

/-- A term's integer value. -/
def evalInt (σ : RelSetting) (f : RelFrame σ) (t : Term) : Option Int :=
  (evalVal σ f t).bind Val.asInt

-- spec REL-4 79e40798593bfbfa
/-- Whether a read is defined in a frame: each subscript selects an existing
slot, each payload selection the variant its value holds, and each referent
selection follows a valid reference. A name alone takes no step, so it is
defined, a range clause's bound variable and a constant included. -/
def Term.definedIn (σ : RelSetting) (f : RelFrame σ) (t : Term) : Bool :=
  if !t.hasStep then true
  else if t.endsInMeasure then (evalVal σ f t).isSome
  else (readAt σ f false t).isSome


/-- A domain query row applied to values, as a truth value. -/
def evalQuery (σ : RelSetting) (f : RelFrame σ) (q : String) (tys : List σ.Ty) (args : Terms) :
    Option Bool :=
  match typesOf σ f.tyOf args, evalVals σ f args with
  | some ats, some vs =>
    match σ.rowValue q tys ats vs with
    | some (.other w) => w.bool?
    | _ => none
  | _, _ => none

/-- The value a variant atom tests, with its type: a row's result at values,
or what a read reads. -/
def variantOperand (σ : RelSetting) (f : RelFrame σ) (t : Term) : Option (σ.Ty × Owned) :=
  if t.isRow then
    match typeOf σ f.tyOf t, evalVal σ f t with
    | some ty, some (.other w) => some (ty, w)
    | _, _ => none
  else (readAt σ f false t).bind fun (c, ty, _) => c.value?.map fun w => (ty, w)

/-- Whether a value holds the variant `v` of its type, by its tag, or with
`neg` does not. -/
def holdsVariant (σ : RelSetting) (neg : Bool) (v : String) (r : σ.Ty × Owned) : Option Bool :=
  match σ.variants r.1 with
  | some vs =>
    match indexIn v vs, r.2.tag? with
    | some n, some tag => some (if neg then tag != n else tag == n)
    | _, _ => none
  | none => none

-- spec REL-1 e8ad10d4c785378c
-- spec REL-1 034d5d52dedbc631
-- spec REL-1 ae7240528ba677f2
-- spec REL-2 c3523784ecd87684
-- spec MSR-3 40c25f7548a22d8f
-- spec MSR-3 f3419f87f4271e28
/-- A relation's truth value in a frame, or `none` where a read it forms is
not defined. A comparison compares the mathematical values of two
integers, or, for `==` and `!=` of two values that are not integers, makes
REL-1's value equality. A domain atom is its domain query row's value at the
operands, the infix spelling's type argument being its left operand's type,
and `bnot` of it is the atom of negative polarity. A variant atom compares
the tag of a read's value or of a row's result with V's number. `P unchanged` compares the value P selects at the
exit, the point's store, with the value the same selection held at entry,
each subscript read as written. The truth rows combine truth values. The
relation evaluates nothing: this is a function of the frame, with no store
and no access in its result, so it makes no operation, branch or
instruction of its own. -/
def evalRel (σ : RelSetting) (f : RelFrame σ) : Rel → Option Bool
  | .truth1 .bnot a => (evalRel σ f a).map (!·)
  | .truth1 _ _ => none
  | .truth2 .band a b =>
    match evalRel σ f a, evalRel σ f b with
    | some x, some y => some (x && y)
    | _, _ => none
  | .truth2 .bor a b =>
    match evalRel σ f a, evalRel σ f b with
    | some x, some y => some (x || y)
    | _, _ => none
  | .truth2 .bxor a b =>
    match evalRel σ f a, evalRel σ f b with
    | some x, some y => some (x != y)
    | _, _ => none
  | .truth2 .bnot _ _ => none
  | .cmp op a b =>
    match evalVal σ f a, evalVal σ f b with
    | some (.int x), some (.int y) => some (op.eval x y)
    | some (.other x), some (.other y) =>
      match op with
      | .eq => some (x.valueEq y)
      | .ne => some (!x.valueEq y)
      | _ => none
    | _, _ => none
  | .defined q a b =>
    match typeOf σ f.tyOf a with
    | some ty => evalQuery σ f q [ty] (.cons a (.cons b .nil))
    | none => none
  | .isV t neg v => (variantOperand σ f t).bind (holdsVariant σ neg v)
  | .paired a b =>
    -- evalVal preserves every non-integer tree. Both measures and
    -- integer leaves compare by mathematical value in Owned.same, and an
    -- integer is not the same as any other value.
    match evalVal σ f a, evalVal σ f b with
    | some (.int x), some (.int y) => some (x == y)
    | some (.other x), some (.other y) => some (x.same y)
    | some _, some _ => some false
    | _, _ => none
  | .unchanged t =>
    if t.endsInMeasure then
      match evalInt σ f t, evalInt σ f (.entry t) with
      | some x, some y => some (x == y)
      | _, _ => none
    else
      match readAt σ f false t, readAt σ f true t with
      | some (c, _, _), some (c', _, _) =>
        match c.value?, c'.value? with
        | some v, some v' => some (v.same v')
        | _, _ => none
      | _, _ => none
  | .bare t =>
    match t with
    | .row q tys args =>
      match tys.mapM σ.named with
      | some ts => if σ.rowQuery q then evalQuery σ f q ts args else none
      | none => none
    | _ => none

-- spec REL-1 e8ad10d4c785378c
/-- The domain atom a relation is, with its polarity: one infix `defined`
row, or one domain query row applied to values, positive as written and
negative under `bnot`. -/
def Rel.domAtom? (σ : RelSetting) (tyOf : String → Option σ.Ty) : Rel → Option (DomAtom σ.Ty)
  | .defined q a b =>
    (typeOf σ tyOf a).map fun ty => { row := q, tys := [ty], operands := [a, b], positive := true }
  | .bare (.row q tys args) =>
    if σ.rowQuery q then
      (tys.mapM σ.named).map fun ts =>
        { row := q, tys := ts, operands := args.toList, positive := true }
    else none
  | .truth1 .bnot a => (Rel.domAtom? σ tyOf a).map fun d => { d with positive := !d.positive }
  | _ => none

-- spec REL-4 3a2001c04aa248ee
/-- One conclusion of a range clause at one tuple: it holds wherever every
guard holds and every read it depends on is defined, those being the reads
its clause's guards form and the reads it forms itself, so that two
conclusions that read payloads of different variants each hold where their
own variant is held. -/
def concludes (σ : RelSetting) (f : RelFrame σ) (guards : List Rel) (c : Rel) : Prop :=
  (∀ t ∈ guards.flatMap Rel.reads ++ c.reads, t.definedIn σ f = true) →
  (∀ g ∈ guards, evalRel σ f g = some true) → evalRel σ f c = some true

/-- The same, decided. -/
def decideConclusion (σ : RelSetting) (f : RelFrame σ) (guards : List Rel) (c : Rel) : Bool :=
  !((guards.flatMap Rel.reads ++ c.reads).all fun t => t.definedIn σ f) ||
    !(guards.all fun g => evalRel σ f g == some true) || evalRel σ f c == some true

-- spec REL-1 d6a7597ce2965b69
/-- A range clause holds when, for every tuple of integers each within its
half-open range, each range read with the variables before it bound, each
conclusion holds wherever every guard holds and the reads that conclusion
depends on are defined. A range whose ends are not defined does not hold:
its reads are owed [REL-4]. -/
def holdsFrom (σ : RelSetting) (c : RangeClause) : RelFrame σ → List Binder → Prop
  | f, [] => ∀ r ∈ c.concl, concludes σ f c.guards r
  | f, b :: bs =>
    ∃ lo hi, evalInt σ f b.lo = some lo ∧ evalInt σ f b.hi = some hi ∧
      ∀ z, lo ≤ z → z < hi → holdsFrom σ c (f.bind b.var z) bs

/-- Whether a range clause holds in a frame. -/
def holdsRange (σ : RelSetting) (f : RelFrame σ) (c : RangeClause) : Prop :=
  holdsFrom σ c f c.binders

/-- The same, decided over the finite ranges. -/
def decideFrom (σ : RelSetting) (c : RangeClause) : RelFrame σ → List Binder → Bool
  | f, [] => c.concl.all fun r => decideConclusion σ f c.guards r
  | f, b :: bs =>
    match evalInt σ f b.lo, evalInt σ f b.hi with
    | some lo, some hi =>
      (List.range (hi - lo).toNat).all fun k => decideFrom σ c (f.bind b.var (lo + k)) bs
    | _, _ => false

/-- Whether a range clause holds in a frame, decided. -/
def decideRange (σ : RelSetting) (f : RelFrame σ) (c : RangeClause) : Bool :=
  decideFrom σ c f c.binders

/-- Whether what a clause states holds in a frame. -/
def Holds (σ : RelSetting) (f : RelFrame σ) : Stated → Prop
  | .rel r => evalRel σ f r = some true
  | .range c => holdsRange σ f c

/-- The same, decided. -/
def decideStated (σ : RelSetting) (f : RelFrame σ) : Stated → Bool
  | .rel r => evalRel σ f r == some true
  | .range c => decideRange σ f c

end Kernel
