module

public import Whitefoot.ReferenceSelection

/-!
# The places a row reads for a source place (GRAM-13, REF-4, PAR-1)

`FnReads.readFrom` resolves a place of the source to a root with steps and
offsets. The row of the statement walks the same tree by reading the store
(`withPlace`). `place_walk` relates them for every row that does not stop: the
row goes on from the place that the resolved steps select (`Walk`), with each
offset the number the row read for it, and it has read only the variable the
place goes through and the bindings its offsets name.

The row's reads are followed by `Seen`, for any way `get` to read a place, so
one proof serves a plain row, a row under a redirect and a member's row, whose
names stand for bindings of several activations (`goes_member`).

`Agrees` is what the source's types and the row's own table of steps have to
say alike. It names no machine.
-/

@[expose] public section


namespace Kernel.PlaceWalk

open ReferenceSelection

/-! ## Following the reads of a row -/

section Rows

variable {Q : Type} {get : Place → Option Held}

/-- The row passes its first reads and comes to another act than a read. -/
def Goes (get : Place → Option Held) : Row Q → Prop
  | .read p k => ∃ h, get p = some h ∧ Goes get (k h)
  | .outside _ => False
  | _ => True

theorem Goes.stop {why : String} {P : Prop} (h : Goes get (.outside why : Row Q)) : P := False.elim h

/-- From one row to what is left of it after the reads `ps`. -/
inductive Seen (get : Place → Option Held) : Row Q → List Place → Row Q → Prop
  | refl (r : Row Q) : Seen get r [] r
  | read {p : Place} {k : Held → Row Q} {h : Held} {ps : List Place} {r : Row Q} (got : get p = some h)
      (rest : Seen get (k h) ps r) : Seen get (.read p k) (p :: ps) r

theorem Seen.trans {a b r : Row Q} {ps qs : List Place} (x : Seen get a ps b) (y : Seen get b qs r) :
    Seen get a (ps ++ qs) r := by
  induction x with
  | refl => exact y
  | read got _ ih => exact .read got (ih y)

/-- What the store of a strand gives for a place that its row names. -/
def through (r : StrandReach) (s : Store) (p : Place) : Option Held := s.get? (p.redirectBy r.redirect)

/-- The access of a read of the row. -/
def readOf (r : StrandReach) (p : Place) : RowEvent :=
  .access { kind := .read, place := p.redirectBy r.redirect } none

theorem goes_of_ok {r : StrandReach} {row : Row Q} {s t : Store} {acc evs : List RowEvent} {ctl : Control Q}
    (ran : execRow r row s acc = .ok t evs ctl) : Goes (through r s) row := by
  induction row generalizing acc with
  | read p k ih =>
    rw [execRow] at ran
    dsimp only at ran
    split at ran
    · rename_i h _ got
      exact ⟨h, got, ih h ran⟩
    · cases ran
  | outside => cases ran
  | consume | write | claim | finish => trivial

/-- The reads are the first events the row makes, and leave the store. -/
theorem Seen.exec {r : StrandReach} {a b : Row Q} {ps : List Place} {s t : Store} {acc evs : List RowEvent}
    {ctl : Control Q} (seen : Seen (through r s) a ps b) (ran : execRow r a s acc = .ok t evs ctl) :
    execRow r b s (acc ++ ps.map (readOf r)) = .ok t evs ctl := by
  induction seen generalizing acc with
  | refl => rw [List.map_nil, List.append_nil]; exact ran
  | read got _ ih =>
    rw [execRow] at ran
    dsimp only at ran
    split at ran
    · rename_i h _ here
      cases Option.some.inj (here.symm.trans got)
      have rest := ih ran
      rw [List.append_assoc] at rest
      exact rest
    · cases ran

theorem goes_member {w : MemberAt} {own : ActId} {row : Row SourcePt} (go : Goes get (w.row own row)) :
    Goes (fun p => get (w.place own p)) row := by
  induction row with
  | read p k ih =>
    obtain ⟨h, got, rest⟩ := go
    exact ⟨h, got, ih h rest⟩
  | outside => exact go
  | consume | write | claim | finish => trivial

theorem Seen.member {w : MemberAt} {own : ActId} {a b : Row SourcePt} {ps : List Place}
    (seen : Seen (fun p => get (w.place own p)) a ps b) :
    Seen get (w.row own a) (ps.map (w.place own)) (w.row own b) := by
  induction seen with
  | refl => exact .refl _
  | read got _ ih => exact .read got ih

theorem goes_operand {w : MemberAt} {own : ActId} {row : Row Held} (go : Goes get (w.operand own row)) :
    Goes (fun p => get (w.place own p)) row := by
  induction row with
  | read p k ih =>
    obtain ⟨h, got, rest⟩ := go
    exact ⟨h, got, ih h rest⟩
  | outside => exact go
  | consume | write | claim | finish => trivial

theorem Seen.operand {w : MemberAt} {own : ActId} {a b : Row Held} {ps : List Place}
    (seen : Seen (fun p => get (w.place own p)) a ps b) :
    Seen get (w.operand own a) (ps.map (w.place own)) (w.operand own b) := by
  induction seen with
  | refl => exact .refl _
  | read got _ ih => exact .read got ih

end Rows

/-! ## What the types and the row's steps say alike -/

/-- The field a name selects of a type, as the reading resolves it. -/
def fieldOf (c : FnReads) (ty : Option MT) (x : String) : Option (Nat × Option MT) :=
  match ty with
  | some t => ((siteRelSetting c.src).field t x).map fun e => (e.1, some e.2)
  | none => (fieldIndex c.src x).map (·, none)

/-- Along the steps the reading resolves, the row's field is the type's, and
its subscript is by an offset and selects the slot of that offset [TYPE-12]. -/
def Agrees (c : FnReads) : Option MT → List Tree → Prop
  | _, [] => True
  | ty, s :: rest =>
    (∀ o x i ty', s.kids = [.leaf o, .leaf x] → fieldOf c ty x.text = some (i, ty') →
      (∀ j, c.prm.step c.src s = some j → j = i) ∧ Agrees c ty' rest) ∧
    (∀ o a o' e, s.kids = [.leaf o, a, .leaf o'] → ty.bind elementOf? = some e →
      c.prm.key c.src s = none ∧ (∀ sub, c.prm.subscript c.src s = some sub → sub = directSubscript) ∧
        Agrees c (some (.owned e)) rest) ∧
    ∀ ends run, rangeEnds? s = some ends → ty.bind sliceOf? = some run →
      (∀ sub, c.prm.subscript c.src s = some sub → sub = directSubscript) ∧ Agrees c (some run) rest

/-- The same of a whole place, whose steps after a referent step are taken of
what the variable refers to. -/
def PlaceAgrees (c : FnReads) (p : SPos) (t : Tree) : Prop :=
  ∀ x steps r, t.kids = .node "pbase" [.leaf x] :: steps → List.lookup x.text (scopeAt c.f p) = some r →
    match steps with
    | [] => True
    | s :: rest => if isReferentStep s then Agrees c (referentTy c.tys r) rest else Agrees c (c.tys.lookup r) (s :: rest)

/-! ## The offsets -/

/-- A number the row read for an offset that the statement evaluates. -/
def Valued (get : Place → Option Held) (act : ActId) : SiteOffset → Nat → Prop
  | .lit n, k => n = k
  | .value r _, k => ∃ z, get (Place.binding act r) = some (.owned (.int 64 false z)) ∧ z.toNat = k
  | _, _ => False

/-- The bindings the offsets name. -/
def Names (act : ActId) (os : List SiteOffset) (d : Place) : Prop :=
  ∃ r here, SiteOffset.value r here ∈ os ∧ d = Place.binding act r

/-- A valuation gives the offsets from number `n` on these values. -/
def Numbers (v : Valuation) (n : Nat) (ks : List Nat) : Prop := ∀ j k, ks[j]? = some k → v (.at (n + j)) = k

theorem Numbers.head {v : Valuation} {n k : Nat} {ks : List Nat} (h : Numbers v n (k :: ks)) : v (.at n) = k :=
  h 0 k rfl

theorem Numbers.tail {v : Valuation} {n k : Nat} {ks : List Nat} (h : Numbers v n (k :: ks)) :
    Numbers v (n + 1) ks := by
  intro j m at_
  have := h (j + 1) m at_
  rwa [show n + (j + 1) = n + 1 + j by omega] at this

section Walk

variable {Q : Type} {get : Place → Option Held} {c : FnReads} {p : SPos} {act : ActId} {entry : Bool}

/-- The atom of an offset reads at most the binding the offset names. -/
theorem atom_seen {a : Tree} {o : SiteOffset} (read : c.offsetOf p entry a = some o) {fuel : Nat} {k : Held → Row Q}
    (go : Goes get (withAtom c.prm c.src act (scopeAt c.f p) fuel a k)) :
    ∃ h ps, Seen get (withAtom c.prm c.src act (scopeAt c.f p) fuel a k) ps (k h) ∧ Goes get (k h) ∧
      (∀ z, h = .owned (.int 64 false z) → Valued get act o z.toNat) ∧ ∀ d ∈ ps, Names act [o] d := by
  cases fuel with
  | zero => simp only [withAtom, Goes] at go
  | succ n =>
    unfold FnReads.offsetOf at read
    split at read
    · rename_i t kids
      split at read
      · rename_i z value
        cases read
        have row : withAtom c.prm c.src act (scopeAt c.f p) (n + 1) a k = k (.owned (.int 64 false z)) := by
          rw [withAtom]
          simp only [kids, value]
        rw [row] at go ⊢
        refine ⟨_, [], .refl _, go, ?_, fun _ mem => by cases mem⟩
        intro z' eq
        cases eq
        exact rfl
      · cases read
    · rename_i y kids
      obtain ⟨r, found, kind⟩ := Option.bind_eq_some_iff.mp read
      split at kind
      · cases kind
        have row : withAtom c.prm c.src act (scopeAt c.f p) (n + 1) a k =
            withPlace c.prm c.src act (scopeAt c.f p) n (.node "place" [.node "pbase" [.leaf y]])
              fun q => .read q.place k := by
          rw [withAtom]
          simp only [kids]
          rfl
        cases n with
        | zero =>
          rw [row] at go
          simp only [withPlace, Goes] at go
        | succ n =>
          cases n with
          | zero =>
            rw [row, withPlace] at go
            simp only [Tree.kids, found, withSteps, Goes] at go
          | succ n =>
            have row' : withAtom c.prm c.src act (scopeAt c.f p) (n + 1 + 1 + 1) a k =
                .read (Place.binding act r) k := by
              rw [row, withPlace]
              simp only [Tree.kids, found, withSteps]
            rw [row'] at go ⊢
            obtain ⟨h, got, rest⟩ := go
            refine ⟨h, [_], .read got (.refl _), rest, ?_, ?_⟩
            · intro z eq
              subst eq
              exact ⟨z, got, rfl⟩
            · intro d mem
              exact ⟨r, p, List.mem_singleton_self _, List.mem_singleton.mp mem⟩
      · cases kind
    · cases read

/-- The second resolved place is the first with these steps and offsets. -/
structure Adds (q r : ResolvedPlace) (added : List (StepR String)) (os : List SiteOffset) : Prop where
  place : r.place = if q.current.isSome then q.place else ⟨q.place.root, q.place.steps ++ added⟩
  offsets : r.offsets = q.offsets ++ os
  current : r.current = q.current.map fun t => { t with steps := t.steps ++ added }

theorem Adds.refl (q : ResolvedPlace) : Adds q q [] [] := by
  refine ⟨?_, (List.append_nil _).symm, ?_⟩
  · simp
  · cases q.current <;> simp

theorem Adds.step {q r : ResolvedPlace} {s : StepR String} {os more : List SiteOffset} {ty : Option MT}
    {added : List (StepR String)} (h : Adds (q.step s os ty) r added more) : Adds q r (s :: added) (os ++ more) := by
  obtain ⟨place, off, cur⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [place]
    cases now : q.current <;> simp [ResolvedPlace.step, now]
  · rw [off]
    simp [ResolvedPlace.step]
  · rw [cur]
    cases now : q.current <;> simp [ResolvedPlace.step, now]

/-- From a selection `x` the row goes on from the place that the steps added
to `q` select, whatever valuation has the numbers it read. -/
structure Found (get : Place → Option Held) (act : ActId) (row : Row Q) (k : KeyedPlace → Row Q) (x : Sel)
    (q r : ResolvedPlace) (kp : KeyedPlace) (ps : List Place) (added : List (StepR String))
    (os : List SiteOffset) (ks : List Nat) (ds : List Place) : Prop where
  seen : Seen get row ps (k kp)
  goes : Goes get (k kp)
  adds : Adds q r added os
  count : ks.length = os.length
  values : ∀ (i : Nat) (o : SiteOffset) (n : Nat), os[i]? = some o → ks[i]? = some n → Valued get act o n
  walk : ∀ v, Numbers v q.offsets.length ks → Walk v x added (.one kp.place) ds
  reads : ∀ d ∈ ps, Names act os d

def Finds (get : Place → Option Held) (act : ActId) (row : Row Q) (k : KeyedPlace → Row Q) (x : Sel)
    (q r : ResolvedPlace) : Prop := ∃ kp ps added os ks ds, Found get act row k x q r kp ps added os ks ds

private theorem Names.more {os more : List SiteOffset} {d : Place} (h : Names act os d) (sub : ∀ o ∈ os, o ∈ more) :
    Names act more d := by
  obtain ⟨r, here, mem, eq⟩ := h
  exact ⟨r, here, sub _ mem, eq⟩

/-- One step that evaluates no offset. -/
private theorem Finds.field {row next : Row Q} {k : KeyedPlace → Row Q} {x y : Sel} {q r : ResolvedPlace}
    {s : StepR String} {ty : Option MT} (same : row = next) (hop : ∀ v, Hop v x s y [])
    (rest : Finds get act next k y (q.step s [] ty) r) : Finds get act row k x q r := by
  obtain ⟨kp, ps, added, os, ks, ds, F⟩ := rest
  refine ⟨kp, ps, s :: added, os, ks, [] ++ ds, same ▸ F.seen, F.goes, F.adds.step, F.count, F.values, ?_, F.reads⟩
  intro v numbers
  refine .cons (hop v) (F.walk v ?_)
  simpa [ResolvedPlace.step] using numbers

/-- One step that evaluates one offset. -/
private theorem Finds.index {row next : Row Q} {k : KeyedPlace → Row Q} {x y : Sel} {q r : ResolvedPlace}
    {s : StepR String} {ty : Option MT} {o : SiteOffset} {n : Nat} {ps ds : List Place}
    (first : Seen get row ps next) (value : Valued get act o n) (names : ∀ d ∈ ps, Names act [o] d)
    (hop : ∀ v : Valuation, v (.at q.offsets.length) = n → Hop v x s y ds)
    (rest : Finds get act next k y (q.step s [o] ty) r) : Finds get act row k x q r := by
  obtain ⟨kp, ps', added, os, ks, ds', F⟩ := rest
  refine ⟨kp, ps ++ ps', s :: added, o :: os, n :: ks, ds ++ ds', first.trans F.seen, F.goes, F.adds.step,
    by simp [F.count], ?_, ?_, ?_⟩
  · intro i o' m at_ num
    cases i with
    | zero =>
      cases at_
      cases num
      exact value
    | succ i => exact F.values i o' m at_ num
  · intro v numbers
    refine .cons (hop v numbers.head) (F.walk v ?_)
    have len : (q.step s [o] ty).offsets.length = q.offsets.length + 1 := by simp [ResolvedPlace.step]
    rw [len]
    exact numbers.tail
  · intro d mem
    rcases List.mem_append.mp mem with early | late
    · exact (names d early).more fun o' h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self
    · exact (F.reads d late).more fun o' h => List.mem_cons_of_mem _ h

/-- A range step evaluates two. -/
private theorem Finds.range {row next : Row Q} {k : KeyedPlace → Row Q} {x y : Sel} {q r : ResolvedPlace}
    {s : StepR String} {ty : Option MT} {lo hi : SiteOffset} {l h : Nat} {ps ds : List Place}
    (first : Seen get row ps next) (low : Valued get act lo l) (high : Valued get act hi h)
    (names : ∀ d ∈ ps, Names act [lo, hi] d)
    (hop : ∀ v : Valuation, v (.at q.offsets.length) = l → v (.at (q.offsets.length + 1)) = h → Hop v x s y ds)
    (rest : Finds get act next k y (q.step s [lo, hi] ty) r) : Finds get act row k x q r := by
  obtain ⟨kp, ps', added, os, ks, ds', F⟩ := rest
  refine ⟨kp, ps ++ ps', s :: added, lo :: hi :: os, l :: h :: ks, ds ++ ds', first.trans F.seen, F.goes, F.adds.step,
    by simp [F.count], ?_, ?_, ?_⟩
  · intro i o m at_ num
    match i with
    | 0 =>
      cases at_
      cases num
      exact low
    | 1 =>
      cases at_
      cases num
      exact high
    | i + 2 => exact F.values i o m at_ num
  · intro v numbers
    refine .cons (hop v numbers.head numbers.tail.head) (F.walk v ?_)
    have len : (q.step s [lo, hi] ty).offsets.length = q.offsets.length + 1 + 1 := by simp [ResolvedPlace.step]
    rw [len]
    exact numbers.tail.tail
  · intro d mem
    rcases List.mem_append.mp mem with early | late
    · exact (names d early).more fun o h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · rw [List.mem_singleton.mp h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact (F.reads d late).more fun o h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-! ## The steps -/

private theorem cell_known (ty : Option MT) : (siteRangeKind (sequenceCell ty)).isSome = true := by
  unfold sequenceCell
  split <;> rfl

theorem range_kids {s lo hi : Tree} (ends : rangeEnds? s = some (lo, hi)) :
    ∃ o more, s.kids = .leaf o :: lo :: more ∧ hasNode more "range_tail" = true := by
  unfold rangeEnds? at ends
  split at ends
  · rename_i o a more kids
    split at ends
    · rename_i pr x b found
      cases ends
      have named := List.find?_some found
      exact ⟨o, more, kids, List.any_eq_true.mpr ⟨_, List.mem_of_find?_eq_some found, named⟩⟩
    · cases ends
  · cases ends

private theorem range_row {s lo hi : Tree} (ends : rangeEnds? s = some (lo, hi)) {n : Nat} (base : KeyedPlace)
    (rest : List Tree) (k : KeyedPlace → Row Q) :
    withSteps c.prm c.src act (scopeAt c.f p) (n + 1) base (s :: rest) k =
      withRangeStep c.prm c.src act (scopeAt c.f p) n base.borrowed s rest k := by
  obtain ⟨o, more, kids, tail⟩ := range_kids ends
  rw [withSteps]
  simp only [kids]
  cases lo <;> rcases more with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_, _⟩⟩⟩ <;>
    first
      | (exfalso; revert tail; simp [hasNode, Tree.prod]; done)
      | simp only [tail, ↓reduceIte]

/-- What the reading resolves of a step with a range. -/
private theorem range_select {s lo hi : Tree} (ends : rangeEnds? s = some (lo, hi)) {q r : ResolvedPlace}
    {rest : List Tree} (read : c.selectSteps p entry q (s :: rest) = some r) :
    ∃ run l h, q.ty.bind sliceOf? = some run ∧ c.offsetOf p entry lo = some l ∧ c.offsetOf p entry hi = some h ∧
      c.selectSteps p entry (q.step (.range (sequenceCell q.ty) (.at q.offsets.length) (.at (q.offsets.length + 1)))
        [l, h] (some run)) rest = some r := by
  obtain ⟨o, more, kids, tail⟩ := range_kids ends
  rw [FnReads.selectSteps] at read
  split at read
  · rename_i two
    rw [kids] at two
    cases two
    cases tail
  · rename_i three
    rw [kids] at three
    cases three
    cases tail
  · split at read
    · rename_i run a b typed both
      cases ends.symm.trans both
      split at read
      · rename_i l h low high
        exact ⟨run, l, h, typed, low, high, read⟩
      · cases read
    · cases read

private def Steps (Q : Type) (get : Place → Option Held) (c : FnReads) (p : SPos) (act : ActId) (entry : Bool)
    (fuel : Nat) : Prop :=
  ∀ (base : KeyedPlace) (q r : ResolvedPlace) (steps : List Tree) (k : KeyedPlace → Row Q),
    c.selectSteps p entry q steps = some r → Agrees c q.ty steps →
    Goes get (withSteps c.prm c.src act (scopeAt c.f p) fuel base steps k) →
    Finds get act (withSteps c.prm c.src act (scopeAt c.f p) fuel base steps k) k (.one base.place) q r

private def Elements (Q : Type) (get : Place → Option Held) (c : FnReads) (p : SPos) (act : ActId) (entry : Bool)
    (fuel : Nat) : Prop :=
  ∀ (b : RunBase) (es keys : List Place) (q r : ResolvedPlace) (steps : List Tree) (k : KeyedPlace → Row Q),
    c.selectSteps p entry q steps = some r → Agrees c q.ty steps →
    Goes get (withElement c.prm c.src act (scopeAt c.f p) fuel (.range b es keys) steps k) →
    Finds get act (withElement c.prm c.src act (scopeAt c.f p) fuel (.range b es keys) steps k) k (.elems b es) q r

private def Ranges (Q : Type) (get : Place → Option Held) (c : FnReads) (p : SPos) (act : ActId) (entry : Bool)
    (fuel : Nat) : Prop :=
  ∀ (base : Held) (x : Sel) (q r : ResolvedPlace) (s : Tree) (rest : List Tree) (k : KeyedPlace → Row Q),
    ReferenceSelection.Holds base x → (∀ b es keys, base = .range b es keys → b.keyed = false) →
    c.selectSteps p entry q (s :: rest) = some r → Agrees c q.ty (s :: rest) →
    Goes get (withRangeStep c.prm c.src act (scopeAt c.f p) fuel base s rest k) →
    Finds get act (withRangeStep c.prm c.src act (scopeAt c.f p) fuel base s rest k) k x q r

private theorem steps_succ {n : Nat} (steps_ : Steps Q get c p act entry n) (ranges : Ranges Q get c p act entry n) :
    Steps Q get c p act entry (n + 1) := by
  intro base q r steps k read agree go
  cases steps with
  | nil =>
    rw [FnReads.selectSteps] at read
    cases read
    have row : withSteps c.prm c.src act (scopeAt c.f p) (n + 1) base [] k = k base := by rw [withSteps]
    rw [row] at go ⊢
    exact ⟨base, [], [], [], [], [], .refl _, go, .refl _, rfl, fun _ _ _ h => by simp at h, fun _ _ => .nil _,
      fun _ h => by cases h⟩
  | cons s rest =>
    have whole := read
    rw [FnReads.selectSteps] at read
    split at read
    · rename_i o x kids
      obtain ⟨⟨i, ty⟩, field, more⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨same, after⟩ := agree.1 o x i ty kids field
      cases step : c.prm.step c.src s with
      | none =>
        rw [withSteps] at go
        simp only [kids, step, Goes] at go
      | some j =>
        have row : withSteps c.prm c.src act (scopeAt c.f p) (n + 1) base (s :: rest) k =
            withSteps c.prm c.src act (scopeAt c.f p) n (base.below [j]) rest k := by
          rw [withSteps]
          simp only [kids, step]
          try rfl
        rw [row] at go
        have is := same j step
        subst j
        exact .field row (fun _ => .field base.place i) (steps_ _ _ _ _ _ more after go)
    · rename_i o a o' kids
      split at read
      · rename_i e f typed offset
        obtain ⟨plain, direct, after⟩ := agree.2.1 o a o' e kids typed
        have row : withSteps c.prm c.src act (scopeAt c.f p) (n + 1) base (s :: rest) k =
            withAtom c.prm c.src act (scopeAt c.f p) n a fun h =>
              match h with
              | .owned (.int 64 false i) =>
                match c.prm.subscript c.src s with
                | some sub =>
                  withSlot sub base.place i.toNat fun q =>
                    withSteps c.prm c.src act (scopeAt c.f p) n { place := q, keys := base.keys } rest k
                | none => .outside "a subscript waits for part L4"
              | _ => .outside "a subscript offset that is no u64" := by
          rw [withSteps]
          simp only [kids, plain]
          rfl
        rw [row] at go ⊢
        obtain ⟨h, ps, seen, rest_, value, names⟩ := atom_seen offset go
        revert seen rest_ value
        cases sub : c.prm.subscript c.src s with
        | none =>
          dsimp only
          split <;> exact fun _ no _ => no.stop
        | some cell =>
          cases direct cell sub
          dsimp only
          split
          · rename_i i
            intro seen rest_ value
            refine .index (n := i.toNat) (ds := [base.place]) seen (value i rfl) names ?_
              (steps_ { place := base.place.below (Layout.slotPath i.toNat), keys := base.keys } _ _ _ _ read after rest_)
            intro v is
            have hop := Hop.index (v := v) base.place (sequenceCell q.ty) (.at q.offsets.length) (cell_known _)
            rw [is] at hop
            exact hop
          · exact fun _ no _ => no.stop
      · cases read
    · split at read
      · rename_i run lo hi _ ends
        have row := range_row (c := c) (p := p) (act := act) (n := n) ends base rest k
        rw [row] at go ⊢
        exact ranges _ _ q r s rest k rfl (fun _ _ _ no => by cases no) whole agree go
      · cases read

private theorem elements_succ {n : Nat} (steps_ : Steps Q get c p act entry n) :
    Elements Q get c p act entry (n + 1) := by
  intro b es keys q r steps k read agree go
  cases steps with
  | nil =>
    rw [withElement] at go
    exact go.stop
  | cons s rest =>
    rw [FnReads.selectSteps] at read
    split at read
    · rename_i o x kids
      rw [withElement] at go
      simp [kids, Tree.prod, Goes] at go
    · rename_i o a o' kids
      split at read
      · rename_i e f typed offset
        obtain ⟨_, _, after⟩ := agree.2.1 o a o' e kids typed
        by_cases atom : a.prod = "atom"
        · have row : withElement c.prm c.src act (scopeAt c.f p) (n + 1) (.range b es keys) (s :: rest) k =
              withAtom c.prm c.src act (scopeAt c.f p) n a fun i =>
                match i with
                | .owned (.int 64 false m) =>
                  match derefStep (.range b es keys) (.index m.toNat) with
                  | some (.inl q) => withSteps c.prm c.src act (scopeAt c.f p) n { place := q, keys := keys } rest k
                  | _ => .outside "a subscript past the elements of a range reference"
                | _ => .outside "a subscript offset that is no u64" := by
            rw [withElement]
            simp only [kids, atom, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            rfl
          rw [row] at go ⊢
          obtain ⟨h, ps, seen, rest_, value, names⟩ := atom_seen offset go
          revert seen rest_ value
          split
          · rename_i m
            cases at_ : es[m.toNat]? with
            | none =>
              intro _ no
              simp only [derefStep, at_, Option.map_none, Goes] at no
            | some d =>
              simp only [derefStep, at_, Option.map_some]
              intro seen rest_ value
              refine .index (n := m.toNat) (ds := []) seen (value m rfl) names ?_
                (steps_ { place := d, keys := keys } _ _ _ _ read after rest_)
              intro v is
              exact .element b es (sequenceCell q.ty) (.at q.offsets.length) d (cell_known _) (by rw [is]; exact at_)
          · exact fun _ no _ => no.stop
        · rw [withElement] at go
          have other : (a.prod != "atom") = true := by simp [atom]
          simp only [kids, other, ↓reduceIte, Goes] at go
      · cases read
    · split at read
      · rename_i run lo hi _ ends
        obtain ⟨o, more, kids, tail⟩ := range_kids ends
        rw [withElement] at go
        simp only [kids, tail, ↓reduceIte] at go
        split at go <;> exact (show False from go).elim
      · cases read

private theorem ranges_succ {n : Nat} (elements : Elements Q get c p act entry n) :
    Ranges Q get c p act entry (n + 1) := by
  intro base x q r s rest k held unkeyed read agree go
  cases ends : rangeEnds? s with
  | none =>
    rw [withRangeStep] at go
    simp only [ends, Goes] at go
  | some both =>
    obtain ⟨lo, hi⟩ := both
    obtain ⟨run, l, h, typed, low, high, more⟩ := range_select ends read
    obtain ⟨direct, after⟩ := agree.2.2 _ run ends typed
    have row : withRangeStep c.prm c.src act (scopeAt c.f p) (n + 1) base s rest k =
        withAtom c.prm c.src act (scopeAt c.f p) n lo fun a => withAtom c.prm c.src act (scopeAt c.f p) n hi fun b =>
          withRun (c.prm.subscript c.src s) base a b fun run =>
            withElement c.prm c.src act (scopeAt c.f p) n run rest k := by
      rw [withRangeStep]
      simp only [ends]
      try rfl
    rw [row] at go ⊢
    obtain ⟨a, ps, seen, go, lower, names⟩ := atom_seen low go
    obtain ⟨b, ps', seen', go, upper, names'⟩ := atom_seen high go
    have all := seen.trans seen'
    have named : ∀ d ∈ ps ++ ps', Names act [l, h] d := by
      intro d mem
      rcases List.mem_append.mp mem with early | late
      · exact (names d early).more fun o m => by rw [List.mem_singleton.mp m]; exact List.mem_cons_self
      · exact (names' d late).more fun o m => by
          rw [List.mem_singleton.mp m]; exact List.mem_cons_of_mem _ List.mem_cons_self
    clear seen seen'
    revert lower go upper all
    unfold withRun
    split
    · rename_i i j
      by_cases order : j.toNat < i.toNat
      · rw [ite_eq_left order]
        exact fun _ no _ _ => no.stop
      rw [ite_eq_right order]
      cases base with
      | owned => exact held.elim
      | range b es keys =>
        cases held
        by_cases short : es.length < j.toNat
        · dsimp only
          rw [ite_eq_left short]
          exact fun _ no _ _ => no.stop
        dsimp only
        rw [ite_eq_right short]
        intro lower go upper all
        refine .range (l := i.toNat) (h := j.toNat) (ds := []) all (lower i rfl) (upper j rfl) named ?_
          (elements _ _ _ _ _ _ _ more after go)
        intro v is is'
        have hop := Hop.slice (v := v) b es (sequenceCell q.ty) (.at q.offsets.length) (.at (q.offsets.length + 1))
          (cell_known _) (unkeyed b es keys rfl)
        rw [is, is'] at hop
        exact hop
      | ref d keys =>
        cases held
        dsimp only
        cases sub : c.prm.subscript c.src s with
        | none => exact fun _ no _ _ => no.stop
        | some cell =>
          cases direct cell sub
          intro lower go upper all
          refine .range (l := i.toNat) (h := j.toNat) (ds := [d]) all (lower i rfl) (upper j rfl) named ?_
            (elements (Place.run d) (slotPlaces directSubscript d 0 0 (offsets i.toNat j.toNat)) keys _ _ _ _ more after go)
          intro v is is'
          have hop := Hop.range (v := v) d (sequenceCell q.ty) (.at q.offsets.length) (.at (q.offsets.length + 1))
            (cell_known _)
          rw [is, is'] at hop
          exact hop
    · exact fun _ no _ _ => no.stop

private theorem all_steps (fuel : Nat) :
    Steps Q get c p act entry fuel ∧ Elements Q get c p act entry fuel ∧ Ranges Q get c p act entry fuel := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ go
      rw [withSteps] at go
      exact go.stop
    · intro _ _ _ _ _ _ _ _ _ go
      rw [withElement] at go
      exact go.stop
    · intro _ _ _ _ _ _ _ _ _ _ _ go
      rw [withRangeStep] at go
      exact go.stop
  | succ n ih => exact ⟨steps_succ ih.1 ih.2.2, elements_succ ih.1, ranges_succ ih.2.1⟩

/-! ## A whole place -/

/-- Where the walk of a place begins: at the binding it names, or at what the
variable it goes through holds, which the row reads first. -/
inductive Begins (get : Place → Option Held) (c : FnReads) (p : SPos) (act : ActId) (t : Tree)
    (target : Option TargetPlace) : ResolvedPlace → Sel → List Place → Prop
  | direct (r : String) (ty : Option MT) (no : through? c.f p t = none)
      (found : ∃ y, List.lookup y (scopeAt c.f p) = some r) :
      Begins get c p act t target { place := ⟨.binding r, []⟩, ty } (.one (Place.binding act r)) []
  | referent (r : String) (q : TargetPlace) (ty : Option MT) (h : Held) (x : Sel) (by_ : through? c.f p t = some r)
      (is : target = some q) (got : get (Place.binding act r) = some h) (held : ReferenceSelection.Holds h x) :
      Begins get c p act t target { toTargetPlace := q, ty } x [Place.binding act r]

/-- **The walk of a place.** A row that evaluates the place and does not stop
goes on from the place that the resolved steps select. It has read the
variable the place goes through, if any, and the bindings of its offsets. -/
theorem place_walk {t : Tree} {target : Option TargetPlace} {r : ResolvedPlace}
    (read : c.readFrom p t target entry = some r) (agree : PlaceAgrees c p t)
    (unkeyed : ∀ x b es keys, through? c.f p t = some x → get (Place.binding act x) = some (.range b es keys) →
      b.keyed = false) {fuel : Nat} {k : KeyedPlace → Row Q}
    (go : Goes get (withPlace c.prm c.src act (scopeAt c.f p) fuel t k)) :
    ∃ start x first row, Begins get c p act t target start x first ∧
      Seen get (withPlace c.prm c.src act (scopeAt c.f p) fuel t k) first row ∧ Finds get act row k x start r := by
  cases fuel with
  | zero =>
    rw [withPlace] at go
    exact go.stop
  | succ n =>
    unfold FnReads.readFrom at read
    split at read
    · rename_i x steps kids
      obtain ⟨b, found, read⟩ := Option.bind_eq_some_iff.mp read
      have said := agree x steps b kids found
      have row : withPlace c.prm c.src act (scopeAt c.f p) (n + 1) t k =
          withSteps c.prm c.src act (scopeAt c.f p) n { place := Place.binding act b } steps k := by
        rw [withPlace]
        simp only [kids, found]
        try rfl
      rw [row] at go ⊢
      cases steps with
      | nil =>
        cases read
        have no : through? c.f p t = none := by simp [through?, kids]
        exact ⟨_, _, [], _, .direct b (c.tys.lookup b) no ⟨_, found⟩, .refl _,
          (all_steps (entry := entry) n).1 _ _ _ [] k (by rw [FnReads.selectSteps]) trivial go⟩
      | cons s rest =>
        dsimp only at read said
        by_cases step : isReferentStep s = true
        · rw [ite_eq_left step] at read said
          obtain ⟨q, is, more⟩ := Option.bind_eq_some_iff.mp read
          have by_ : through? c.f p t = some b := by simp [through?, kids, step, found]
          cases n with
          | zero =>
            rw [withSteps] at go
            exact go.stop
          | succ n =>
            obtain ⟨o, leaf⟩ : ∃ o, s.kids = [.leaf o] := by
              unfold isReferentStep at step
              split at step
              · exact ⟨_, by assumption⟩
              · cases step
            have row' : withSteps c.prm c.src act (scopeAt c.f p) (n + 1) { place := Place.binding act b } (s :: rest) k =
                .read (Place.binding act b) fun h =>
                  match (generalizing := false) h, rest with
                  | .ref _ _, _ =>
                    match derefStep h .whole with
                    | some (.inl q) =>
                      withSteps c.prm c.src act (scopeAt c.f p) n { place := q, keys := h.selectors } rest k
                    | _ => .outside "a referent step of a value that is no reference"
                  | .range _ _ _, s' :: more =>
                    if hasNode s'.kids "range_tail" then
                      withRangeStep c.prm c.src act (scopeAt c.f p) n h s' more k
                    else withElement c.prm c.src act (scopeAt c.f p) n h (s' :: more) k
                  | .range _ _ _, [] => .outside "a range reference's referent read whole"
                  | .owned _, _ => .outside "a referent step of a value that is no reference" := by
              rw [withSteps]
              simp only [leaf]
              try rfl
            rw [row'] at go ⊢
            obtain ⟨h, got, go⟩ := go
            cases h with
            | owned v => exact (show False from go).elim
            | ref d keys =>
              exact ⟨_, _, _, _, .referent b q (referentTy c.tys b) _ (.one d) by_ is got rfl,
                .read got (.refl _), (all_steps n).1 { place := d, keys := keys } _ _ _ _ more said go⟩
            | range d es keys =>
              cases rest with
              | nil => exact (show False from go).elim
              | cons s' tail =>
                dsimp only at go
                refine ⟨_, _, _, _, .referent b q (referentTy c.tys b) _ (.elems d es) by_ is got rfl,
                  .read got (.refl _), ?_⟩
                dsimp only
                by_cases ranged : hasNode s'.kids "range_tail" = true
                · rw [ite_eq_left ranged] at go ⊢
                  exact (all_steps n).2.2 _ _ _ _ _ _ _ rfl
                    (fun _ _ _ eq => by cases eq; exact unkeyed b d es keys by_ got) more said go
                · rw [ite_eq_right ranged] at go ⊢
                  exact (all_steps n).2.1 _ _ _ _ _ _ _ more said go
        · rw [ite_eq_right step] at read said
          have no : through? c.f p t = none := by simp [through?, kids, step]
          split at read
          · cases read
          · cases read
          · exact ⟨_, _, [], _, .direct b (c.tys.lookup b) no ⟨_, found⟩, .refl _, (all_steps n).1 _ _ _ _ _ read said go⟩
    · cases read

end Walk

#print axioms place_walk
#print axioms Seen.exec
#print axioms goes_member
#print axioms goes_operand

end Kernel.PlaceWalk
