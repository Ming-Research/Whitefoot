module

public import Whitefoot.ReadProgram.HostChecks
public import Whitefoot.SafetyProof.HostReplay
public import Whitefoot.DescribeProof.MovedRows

/-! # What the operands of a host call access [GRAM-13, OWN-16]

The reader's check (`ReadProgram.hostOperandsFit`) says of the tree of an
operand whether its evaluation takes a value, and by which binding it chooses
a place. The row that evaluates the operand keeps to that. -/

@[expose] public section

namespace Kernel.MemberEntry

open DescribeProof ReadProgram

/-! ## Trees with no moved offset -/

theorem everyNodes_mem {test : Tree → Bool} {ks : List Tree} :
    everyNodes test ks = true ↔ ∀ k ∈ ks, everyNode test k = true := by
  induction ks with
  | nil => simp [everyNodes]
  | cons k ks ih => simp [everyNodes, ih]

/-- No step below the tree evaluates a move. -/
def Kept (t : Tree) : Prop := everyNode offsetRead t = true

theorem Kept.here {t : Tree} (h : Kept t) : offsetRead t = true := by
  cases t with
  | leaf _ => rfl
  | node p ks =>
    unfold Kept at h
    rw [everyNode] at h
    exact (Bool.and_eq_true_iff.mp h).1

theorem Kept.kid {t k : Tree} (h : Kept t) (mem : k ∈ t.kids) : Kept k := by
  cases t with
  | leaf _ => cases mem
  | node p ks =>
    unfold Kept at h
    rw [everyNode] at h
    exact everyNodes_mem.mp (Bool.and_eq_true_iff.mp h).2 k mem

/-- A place cut after some of its steps. -/
theorem Kept.cut {t : Tree} (h : Kept t) (two : t.kids ≠ []) {ks : List Tree} (front : ks <+: t.kids) :
    Kept (.node t.prod ks) := by
  cases t with
  | leaf _ => exact absurd rfl two
  | node p all =>
    unfold Kept
    rw [everyNode, Bool.and_eq_true_iff]
    refine ⟨?_, everyNodes_mem.mpr fun k mem => h.kid (front.subset mem)⟩
    have here := h.here
    obtain ⟨more, eq⟩ := front
    have eq : ks ++ more = all := eq
    subst eq
    cases ks with
    | nil => rfl
    | cons o ks =>
      cases ks with
      | nil => rfl
      | cons a ks => exact here

/-- The atom a step writes after its first word is read. -/
theorem Kept.atom {t o a : Tree} {more : List Tree} (h : Kept t) (kids : t.kids = o :: a :: more)
    (word : isWord o = true ∨ t.prod = "range_tail") : readAtom a = true := by
  have kept : Kept a := h.kid (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have here := h.here
  cases t with
  | leaf _ => cases kids
  | node p ks =>
    have kids : ks = o :: a :: more := kids
    subst kids
    unfold readAtom
    rw [Bool.and_eq_true_iff]
    refine ⟨?_, kept⟩
    unfold offsetRead at here
    rcases word with word | word
    · simpa [word] using here
    · have word : p = "range_tail" := word
      simpa [word] using here

theorem readAtom_kept {a : Tree} (h : readAtom a = true) : Kept a := (Bool.and_eq_true_iff.mp h).2

theorem readAtom_still {a p : Tree} {t : Tok} (h : readAtom a = true) (kids : a.kids = [.leaf t, p]) : False := by
  have none_ := (Bool.and_eq_true_iff.mp h).1
  unfold movedPlace? at none_
  rw [kids] at none_
  cases none_

theorem Kept.last {t s : Tree} (h : Kept t) (last : t.kids.getLast? = some s) : Kept s :=
  h.kid (List.mem_of_getLast? last)

theorem Kept.shorter {t s : Tree} (h : Kept t) (last : t.kids.getLast? = some s) : Kept (.node t.prod t.kids.dropLast) :=
  h.cut (by intro none_; rw [none_] at last; cases last) (List.dropLast_prefix _)

theorem Kept.holder {b holder : Tree} (h : Kept b) (is : referentHolder? b = some holder) : Kept holder := by
  unfold referentHolder? at is
  split at is
  · cases is
    refine h.cut (fun none_ => ?_) (List.dropLast_prefix _)
    rename_i referent
    rw [none_] at referent
    cases referent
  · cases is

theorem Kept.ends {s lo hi : Tree} (h : Kept s) (is : rangeEnds? s = some (lo, hi)) :
    readAtom lo = true ∧ readAtom hi = true := by
  unfold rangeEnds? at is
  split at is
  · rename_i o lo' rest kids
    split at is
    · rename_i q d hi' found
      cases is
      have named : q = "range_tail" := by
        have is := List.find?_some found
        exact eq_of_beq is
      subst named
      have tail : Kept (.node "range_tail" [d, hi]) := h.kid (by
        rw [kids]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some found)))
      exact ⟨h.atom kids (.inl rfl), tail.atom rfl (.inr rfl)⟩
    · cases is
  · cases is

/-! ## The rows of operands that are read -/

/-- The row only reads. -/
abbrev Reads : Row SourcePt → Prop := Touches (fun _ => True) (fun _ => False)

namespace Reads

theorem step (p : Place) {k : Held → Row SourcePt} (h : ∀ v, Reads (k v)) : Reads (.read p k) := .read p k trivial h

variable {k : Held → Row SourcePt} (hk : ∀ h, Reads (k h))
include hk

theorem run (sub? : Option Subscript) (base lo hi : Held) : Reads (withRun sub? base lo hi k) := by
  simp only [withRun]
  repeat' first
    | exact .outside _
    | exact hk _
    | (apply step; intro)
    | split

theorem descriptor (d : DescriptorBorrow) (q : KeyedPlace) (i : Held) : Reads (withDescriptor d q i k) := by
  unfold withDescriptor
  repeat' first
    | exact .outside _
    | exact run hk _ _ _ _
    | (apply step; intro)
    | split

theorem count (h : Held) : Reads (withCount k h) := by
  simp only [withCount]
  split <;> first | exact hk _ | exact .outside _

theorem mapEntries (p q : KeyedPlace) : Reads (Row.mapEntries p.borrowed q.borrowed k) := by
  refine step q.place fun h => ?_
  cases h with
  | owned v =>
    dsimp only
    cases Prelude.KeySet.ofOwned v with
    | some keys => exact hk _
    | none => exact .outside _
  | ref | range => exact .outside _

omit hk

theorem entriesLength {k : Place → List Place → Row SourcePt} (hk : ∀ q ks, Reads (k q ks)) (h : Held) :
    Reads (withEntriesLength k h) := by
  simp only [withEntriesLength]
  split <;> first | exact hk _ _ | exact .outside _

theorem keyBytes {k : Prelude.MapKey → Row SourcePt} (hk : ∀ key, Reads (k key)) (ps : List Place) :
    Reads (Row.readKeyBytes ps k) := by
  induction ps generalizing k with
  | nil => exact hk []
  | cons p ps ih =>
    refine step p fun h => ?_
    cases h with
    | owned v =>
      dsimp only
      cases Prelude.KeySet.byte (some v) with
      | some b => exact ih fun key => hk (b :: key)
      | none => exact .outside _
    | ref | range => exact .outside _

/-- An operand with no moved offset is evaluated by reads alone. -/
theorem operands (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat) :
    (∀ n (k : Held → Row SourcePt), readAtom n = true → (∀ h, Reads (k h)) → Reads (withAtom prm src act scope fuel n k)) ∧
    (∀ n (k : KeyedPlace → Row SourcePt), Kept n → (∀ q, Reads (k q)) → Reads (withPlace prm src act scope fuel n k)) ∧
    (∀ p ss (k : KeyedPlace → Row SourcePt), (∀ s ∈ ss, Kept s) → (∀ q, Reads (k q)) →
      Reads (withSteps prm src act scope fuel p ss k)) ∧
    (∀ r (k : Held → Row SourcePt), Kept (r.holder.getD r.base) → readAtom r.lo = true → readAtom r.hi = true →
      (∀ h, Reads (k h)) → Reads (withRunOf prm src act scope fuel r k)) ∧
    (∀ h s ss (k : KeyedPlace → Row SourcePt), Kept s → (∀ s ∈ ss, Kept s) → (∀ q, Reads (k q)) →
      Reads (withRangeStep prm src act scope fuel h s ss k)) ∧
    (∀ h ss (k : KeyedPlace → Row SourcePt), (∀ s ∈ ss, Kept s) → (∀ q, Reads (k q)) →
      Reads (withElement prm src act scope fuel h ss k)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;> exact .outside _
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    have runs : ∀ {p : Tree} {r : RunBorrow} {k : Held → Row SourcePt}, Kept p → runBorrow? p = some r →
        (∀ h, Reads (k h)) → Reads (withRunOf prm src act scope fuel r k) := by
      intro p r k kept is hk
      obtain ⟨last, at_, ends, base, holder⟩ := MovedRows.run_shape is
      have under : Kept r.base := by
        rw [base]
        exact kept.shorter at_
      obtain ⟨lo, hi⟩ := (kept.last at_).ends ends
      refine runOf r k ?_ lo hi hk
      cases held : r.holder with
      | none => exact under
      | some x => exact under.holder (holder x held)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k read hk
      have kept := readAtom_kept read
      rw [withAtom]
      split
      · split <;> first | exact hk _ | exact .outside _
      · rename_i kids
        exact (readAtom_still read kids).elim
      · rename_i w p kids
        have inner : Kept p := by
          have borrow : Kept (.node "borrow_expr" [w, p]) := kept.kid (by rw [kids]; exact List.mem_cons_self)
          exact borrow.kid (List.mem_cons_of_mem _ List.mem_cons_self)
        cases run : runBorrow? p with
        | some r => exact runs inner run hk
        | none =>
          dsimp only
          cases chosen : entriesBorrow? (prm.key src) p with
          | some pair =>
            obtain ⟨m, set⟩ := pair
            obtain ⟨rfl, last, o, c, at_, lastKids⟩ := MovedRows.entries_shape chosen
            have atomKept := (inner.last at_).kid (k := .node "atom" [set]) (by
              rw [lastKids]
              exact List.mem_cons_of_mem _ List.mem_cons_self)
            exact place _ _ (inner.shorter at_) fun q =>
              place _ _ (atomKept.kid List.mem_cons_self) fun s => mapEntries hk q s
          | none =>
            dsimp only
            split
            · rename_i b measure
              obtain ⟨rfl, s, _, _, at_, _⟩ := MovedRows.measured_shape measure
              split
              · rename_i holder held
                exact place _ _ ((inner.shorter at_).holder held) fun q =>
                  step _ fun v => entriesLength (fun q ks => hk (.ref q ks)) v
              · exact .outside _
            · split
              · rename_i d found
                obtain ⟨s, at_, shape⟩ := descriptor_shape found
                have parts : Kept d.base ∧ ∀ a, d.index = some a → readAtom a = true := by
                  rcases shape with ⟨_, _, _, index, base⟩ | ⟨o, a, c, sKids, index, base⟩
                  · rw [base]
                    exact ⟨inner.shorter at_, fun a is => by rw [index] at is; cases is⟩
                  · refine ⟨?_, fun b is => ?_⟩
                    · rcases base with base | ⟨u, _, _, above, _, base⟩
                      · rw [base]
                        exact inner.shorter at_
                      · rw [base]
                        exact (inner.shorter at_).shorter above
                    · rw [index] at is
                      cases is
                      exact (inner.last at_).atom sKids (.inl rfl)
                refine place _ _ parts.1 fun q => ?_
                split
                · rename_i a index
                  exact atom _ _ (parts.2 a index) fun i => descriptor hk _ q i
                · exact descriptor hk _ q _
              · exact place _ _ inner fun q => hk q.borrowed
      · rename_i p _ _ kids
        have inner : Kept p := kept.kid (by rw [kids]; exact List.mem_cons_self)
        split
        · rename_i b path measure
          obtain ⟨rfl, _, _, _, at_, _⟩ := MovedRows.measured_shape measure
          exact place _ _ (inner.shorter at_) fun q => step _ hk
        · rename_i b measure
          obtain ⟨rfl, _, _, _, at_, _⟩ := MovedRows.measured_shape measure
          split
          · rename_i run is
            exact runs (inner.shorter at_) is (count hk)
          · split
            · rename_i holder held
              exact place _ _ ((inner.shorter at_).holder held) fun q => step _ (count hk)
            · exact .outside _
        · rename_i b measure
          obtain ⟨rfl, _, _, _, at_, _⟩ := MovedRows.measured_shape measure
          split
          · rename_i holder held
            exact place _ _ ((inner.shorter at_).holder held) fun q =>
              step _ fun v => entriesLength (fun _ _ => step _ hk) v
          · exact .outside _
        · exact place _ _ inner fun q => step _ hk
      · exact .outside _
    · intro n k kept hk
      rw [withPlace]
      split
      · rename_i x ss kids
        split
        · exact steps _ _ _ (fun s mem => kept.kid (by rw [kids]; exact List.mem_cons_of_mem _ mem)) hk
        · exact .outside _
      · exact .outside _
    · intro p ss k kept hk
      cases ss with
      | nil => exact hk p
      | cons s rest =>
        have here : Kept s := kept s List.mem_cons_self
        have later : ∀ s ∈ rest, Kept s := fun s mem => kept s (List.mem_cons_of_mem _ mem)
        rw [withSteps]
        split
        · split
          · exact steps _ _ _ later hk
          · exact .outside _
        · split
          · exact steps _ _ _ later hk
          · exact .outside _
        · refine step _ fun h => ?_
          split
          · split
            · exact steps _ _ _ later hk
            · exact .outside _
          · rename_i s' more
            have first : Kept s' := later s' List.mem_cons_self
            have tail : ∀ s ∈ more, Kept s := fun s mem => later s (List.mem_cons_of_mem _ mem)
            split
            · exact range _ _ _ _ first tail hk
            · exact element _ _ _ later hk
          · exact .outside _
          · exact .outside _
        · rename_i o a more _ _ kids
          have read : readAtom a = true := here.atom kids (.inl rfl)
          split
          · exact range _ _ _ _ here later hk
          · split
            · refine atom _ _ read fun h => ?_
              simp only [withSlot]
              repeat' first
                | exact .outside _
                | exact steps _ _ _ later hk
                | (apply step; intro)
                | split
            · refine atom _ _ read fun h => ?_
              split
              · exact keyBytes (fun key => steps _ _ _ later hk) _
              · exact .outside _
            · exact .outside _
        · exact .outside _
    · intro r k base lo hi hk
      rw [withRunOf]
      refine place _ _ base fun q => ?_
      have rest : ∀ base, Reads (withAtom prm src act scope fuel r.lo fun lo =>
          withAtom prm src act scope fuel r.hi fun hi => withRun (prm.subscript src r.step) base lo hi k) :=
        fun base => atom _ _ lo fun lo => atom _ _ hi fun hi => run hk _ _ _ _
      cases r.holder.isSome with
      | true => exact step _ rest
      | false => exact rest _
    · intro h s ss k here later hk
      rw [withRangeStep]
      split
      · rename_i a b ends
        obtain ⟨lo, hi⟩ := here.ends ends
        exact atom _ _ lo fun lo => atom _ _ hi fun hi => run (fun run => element _ _ _ later hk) _ _ _ _
      · exact .outside _
    · intro h ss k kept hk
      cases ss with
      | nil => rw [withElement]; exact .outside _
      | cons s rest =>
        have here : Kept s := kept s List.mem_cons_self
        have later : ∀ s ∈ rest, Kept s := fun s mem => kept s (List.mem_cons_of_mem _ mem)
        rw [withElement]
        split
        · rename_i o a tail kids
          have read : readAtom a = true := here.atom kids (.inl rfl)
          split
          · exact .outside _
          · split
            · exact .outside _
            · refine atom _ _ read fun i => ?_
              repeat' first
                | exact .outside _
                | exact steps _ _ _ later hk
                | split
        · exact .outside _

end Reads

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat} {a : Tree}
  {r : String}

theorem read_touches (h : readAtom a = true) :
    AtomTouches prm src act scope fuel (fun _ => True) (fun _ => False) a :=
  fun k hk => (Reads.operands prm src act scope fuel).1 a k h hk

/-! ## The rows of operands a binding chooses -/

/-- The places of one binding of the activation. -/
def OfBinding (act : ActId) (r : String) (p : Place) : Prop := p.root = .binding act r

private theorem fields_touch {R C : Place → Prop} {k : KeyedPlace → Row SourcePt} :
    ∀ (steps : List Tree) (fuel : Nat) (p : KeyedPlace), steps.all fieldStep = true →
      (∀ q : KeyedPlace, q.place.root = p.place.root → Touches R C (k q)) →
      Touches R C (withSteps prm src act scope fuel p steps k)
  | _, 0, _, _, _ => by rw [withSteps]; exact .outside _
  | [], _ + 1, p, _, hk => hk p rfl
  | s :: rest, fuel + 1, p, fields, hk => by
    rw [List.all_cons, Bool.and_eq_true_iff] at fields
    have next : ∀ i, Touches R C (withSteps prm src act scope fuel (p.below [i]) rest k) := fun i =>
      fields_touch rest fuel _ fields.2 fun q is => hk q is
    rw [withSteps]
    have field := fields.1
    unfold fieldStep at field
    split at field
    · rename_i kids
      simp only [kids]
      split
      · exact next _
      · exact .outside _
    · rename_i kids
      simp only [kids]
      split
      · exact next _
      · exact .outside _
    · cases field

private theorem start_touches {R C : Place → Prop} {p : Tree} {steps : List Tree} {k : KeyedPlace → Row SourcePt}
    (start : startOf? scope p = some (r, steps))
    (rest : ∀ fuel, Touches R C (withSteps prm src act scope fuel { place := Place.binding act r } steps k)) :
    Touches R C (withPlace prm src act scope fuel p k) := by
  cases fuel with
  | zero => rw [withPlace]; exact .outside _
  | succ fuel =>
    unfold startOf? at start
    split at start
    · rename_i x ss kids
      obtain ⟨b, found, eq⟩ := Option.map_eq_some_iff.mp start
      cases eq
      rw [withPlace, kids]
      simp only [found]
      exact rest fuel
    · cases start

/-- An operand that moves a binding or a field of it takes from it alone. -/
theorem taken_touches (h : takenFrom? scope a = some r) :
    AtomTouches prm src act scope fuel (fun _ => False) (OfBinding act r) a := by
  intro k hk
  cases fuel with
  | zero => rw [withAtom]; exact .outside _
  | succ fuel =>
    unfold takenFrom? at h
    split at h
    · rename_i t p kids
      split at h
      · rename_i b steps start
        split at h
        · rename_i fields
          cases h
          rw [withAtom]
          simp only [kids]
          exact start_touches start fun fuel => fields_touch steps fuel _ fields fun q is =>
            .consume _ _ _ is hk
        · cases h
      · cases h
    · cases h

/-- An operand a binding alone chooses reads nothing else. -/
theorem chosen_touches (h : chosenBy? prm src scope a = some r) :
    AtomTouches prm src act scope fuel (OfBinding act r) (fun _ => False) a := by
  intro k hk
  cases fuel with
  | zero => rw [withAtom]; exact .outside _
  | succ fuel =>
    unfold chosenBy? at h
    split at h
    · rename_i w p kids
      split at h
      · rename_i plain
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
        obtain ⟨⟨⟨run, entries⟩, measure⟩, descriptor⟩ := plain
        split at h
        · rename_i b steps start
          split at h
          · rename_i form
            cases h
            rw [withAtom]
            simp only [kids, run, entries, measure, descriptor]
            refine start_touches start fun fuel => ?_
            have whole : ∀ q : KeyedPlace, Touches (OfBinding act r) (fun _ => False) (k q.borrowed) := fun q => hk _
            cases steps with
            | nil =>
              cases fuel with
              | zero => rw [withSteps]; exact .outside _
              | succ fuel => rw [withSteps]; exact whole _
            | cons s more =>
              unfold chosenSteps at form
              rw [Bool.and_eq_true_iff, Bool.or_eq_true_iff] at form
              obtain ⟨first, fields⟩ := form
              rcases first with referent | field
              · cases fuel with
                | zero => rw [withSteps]; exact .outside _
                | succ fuel =>
                  unfold isReferentStep at referent
                  split at referent
                  · rename_i sKids
                    rw [withSteps]
                    simp only [sKids]
                    refine .read _ _ rfl fun v => ?_
                    split
                    · split
                      · exact fields_touch more fuel _ fields fun q _ => whole q
                      · exact .outside _
                    · rename_i s' rest
                      rw [List.all_cons, Bool.and_eq_true_iff] at fields
                      have field := fields.1
                      unfold fieldStep at field
                      have stops : hasNode s'.kids "range_tail" = false ∧
                          ∀ n v, Touches (OfBinding act r) (fun _ => False)
                            (withElement prm src act scope n v (s' :: rest) fun q => k q.borrowed) := by
                        split at field
                        · rename_i fKids
                          refine ⟨by rw [fKids]; rfl, fun n v => ?_⟩
                          cases n with
                          | zero => rw [withElement]; exact .outside _
                          | succ n =>
                            rw [withElement]
                            simp only [fKids]
                            exact .outside _
                        · rename_i fKids
                          refine ⟨by rw [fKids]; rfl, fun n v => ?_⟩
                          cases n with
                          | zero => rw [withElement]; exact .outside _
                          | succ n =>
                            rw [withElement]
                            simp only [fKids]
                            exact .outside _
                        · cases field
                      rw [stops.1]
                      exact stops.2 _ _
                    · exact .outside _
                    · exact .outside _
                  · cases referent
              · exact fields_touch (s :: more) fuel _ (by rw [List.all_cons, field, fields]; rfl) fun q _ => whole q
          · cases h
        · cases h
      · cases h
    · rename_i p other kids
      split at h
      · rename_i measure
        rw [Option.isNone_iff_eq_none] at measure
        split at h
        · rename_i b start
          cases h
          rw [withAtom]
          have leaf : ∀ t, p ≠ .leaf t := by
            rintro t rfl
            cases start
          have borrow : ∀ w q, p ≠ .node "borrow_expr" [w, q] := fun w q is => other w q is
          split
          · rename_i t eq
            rw [kids] at eq
            cases eq
            exact absurd rfl (leaf t)
          · rename_i eq
            rw [kids] at eq
            cases eq
          · rename_i w q eq
            rw [kids] at eq
            cases eq
            exact absurd rfl (borrow w q)
          · rename_i p' _ _ eq
            rw [kids] at eq
            cases eq
            simp only [measure]
            refine start_touches start fun fuel => ?_
            cases fuel with
            | zero => rw [withSteps]; exact .outside _
            | succ fuel => rw [withSteps]; exact .read _ _ rfl hk
          · exact .outside _
        · cases h
      · cases h
    · cases h

/-- Two bindings of one activation stay apart as the strand names them. -/
theorem bindings_apart {pt : SourcePt} {r' : String} (ne : r' ≠ r) {p q : Place} (left : OfBinding act r p)
    (right : OfBinding act r' q) : (placeAs pt act q).overlaps (placeAs pt act p) = false := by
  have names : ∀ (x : String) (z : Place), OfBinding act x z → ∃ b, (placeAs pt act z).root = .binding b x := by
    intro x z is
    unfold OfBinding at is
    rcases as_cases pt act with ⟨_, place, _⟩ | ⟨w, _, place, _⟩ <;> rw [place]
    · exact ⟨act, is⟩
    · refine ⟨w.home act x, ?_⟩
      unfold MemberAt.place
      rw [is]
      simp
  obtain ⟨b, root⟩ := names r p left
  obtain ⟨b', root'⟩ := names r' q right
  have apart : (placeAs pt act q).root ≠ (placeAs pt act p).root := by
    rw [root, root']
    intro same
    cases same
    exact ne rfl
  have no : ∀ {x y : Place}, x.root ≠ y.root → x.covers y = false := by
    intro x y ne
    unfold Place.covers
    rw [beq_eq_false_iff_ne.mpr (Ne.symm ne)]
    rfl
  unfold Place.overlaps
  rw [no apart, no fun h => apart h.symm]
  rfl

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.read_touches
#print axioms Kernel.MemberEntry.chosen_touches
#print axioms Kernel.MemberEntry.taken_touches
