module

public import Whitefoot.PlaceWalk
public import Whitefoot.CallProof.WriteCalls
public import Whitefoot.DescribeProof.Expressions.Listed

/-!
# The reads of an operand and the accesses told of it (GRAM-13, PAR-1)

`place_walk` says which places the row of an atom reads. `MemberCtx.treeAccesses`
lists the accesses of the same atom. `operand_told` relates the two for an atom
that reads a place: each read is of the variable the place goes through, of a
binding an offset names, or of the place a listed access selects, unless the
reading does not resolve the place.
-/

@[expose] public section


namespace Kernel.PlaceWalk

open ReferenceSelection CallProof

/-! ## The atoms of the offsets -/

/-- An atom that a step evaluates for an offset. -/
inductive Offset (s : Tree) : Tree → Prop
  | index {o o' : Tok} {a : Tree} (kids : s.kids = [.leaf o, a, .leaf o']) : Offset s a
  | low {lo hi : Tree} (ends : rangeEnds? s = some (lo, hi)) : Offset s lo
  | high {lo hi : Tree} (ends : rangeEnds? s = some (lo, hi)) : Offset s hi

/-- What the grammar gives a place: its steps are suffixes, and what they
evaluate are atoms. -/
def Written (t : Tree) : Prop := ∀ s ∈ t.kids.drop 1, s.prod = "psuffix" ∧ ∀ a, Offset s a → a.prod = "atom"

variable {c : FnReads} {p : SPos} {entry : Bool}

/-- The offsets the steps add are each of an atom they evaluate. -/
theorem select_offsets : ∀ (steps : List Tree) (q r : ResolvedPlace), c.selectSteps p entry q steps = some r →
    ∃ os, r.offsets = q.offsets ++ os ∧ ∀ o ∈ os, ∃ s ∈ steps, ∃ a, Offset s a ∧ c.offsetOf p entry a = some o := by
  intro steps
  induction steps with
  | nil =>
    intro q r read
    rw [FnReads.selectSteps] at read
    cases read
    exact ⟨[], (List.append_nil _).symm, fun _ h => by cases h⟩
  | cons s rest ih =>
    intro q r read
    rw [FnReads.selectSteps] at read
    split at read
    · obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨os, eq, each⟩ := ih _ _ more
      refine ⟨os, by simpa [ResolvedPlace.step] using eq, fun o mem => ?_⟩
      obtain ⟨s', at_, rest⟩ := each o mem
      exact ⟨s', List.mem_cons_of_mem _ at_, rest⟩
    · rename_i kids
      split at read
      · rename_i offset
        obtain ⟨os, eq, each⟩ := ih _ _ read
        refine ⟨_ :: os, by simpa [ResolvedPlace.step] using eq, fun o mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨s, List.mem_cons_self, _, .index kids, offset⟩
        · obtain ⟨s', at_, rest⟩ := each o mem
          exact ⟨s', List.mem_cons_of_mem _ at_, rest⟩
      · cases read
    · split at read
      · rename_i ends
        split at read
        · rename_i low high
          obtain ⟨os, eq, each⟩ := ih _ _ read
          refine ⟨_ :: _ :: os, by simpa [ResolvedPlace.step] using eq, fun o mem => ?_⟩
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨s, List.mem_cons_self, _, .low ends, low⟩
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨s, List.mem_cons_self, _, .high ends, high⟩
          · obtain ⟨s', at_, rest⟩ := each o mem
            exact ⟨s', List.mem_cons_of_mem _ at_, rest⟩
        · cases read
      · cases read

variable {get : Place → Option Held} {act : ActId}

/-- The same of a whole place, from where its walk begins. -/
theorem read_offsets {t : Tree} {target : Option TargetPlace} {start r : ResolvedPlace} {x : Sel} {first : List Place}
    (begins : Begins get c p act t target start x first) (read : c.readFrom p t target entry = some r) :
    ∃ os, r.offsets = start.offsets ++ os ∧
      ∀ o ∈ os, ∃ s ∈ t.kids.drop 1, ∃ a, Offset s a ∧ c.offsetOf p entry a = some o := by
  unfold FnReads.readFrom at read
  split at read
  · rename_i y steps kids
    obtain ⟨b, found, read⟩ := Option.bind_eq_some_iff.mp read
    rw [kids]
    split at read
    · cases read
      cases begins with
      | direct => exact ⟨[], rfl, fun _ h => by cases h⟩
      | referent r q ty h x by_ => simp [through?, kids] at by_
    · rename_i s rest _
      split at read
      · rename_i step
        obtain ⟨q, is, read⟩ := Option.bind_eq_some_iff.mp read
        cases begins with
        | direct r ty no _ => simp [through?, kids, step, found] at no
        | referent r q' ty h x by_ is' =>
          cases is.symm.trans is'
          obtain ⟨os, eq, each⟩ := select_offsets rest _ _ read
          refine ⟨os, eq, fun o mem => ?_⟩
          obtain ⟨s', at_, rest⟩ := each o mem
          exact ⟨s', List.mem_cons_of_mem _ at_, rest⟩
      · rename_i step
        have direct : start.offsets = [] := by
          cases begins with
          | direct => rfl
          | referent r q' ty h x by_ => simp [through?, kids, step] at by_
        split at read
        · cases read
        · cases read
        · obtain ⟨os, eq, each⟩ := select_offsets _ _ _ read
          refine ⟨os, by rw [direct]; exact eq, fun o mem => ?_⟩
          obtain ⟨s', at_, rest⟩ := each o mem
          exact ⟨s', at_, rest⟩
  · cases read

/-! ## The accesses of an atom that reads a place -/

variable {x : MemberCtx}

theorem place_kind (ks : List Tree) : ownKinds .function (.node "place" ks) = some [.read] := by
  have form : formOf (.node "place" ks) = some ("place", "") := by
    have listed : constructTable.any (·.form == "place") = true := by decide +kernel
    simp [formOf, listed]
  have rows : (constructTable.filter fun r => r.form == "place" && r.alt == "").map
      (fun r => (r.selects, r.footprint, r.own.filterMap TableAccess.footprint)) = [(.always, .fromAccesses, [.read])] := by
    decide +kernel
  have all : rowsOf .function (.node "place" ks) =
      constructTable.filter fun r => r.form == "place" && r.alt == "" := by
    unfold rowsOf
    rw [form]
    refine List.filter_congr fun r mem => ?_
    by_cases is : (r.form == "place" && r.alt == "") = true
    · have : (r.selects, r.footprint, r.own.filterMap TableAccess.footprint) ∈
          [(Selects.always, Contribution.fromAccesses, [AccessKind.read])] := by
        rw [← rows]
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, is⟩)
      have always : r.selects = .always := congrArg Prod.fst (List.mem_singleton.mp this)
      rw [always]
      simp [Selects.holds]
    · simp [Bool.eq_false_iff.mpr is]
  unfold ownKinds
  rw [all]
  generalize (constructTable.filter fun r => r.form == "place" && r.alt == "") = found at rows
  cases found with
  | nil => cases rows
  | cons r rest =>
    cases rest with
    | cons => simp at rows
    | nil =>
      have one := (List.cons.inj rows).1
      have foot : r.footprint = .fromAccesses := congrArg (·.2.1) one
      have own : r.own.filterMap TableAccess.footprint = [.read] := congrArg (·.2.2) one
      simp only [foot, own]

theorem atom_place (ks : List Tree) (n : Nat) :
    x.treeAccesses p (n + 1) entry (.node "atom" [.node "place" ks]) =
      x.placeAccess p entry .read (.node "place" ks) ++ (x.throughRead p (.node "place" ks) ++
        ks.flatMap fun k => if isNested "atom" k then [] else x.treeAccesses p n entry k) := by
  rw [MemberCtx.treeAccesses]
  · simp only [show isProofNode "atom" = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      Tree.prod, place_kind, kindsAt, List.flatMap_cons, List.flatMap_nil, List.append_nil, footUse, Tree.kids]
  · intro _ no
    cases no
  · intro _ _ no
    exact absurd (Tree.node.inj no).1 (by decide)

/-- A binding as a resolved place. -/
def whole (c : FnReads) (r : String) : ResolvedPlace := { place := ⟨.binding r, []⟩, ty := c.tys.lookup r }

theorem offset_listed {a : Tree} {r : String} {here : SPos} (is : x.offsetOf p entry a = some (.value r here))
    (atom : a.prod = "atom") (n : Nat) :
    x.access p .read (whole x.toFnReads r) ∈ x.treeAccesses p (n + 1) entry a := by
  unfold FnReads.offsetOf at is
  split at is
  · split at is <;> cases is
  · rename_i y kids
    obtain ⟨b, found, is⟩ := Option.bind_eq_some_iff.mp is
    split at is
    · cases is
      cases a with
      | leaf => cases kids
      | node prod ks =>
        cases (atom : prod = "atom")
        cases (kids : ks = _)
        rw [atom_place]
        refine List.mem_append_left _ ?_
        have one : x.placesAt p (.node "place" [.node "pbase" [.leaf y]]) entry = [some (whole x.toFnReads r)] := by
          simp [MemberCtx.placesAt, through?, FnReads.readFrom, Tree.kids, found, whole]
        have open_ : x.capturedLength p (.node "place" [.node "pbase" [.leaf y]]) = false := by
          simp [MemberCtx.capturedLength, measured?, namedLast?, Tree.kids]
        unfold MemberCtx.placeAccess
        rw [one, open_]
        simp
    · cases is
  · cases is

theorem kid_listed {s a : Tree} {u : FootAccess SitePlace} (suffix : s.prod = "psuffix") (offset : Offset s a)
    (atom : a.prod = "atom") {n : Nat} (inner : ∀ m, u ∈ x.treeAccesses p (m + 1) entry a) :
    u ∈ x.treeAccesses p (n + 3) entry s := by
  have same : ∀ prod, isNested prod a = false := by
    intro prod
    unfold isNested
    rw [atom]
    simp
  have direct : a ∈ s.kids → u ∈ x.treeAccesses p (n + 3) entry s := by
    intro mem
    cases s with
    | leaf => cases mem
    | node prod ks =>
      cases (suffix : prod = "psuffix")
      exact Evaluated.mem (n := n + 2) (.child mem (same _) .here) (inner (n + 1))
  cases offset with
  | index kids => exact direct (by rw [kids]; simp)
  | low ends =>
    obtain ⟨_, _, kids, _⟩ := range_kids ends
    exact direct (by rw [kids]; simp)
  | @high lo _ ends =>
    obtain ⟨o, more, kids, _⟩ := range_kids ends
    unfold rangeEnds? at ends
    rw [kids] at ends
    dsimp only at ends
    split at ends
    · rename_i pr b top found
      have eq : top = a := congrArg Prod.snd (Option.some.inj ends)
      rw [eq] at found
      have named : pr = "range_tail" := eq_of_beq (by have is := List.find?_some found; exact is)
      subst named
      have mem := List.mem_of_find?_eq_some found
      cases s with
      | leaf => cases kids
      | node prod ks =>
        cases (suffix : prod = "psuffix")
        cases (kids : ks = _)
        have step : Evaluated x p a 1 (.node "range_tail" [b, a]) :=
          .child (show a ∈ [b, a] by simp) (same _) .here
        exact Evaluated.mem (n := n + 1)
          (.child (show _ ∈ Tree.leaf o :: lo :: more from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)) rfl step)
          (inner n)
    · cases ends

/-! ## The names of an atom -/

/-- The tree names `y` at a base within `n` levels, among the nodes that run. -/
def Based (n : Nat) (root : Tree) (y : Tok) : Prop := Tree.node "pbase" [.leaf y] ∈ ownNodes true n root

theorem Based.up {n : Nat} {root k : Tree} {y : Tok} (inner : Based n k y) (mem : k ∈ root.kids)
    (live : DescribeProof.Listed.erased true root.prod = false)
    (same : DescribeProof.Listed.nestedIn root.prod k = false) : Based (n + 1) root y :=
  DescribeProof.Listed.own_kid mem live same inner

theorem Based.more {n m : Nat} {root : Tree} {y : Tok} (h : Based n root y) (le : n ≤ m) : Based m root y :=
  DescribeProof.Listed.own_le h le

/-- A place names the variable it begins at. -/
theorem place_based {ks : List Tree} {y : Tok} {rest : List Tree} (kids : ks = .node "pbase" [.leaf y] :: rest) :
    Based 3 (.node "atom" [.node "place" ks]) y := by
  have base : Based 1 (.node "pbase" [.leaf y]) y := DescribeProof.Listed.own_self rfl
  have place : Based 2 (.node "place" ks) y :=
    base.up (by rw [kids]; exact List.mem_cons_self) rfl rfl
  exact place.up List.mem_cons_self rfl rfl

theorem offset_based {a : Tree} {r : String} {here : SPos} (is : c.offsetOf p entry a = some (.value r here))
    (atom : a.prod = "atom") : ∃ y : Tok, List.lookup y.text (scopeAt c.f p) = some r ∧ Based 3 a y := by
  unfold FnReads.offsetOf at is
  split at is
  · split at is <;> cases is
  · rename_i y kids
    obtain ⟨b, found, is⟩ := Option.bind_eq_some_iff.mp is
    split at is
    · cases is
      cases a with
      | leaf => cases kids
      | node prod ks =>
        cases (atom : prod = "atom")
        cases (kids : ks = _)
        exact ⟨y, found, place_based rfl⟩
    · cases is
  · cases is

theorem kid_based {s a : Tree} {y : Tok} (suffix : s.prod = "psuffix") (offset : Offset s a)
    (atom : a.prod = "atom") (inner : Based 3 a y) : Based 5 s y := by
  have same : ∀ prod, DescribeProof.Listed.nestedIn prod a = false := by
    intro prod
    unfold DescribeProof.Listed.nestedIn
    rw [atom]
    simp
  have live : DescribeProof.Listed.erased true s.prod = false := by rw [suffix]; rfl
  have direct : a ∈ s.kids → Based 5 s y := fun mem => (inner.up mem live (same _)).more (by omega)
  cases offset with
  | index kids => exact direct (by rw [kids]; simp)
  | low ends =>
    obtain ⟨_, _, kids, _⟩ := range_kids ends
    exact direct (by rw [kids]; simp)
  | @high lo _ ends =>
    obtain ⟨o, more, kids, _⟩ := range_kids ends
    unfold rangeEnds? at ends
    rw [kids] at ends
    dsimp only at ends
    split at ends
    · rename_i pr b top found
      have eq : top = a := congrArg Prod.snd (Option.some.inj ends)
      rw [eq] at found
      have named : pr = "range_tail" := eq_of_beq (by have is := List.find?_some found; exact is)
      subst named
      have mem := List.mem_of_find?_eq_some found
      have tail : Based 4 (.node "range_tail" [b, a]) y :=
        inner.up (show a ∈ [b, a] by simp) rfl (same _)
      exact tail.up (by rw [kids]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)) live
        (by rw [suffix]; rfl)
    · cases ends

/-! ## Each read is told -/

/-- The place `d` is the one that the resolved place `r` selects, with the
numbers its offsets had when they were read. -/
structure Selected (get : Place → Option Held) (c : FnReads) (p : SPos) (act : ActId) (t : Tree)
    (target : Option TargetPlace) (r : ResolvedPlace) (d : Place) where
  start : ResolvedPlace
  from_ : Sel
  first : List Place
  added : List (StepR String)
  os : List SiteOffset
  ks : List Nat
  ds : List Place
  begins : Begins get c p act t target start from_ first
  adds : Adds start r added os
  count : ks.length = os.length
  values : ∀ (i : Nat) (o : SiteOffset) (n : Nat), os[i]? = some o → ks[i]? = some n → Valued get act o n
  walk : ∀ v, Numbers v start.offsets.length ks → ReferenceSelection.Walk v from_ added (.one d) ds

/-- How a list of accesses tells a place that the row of atom `root`, which
reads the place `t`, reads. -/
inductive Told (get : Place → Option Held) (x : MemberCtx) (p : SPos) (act : ActId) (entry : Bool)
    (now : String → Option TargetPlace) (t root : Tree) (l : List (FootAccess SitePlace)) (d : Place) : Prop
  | binding (r : String) (y : Tok) (found : List.lookup y.text (scopeAt x.f p) = some r) (named : Based 7 root y)
      (listed : x.access p .read (whole x.toFnReads r) ∈ l) (is : d = Place.binding act r)
  | selected (target : Option TargetPlace) (r : ResolvedPlace) (candidate : some r ∈ x.placesAt p t entry)
      (at_ : ∀ b, through? x.f p t = some b → target = now b) (read : x.readFrom p t target entry = some r)
      (selected : Nonempty (Selected get x.toFnReads p act t target r d)) (listed : x.access p .read r ∈ l)

section Atom

variable {Q : Type} {now : String → Option TargetPlace}

/-- **The reads of a place operand are told.** `now` is what each reference
variable refers to, among what the reading gives it at the statement. -/
theorem operand_told {ks : List Tree} (plain : measured? x.prm x.src (.node "place" ks) = none)
    (written : Written (.node "place" ks)) (agree : PlaceAgrees x.toFnReads p (.node "place" ks))
    (among : ∀ b, through? x.f p (.node "place" ks) = some b → now b ∈ x.targetsAt (p, 0) b)
    (unkeyed : ∀ y b es keys, through? x.f p (.node "place" ks) = some y →
      get (Place.binding act y) = some (.range b es keys) → b.keyed = false)
    {fuel n : Nat} {k : Held → Row Q}
    (go : Goes get (withAtom x.prm x.src act (scopeAt x.f p) fuel (.node "atom" [.node "place" ks]) k)) :
    none ∈ x.placesAt p (.node "place" ks) entry ∨
    ∃ h ps, Seen get (withAtom x.prm x.src act (scopeAt x.f p) fuel (.node "atom" [.node "place" ks]) k) ps (k h) ∧
      Goes get (k h) ∧
      ∀ d ∈ ps, Told get x p act entry now (.node "place" ks) (.node "atom" [.node "place" ks])
        (x.treeAccesses p (n + 4) entry (.node "atom" [.node "place" ks])) d := by
  rw [atom_place]
  have open_ : x.capturedLength p (.node "place" ks) = false := by
    unfold MemberCtx.capturedLength
    rw [plain]
  have list : x.placeAccess p entry .read (.node "place" ks) = (x.placesAt p (.node "place" ks) entry).flatMap fun
      | some q => [x.access p .read q]
      | none => [{ use := .read, place := none }, { use := .read, place := none }] := by
    unfold MemberCtx.placeAccess
    rw [open_]
    rfl
  obtain ⟨target, at_, candidate⟩ : ∃ target, (∀ b, through? x.f p (.node "place" ks) = some b → target = now b) ∧
      x.readFrom p (.node "place" ks) target entry ∈ x.placesAt p (.node "place" ks) entry := by
    unfold MemberCtx.placesAt
    cases thr : through? x.f p (.node "place" ks) with
    | none => exact ⟨none, (fun _ no => nomatch no), List.mem_singleton_self _⟩
    | some b =>
      exact ⟨now b, (fun _ is => congrArg now (Option.some.inj is)), List.mem_map.mpr ⟨_, among b thr, rfl⟩⟩
  cases read : x.readFrom p (.node "place" ks) target entry with
  | none =>
    rw [read] at candidate
    exact .inl candidate
  | some r =>
    right
    rw [read] at candidate
    have here : x.access p .read r ∈ x.placeAccess p entry .read (.node "place" ks) := by
      rw [list]
      exact List.mem_flatMap.mpr ⟨some r, candidate, List.mem_singleton_self _⟩
    cases fuel with
    | zero =>
      rw [withAtom] at go
      exact go.stop
    | succ m =>
      have row : withAtom x.prm x.src act (scopeAt x.f p) (m + 1) (.node "atom" [.node "place" ks]) k =
          withPlace x.prm x.src act (scopeAt x.f p) m (.node "place" ks) fun q => .read q.place k := by
        simp [withAtom, Tree.kids, plain]
      rw [row] at go ⊢
      obtain ⟨start, from_, first, next, begins, before, kp, ps, added, os, nums, ds, F⟩ :=
        place_walk read agree unkeyed go
      obtain ⟨h, got, rest⟩ := F.goes
      refine ⟨h, first ++ (ps ++ [kp.place]), before.trans (F.seen.trans (.read got (.refl _))), rest, ?_⟩
      intro d mem
      rcases List.mem_append.mp mem with holder | mem
      · cases begins with
        | direct => cases holder
        | referent b q ty h' x' by_ is got' held =>
          obtain ⟨y, s, more, shape, found⟩ : ∃ (y : Tok) (s : Tree) (more : List Tree),
              ks = .node "pbase" [.leaf y] :: s :: more ∧ List.lookup y.text (scopeAt x.f p) = some b := by
            unfold through? at by_
            split at by_
            · rename_i y s more kids
              split at by_
              · exact ⟨y, s, more, kids, by_⟩
              · cases by_
            · cases by_
          refine .binding b y found ((place_based shape).more (by omega))
            (List.mem_append_right _ (List.mem_append_left _ ?_)) (List.mem_singleton.mp holder)
          unfold through? at by_
          unfold MemberCtx.throughRead
          split at by_
          · rename_i y s rest kids
            split at by_
            · rename_i step
              rw [kids]
              simp only [step, ite_true, by_]
              exact List.mem_singleton_self _
            · cases by_
          · cases by_
      rcases List.mem_append.mp mem with offset | last
      · obtain ⟨b, _, value, is⟩ := F.reads d offset
        obtain ⟨os', eq, each⟩ := read_offsets begins read
        have same : os = os' := List.append_cancel_left (F.adds.offsets.symm.trans eq)
        subst same
        obtain ⟨s, step, a, offset, of⟩ := each _ value
        obtain ⟨suffix, atoms⟩ := written s step
        have kid : s ∈ ks := List.mem_of_mem_drop step
        obtain ⟨y, found, near⟩ := offset_based of (atoms a offset)
        have place : Based 6 (.node "place" ks) y :=
          (kid_based suffix offset (atoms a offset) near).up kid rfl (by
            unfold DescribeProof.Listed.nestedIn
            rw [suffix]
            rfl)
        refine .binding b y found (place.up List.mem_cons_self rfl rfl)
          (List.mem_append_right _ (List.mem_append_right _ ?_)) is
        refine List.mem_flatMap.mpr ⟨s, kid, ?_⟩
        have same : isNested "atom" s = false := by
          unfold isNested
          rw [suffix]
          rfl
        rw [same]
        exact kid_listed suffix offset (atoms a offset) fun m => offset_listed of (atoms a offset) m
      · rw [List.mem_singleton.mp last]
        exact .selected target r candidate at_ read
          ⟨{ start, from_, first, added, os, ks := nums, ds, begins, adds := F.adds, count := F.count,
             values := F.values, walk := F.walk }⟩ (List.mem_append_left _ here)

end Atom

#print axioms operand_told

end Kernel.PlaceWalk
