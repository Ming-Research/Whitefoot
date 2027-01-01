module

public import Whitefoot.RowFollows
public import Whitefoot.FormedRows.Operands

/-!
# The accesses of an atom and the accesses told of it (GRAM-13, PAR-1)

`MemberCtx.treeAccesses` lists what an atom of a statement may access.
`atom_told` shows that the row of the atom makes no access but those, whatever
form the atom has: each is at the binding or the place that a listed access
names, or the list has an access with no place, which stands for any
(`ToldBy`). `Plain` is what the reading of types owes of a place that the list
names.
-/

@[expose] public section


namespace Kernel.RowRuns

open PlaceWalk CallProof
open FormedRows (AtomShape PlaceShape StepShape)

/-! ## What a list of accesses tells -/

/-- An access of a row that the list `L` tells, or one of a place that `O` holds
of, which needs no entry. `now` is what each reference variable refers to. A
place is selected from the store of the access, or from one where `W` holds: an
assignment writes its place after the value it displaces is put aside. -/
inductive ToldBy (W : Store → Prop) (N : Place → Place) (O : Place → Prop) (x : MemberCtx) (p : SPos) (act : ActId)
    (now : String → Option TargetPlace) (L : List (FootAccess SitePlace)) (a : Act) : Prop
  | own (is : O a.place)
  | any (u : FootAccess SitePlace) (mem : u ∈ L) (no : u.place = none) (out : u.own = false)
      (kind : a.writes = true → u.use.writes = true)
  | binding (r : String) (y : Tok) (found : List.lookup y.text (scopeAt x.f p) = some r) (use : Use)
      (kind : a.writes = true → use.writes = true) (listed : x.access p use (whole x.toFnReads r) ∈ L)
      (is : a.place = Place.binding act r)
  | declared (r : String) (q : SPos)
      (listed : { x.access q .write (whole x.toFnReads r) with defines := true } ∈ L) (is : a.place = Place.binding act r)
  | selected (t : Tree) (target : Option TargetPlace) (r : ResolvedPlace) (entry : Bool) (use : Use)
      (kind : a.writes = true → use.writes = true) (at_ : ∀ b, through? x.f p t = some b → target = now b)
      (read : x.readFrom p t target entry = some r) (from_ : Store) (when_ : from_ = a.store ∨ W from_)
      (selected : Nonempty (Selected (fun d => from_.get? (N d)) x.toFnReads p act t target r a.place))
      (listed : x.access p use r ∈ L)

/-- The list has a write with no place, which tells any access. -/
def AnyWrite (L : List (FootAccess SitePlace)) : Prop :=
  ∃ u ∈ L, u.place = none ∧ u.own = false ∧ u.use.writes = true

/-- It has an access with no place, which tells any read. -/
def AnyRead (L : List (FootAccess SitePlace)) : Prop := ∃ u ∈ L, u.place = none ∧ u.own = false

section Told

variable {N : Place → Place} {O : Place → Prop} {W : Store → Prop} {x : MemberCtx} {p : SPos} {act : ActId}
  {now : String → Option TargetPlace}
  {L : List (FootAccess SitePlace)} {entry : Bool}

theorem AnyWrite.told (h : AnyWrite L) (a : Act) : ToldBy W N O x p act now L a :=
  have ⟨u, mem, no, out, kind⟩ := h
  .any u mem no out fun _ => kind

theorem AnyRead.told (h : AnyRead L) (d : Place) (s : Store) : ToldBy W N O x p act now L ⟨false, d, s⟩ :=
  have ⟨u, mem, no, out⟩ := h
  .any u mem no out fun is => by cases is

theorem AnyWrite.of_zero {t : Tree} (sub : ∀ u ∈ x.treeAccesses p 0 entry t, u ∈ L) : AnyWrite L :=
  ⟨unresolvedWrite, sub _ (by rw [MemberCtx.treeAccesses]; exact List.mem_cons_self), rfl, rfl, rfl⟩

/-- What is listed of a tree is listed of each part it evaluates, or the list
has a write with no place. -/
theorem below_listed {leaf root : Tree} {depth n : Nat} (path : Evaluated x p leaf depth root)
    (sub : ∀ u ∈ x.treeAccesses p n entry root, u ∈ L) :
    AnyWrite L ∨ ∀ u ∈ x.treeAccesses p (n - depth) entry leaf, u ∈ L := by
  by_cases deep : depth ≤ n
  · refine .inr fun u mem => sub u ?_
    have := path.mem mem
    rwa [Nat.sub_add_cancel deep] at this
  · left
    have short : n < depth := by omega
    clear deep
    induction path generalizing n with
    | here => omega
    | child listed same below ih =>
      cases n with
      | zero => exact .of_zero sub
      | succ n => exact ih (fun u mem => sub u ((Evaluated.child listed same .here).mem (n := n) mem)) (by omega)

end Told

/-! ## The entries of an atom -/

theorem kind_row {cls : CalleeClass} {n : Tree} {form alt : String} {ks : List AccessKind}
    (is : formOf n = some (form, alt))
    (rows : (constructTable.filter fun r => r.form == form && r.alt == alt).map
      (fun r => (r.selects, r.footprint, r.own.filterMap TableAccess.footprint)) = [(.always, .fromAccesses, ks)]) :
    ownKinds cls n = some ks := by
  have all : rowsOf cls n = constructTable.filter fun r => r.form == form && r.alt == alt := by
    unfold rowsOf
    rw [is]
    refine List.filter_congr fun r mem => ?_
    by_cases is : (r.form == form && r.alt == alt) = true
    · have : (r.selects, r.footprint, r.own.filterMap TableAccess.footprint) ∈
          [(Selects.always, Contribution.fromAccesses, ks)] := by
        rw [← rows]
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, is⟩)
      have always : r.selects = .always := congrArg Prod.fst (List.mem_singleton.mp this)
      rw [always]
      simp [Selects.holds]
    · simp [Bool.eq_false_iff.mpr is]
  unfold ownKinds
  rw [all]
  generalize (constructTable.filter fun r => r.form == form && r.alt == alt) = found at rows
  cases found with
  | nil => cases rows
  | cons r rest =>
    cases rest with
    | cons => simp at rows
    | nil =>
      have one := (List.cons.inj rows).1
      have foot : r.footprint = .fromAccesses := congrArg (·.2.1) one
      have own : r.own.filterMap TableAccess.footprint = ks := congrArg (·.2.2) one
      simp only [foot, own]

theorem move_kind (m : Tok) (t : Tree) : ownKinds .function (.node "atom" [.leaf m, t]) = some [.write] :=
  kind_row (form := "atom") (alt := "move") rfl (by decide +kernel)

theorem borrow_kind (ks : List Tree) : ownKinds .function (.node "borrow_expr" ks) = some [] := by
  refine kind_row (form := "borrow_expr") (alt := "") ?_ (by decide +kernel)
  have listed : constructTable.any (·.form == "borrow_expr") = true := by decide +kernel
  simp [formOf, listed]

section Entries

variable {x : MemberCtx} {p : SPos} {entry : Bool} {n : Nat}

/-- What is listed of the trees `ks` of a place. -/
def visits (x : MemberCtx) (p : SPos) (n : Nat) (entry : Bool) (ks : List Tree) : List (FootAccess SitePlace) :=
  ks.flatMap fun k => if isNested "atom" k then [] else x.treeAccesses p n entry k

theorem atom_move (m : Tok) (t : Tree) : x.treeAccesses p (n + 1) entry (.node "atom" [.leaf m, t]) =
    (if t.kids.length == 1 then x.placeAccess p entry .write t else [{ use := .write, place := none }]) ++
      (x.throughRead p t ++ visits x p n entry t.kids) := by
  rw [MemberCtx.treeAccesses]
  simp only [show isProofNode "atom" = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, move_kind,
    kindsAt, List.flatMap_cons, List.flatMap_nil, List.append_nil, footUse, unplaced, visits]

theorem atom_borrow (b t : Tree) :
    x.treeAccesses p (n + 1) entry (.node "atom" [.node "borrow_expr" [b, t]]) =
      x.borrowAccess p entry t ++ (x.throughRead p t ++ visits x p n entry t.kids) := by
  rw [MemberCtx.treeAccesses]
  simp only [show isProofNode "atom" = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, borrow_kind,
    kindsAt, List.flatMap_nil, List.nil_append, visits]

theorem visits_sub {ks js : List Tree} {L : List (FootAccess SitePlace)} (sub : ∀ k ∈ js, k ∈ ks)
    (h : ∀ u ∈ visits x p n entry ks, u ∈ L) : ∀ u ∈ visits x p n entry js, u ∈ L := by
  intro u mem
  obtain ⟨k, at_, mem⟩ := List.mem_flatMap.mp mem
  exact h u (List.mem_flatMap.mpr ⟨k, sub k at_, mem⟩)

end Entries

/-! ## The atoms among the offsets -/

section Offsets

variable {N : Place → Place} {O : Place → Prop} {W : Store → Prop} {x : MemberCtx} {p : SPos} {act : ActId}
  {now : String → Option TargetPlace}
  {L : List (FootAccess SitePlace)} {entry : Bool} {n : Nat}

theorem atom_node {a : Tree} (h : AtomShape a) : a.prod = "atom" := by
  obtain ⟨ks, rfl⟩ := h.node
  rfl

theorem not_nested {a : Tree} (h : AtomShape a) (prod : String) : isNested prod a = false := by
  unfold isNested
  rw [atom_node h]
  simp

/-- An atom that a step evaluates. -/
inductive StepAtom (x : MemberCtx) (p : SPos) (s a : Tree) : Prop
  | word (none_ : a.kids = [])
  | atom (shape : AtomShape a) {depth : Nat} (path : Evaluated x p a depth s)

theorem step_atom {s a : Tree} (shape : StepShape s) (by_ : Evaluates s a) : StepAtom x p s a := by
  cases shape with
  | field o b =>
    cases by_ with
    | index kids =>
      cases kids
      exact .word rfl
    | low ends | high ends => cases ends
  | payload o b c d =>
    cases by_ with
    | index kids =>
      cases kids
      exact .word rfl
    | low ends | high ends => simp [rangeEnds?, Tree.kids, Tree.prod] at ends
  | deref o =>
    cases by_ with
    | index kids => cases kids
    | low ends | high ends => cases ends
  | index l r atom =>
    have path : Evaluated x p _ 1 (.node "psuffix" [.leaf l, _, .leaf r]) :=
      .child (show _ ∈ evaluatedChildren x p "psuffix" _ from List.mem_cons_of_mem _ List.mem_cons_self)
        (not_nested atom _) .here
    cases by_ with
    | index kids =>
      cases kids
      exact .atom atom path
    | low ends | high ends => simp [rangeEnds?, Tree.kids, Tree.prod] at ends
  | @range l dots r lo hi low high =>
    have tail : Evaluated x p hi 1 (.node "range_tail" [.leaf dots, hi]) :=
      .child (show _ ∈ evaluatedChildren x p "range_tail" _ from List.mem_cons_of_mem _ List.mem_cons_self)
        (not_nested high _) .here
    have first : Evaluated x p lo 1 (.node "psuffix" [.leaf l, lo, .node "range_tail" [.leaf dots, hi], .leaf r]) :=
      .child (show _ ∈ evaluatedChildren x p "psuffix" _ from List.mem_cons_of_mem _ List.mem_cons_self)
        (not_nested low _) .here
    have second : Evaluated x p hi 2 (.node "psuffix" [.leaf l, lo, .node "range_tail" [.leaf dots, hi], .leaf r]) :=
      .child (show _ ∈ evaluatedChildren x p "psuffix" _ from
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl tail
    have is : rangeEnds? (.node "psuffix" [.leaf l, lo, .node "range_tail" [.leaf dots, hi], .leaf r]) =
        some (lo, hi) := rfl
    cases by_ with
    | index kids =>
      cases kids
      exact .atom low first
    | low ends =>
      cases is.symm.trans ends
      exact .atom low first
    | high ends =>
      cases is.symm.trans ends
      exact .atom high second

theorem step_suffix {s : Tree} (h : StepShape s) (prod : String) : s.prod = "psuffix" ∧ isNested prod s = false := by
  cases h <;> exact ⟨rfl, by simp [isNested, Tree.prod]⟩

/-- What is listed of a place is listed of each atom its steps evaluate. -/
theorem offset_atom {t s a : Tree} (place : PlaceShape t) (sub : ∀ u ∈ visits x p n entry t.kids, u ∈ L)
    (mem : s ∈ t.kids) (by_ : Evaluates s a) :
    a.kids = [] ∨ AtomShape a ∧ (AnyWrite L ∨ ∃ m, ∀ u ∈ x.treeAccesses p m entry a, u ∈ L) := by
  cases place with
  | base y ss steps =>
    rcases List.mem_cons.mp mem with rfl | mem'
    · cases by_ with
      | index kids => cases kids
      | low ends | high ends => cases ends
    · have shape := steps s mem'
      rcases step_atom (x := x) (p := p) shape by_ with none_ | ⟨atom, path⟩
      · exact .inl none_
      · refine .inr ⟨atom, (below_listed path (n := n) fun u at_ => sub u ?_).imp_right fun h => ⟨_, h⟩⟩
        refine List.mem_flatMap.mpr ⟨s, mem, ?_⟩
        rw [(step_suffix shape _).2]
        exact at_

/-- What a place of the atom evaluates is listed with the atom. -/
theorem atom_visits {a q : Tree} (atom : AtomShape a) {m : Nat} (sub : ∀ u ∈ x.treeAccesses p m entry a, u ∈ L)
    (of : PlaceOf a q) : AnyWrite L ∨ (∀ b, ¬ Below q b) ∨
      PlaceShape q ∧ ∃ m, (∀ u ∈ visits x p m entry q.kids, u ∈ L) ∧ ∀ u ∈ x.throughRead p q, u ∈ L := by
  cases m with
  | zero => exact .inl (.of_zero sub)
  | succ m =>
    have dull : ∀ {q : Tree}, (∀ s ∈ q.kids, ∀ b, ¬ Evaluates s b) → ∀ b, ¬ Below q b := by
      intro q no b below
      induction below with
      | step mem by_ => exact no _ mem _ by_
      | deep _ _ _ ih _ => exact ih no
    cases atom with
    | literal t =>
      cases of with
      | moved kids | borrowed kids => cases kids
      | read kids =>
        cases kids
        exact .inr (.inl (dull fun _ no => nomatch no))
    | @read q' place =>
      have here : ∀ q, q = q' → PlaceShape q ∧ ∃ m, (∀ u ∈ visits x p m entry q.kids, u ∈ L) ∧
          ∀ u ∈ x.throughRead p q, u ∈ L := by
        rintro q rfl
        refine ⟨place, m, fun u mem => sub u ?_, fun u mem => sub u ?_⟩
        all_goals
          cases place
          rw [atom_place]
        · exact List.mem_append_right _ (List.mem_append_right _ mem)
        · exact List.mem_append_right _ (List.mem_append_left _ mem)
      cases of with
      | moved kids => cases kids
      | borrowed kids =>
        cases place with
        | base y ss =>
          have no : ("place" : String) = "borrow_expr" := (Tree.node.inj (List.cons.inj kids).1).1
          exact absurd no (by decide +kernel)
      | read kids => exact .inr (.inr (here _ (List.cons.inj kids).1.symm))
    | @move o q' place =>
      cases of with
      | moved kids =>
        cases kids
        refine .inr (.inr ⟨place, m, fun u mem => sub u ?_, fun u mem => sub u ?_⟩)
        all_goals rw [atom_move]
        · exact List.mem_append_right _ (List.mem_append_right _ mem)
        · exact List.mem_append_right _ (List.mem_append_left _ mem)
      | borrowed kids | read kids => cases kids
    | @borrow o amp q' place =>
      cases of with
      | moved kids => cases kids
      | borrowed kids =>
        cases kids
        refine .inr (.inr ⟨place, m, fun u mem => sub u ?_, fun u mem => sub u ?_⟩)
        all_goals rw [atom_borrow]
        · exact List.mem_append_right _ (List.mem_append_right _ mem)
        · exact List.mem_append_right _ (List.mem_append_left _ mem)
      | read kids =>
        cases kids
        refine .inr (.inl (dull fun s mem b by_ => ?_))
        rcases List.mem_cons.mp mem with rfl | mem
        · cases by_ with
          | index kids => cases kids
          | low ends | high ends => cases ends
        · cases List.mem_singleton.mp mem
          cases place with
          | base y ss =>
            cases by_ with
            | index kids => cases kids
            | low ends | high ends => cases ends

/-- A `move` consumes the whole binding it names, or is told with no place. -/
theorem move_told {a : Tree} (atom : AtomShape a) {m : Nat} (sub : ∀ u ∈ x.treeAccesses p m entry a, u ∈ L) :
    AnyWrite L ∨ ∀ o q, a.kids = [.leaf o, q] → ∃ y r, q.kids = [.node "pbase" [.leaf y]] ∧
      List.lookup y.text (scopeAt x.f p) = some r ∧
      ∀ s, ToldBy W N O x p act now L ⟨true, Place.binding act r, s⟩ := by
  cases m with
  | zero => exact .inl (.of_zero sub)
  | succ m =>
    cases atom with
    | literal t =>
      right
      intro _ _ kids
      cases kids
    | read | borrow =>
      right
      intro _ _ kids
      cases kids
    | @move o q place =>
      rw [atom_move] at sub
      cases place with
      | base y ss =>
        cases ss with
        | cons s ss =>
          exact .inl ⟨{ use := .write, place := none }, sub _ (List.mem_append_left _ (by simp [Tree.kids])), rfl, rfl, rfl⟩
        | nil =>
          have one : x.placesAt p (.node "place" [.node "pbase" [.leaf y]]) entry =
              [(List.lookup y.text (scopeAt x.f p)).map (whole x.toFnReads)] := by
            cases found : List.lookup y.text (scopeAt x.f p) <;>
              simp [MemberCtx.placesAt, through?, FnReads.readFrom, Tree.kids, found, whole]
          have listed : x.placeAccess p entry .write (.node "place" [.node "pbase" [.leaf y]]) =
              match (List.lookup y.text (scopeAt x.f p)).map (whole x.toFnReads) with
              | some q => [x.access p .write q]
              | none => [{ use := .write, place := none }, { use := .read, place := none }] := by
            unfold MemberCtx.placeAccess
            rw [one]
            simp [show (Use.write == Use.read) = false from rfl]
            rfl
          have sub' : ∀ u ∈ x.placeAccess p entry .write (.node "place" [.node "pbase" [.leaf y]]), u ∈ L :=
            fun u mem => sub u (List.mem_append_left _ (by simpa [Tree.kids] using mem))
          rw [listed] at sub'
          cases found : List.lookup y.text (scopeAt x.f p) with
          | none =>
            rw [found] at sub'
            exact .inl ⟨_, sub' _ List.mem_cons_self, rfl, rfl, rfl⟩
          | some r =>
            rw [found] at sub'
            right
            intro _ _ kids
            cases kids
            exact ⟨y, r, rfl, found, fun _ => .binding r y found .write (fun _ => rfl) (sub' _ List.mem_cons_self) rfl⟩

/-- **Every atom a place evaluates is told**, as far as it consumes. -/
theorem offsets_told {t a : Tree} (below : Below t a) : ∀ {n : Nat}, PlaceShape t →
    (∀ u ∈ visits x p n entry t.kids, u ∈ L) →
    AnyWrite L ∨ a.kids = [] ∨ AtomShape a ∧ ∃ m, ∀ u ∈ x.treeAccesses p m entry a, u ∈ L := by
  induction below with
  | step mem by_ =>
    intro n place sub
    rcases offset_atom place sub mem by_ with none_ | ⟨atom, any | listed⟩
    · exact .inr (.inl none_)
    · exact .inl any
    · exact .inr (.inr ⟨atom, listed⟩)
  | deep _ of inner ih below =>
    intro n place sub
    rcases ih place sub with any | none_ | ⟨atom, m, listed⟩
    · exact .inl any
    · cases of with
      | moved kids | borrowed kids | read kids =>
        rw [none_] at kids
        cases kids
    · rcases atom_visits atom listed of with any | no | ⟨place', m', sub', _⟩
      · exact .inl any
      · exact (no _ inner).elim
      · exact below place' sub'

theorem consumes_told {t : Tree} {n : Nat} (place : PlaceShape t) (sub : ∀ u ∈ visits x p n entry t.kids, u ∈ L) :
    OffsetsTold (ToldBy W N O x p act now L) act (scopeAt x.f p) t := by
  intro a below o q kids
  rcases offsets_told below place sub with any | none_ | ⟨atom, m, listed⟩
  · exact .inl fun d s => any.told _
  · rw [none_] at kids
    cases kids
  · rcases move_told (N := N) (O := O) (act := act) (now := now) atom listed with any | whole
    · exact .inl fun d s => any.told _
    · exact .inr (whole o q kids)

end Offsets

#print axioms move_kind
#print axioms consumes_told

end Kernel.RowRuns
