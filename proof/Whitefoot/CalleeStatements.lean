module

public import Whitefoot.CellStatements
public import Whitefoot.CalleeCover

/-!
# The statements of a called function that touch an accumulated cell (PAR-4)

A member may accumulate a cell in a function it calls, whose reference parameter
leads to the cell. `Judges.bodyAcc` then accepts what the function's body does with
that parameter, told by the reading in which its referent is the cell
(`MemberCtx.body`). `CalleeStatementsCovered` speaks of the reading with no cell
(`SiteCode.calleeCtx?`), which tells the same accesses without saying what they do:
an access it tells below the parameter is told by the other as one of the cell,
but for those an argument that passes the cell on to a call would make
(`MemberCtx.bare_told`), and one with no place by one with none.

So where a step under the call touches the cell, the statement the function is
executing accumulates the cell or keeps its value, reports an accepted call
write (`Judges.Accepts.body`), or passes the referent as an argument
(`calleeCode_touchesAccumulate`). Passing alone does not establish a write.
For a reported member call, `cellAcc_accepts` gives acceptance.
-/

@[expose] public section


namespace Kernel

namespace MemberCtx

/-! ## The reading with no cell -/

/-- The reading of the same statements with no cell. -/
def bare (c : MemberCtx) : MemberCtx := { c with cells := [], through := false, kept := [], held := [], writes := [] }

theorem calleeCtx_bare (prm : RowParams) (src : Source) (g : SourceFn) (r : String) :
    MemberCtx.of prm src g [] (.statement [] []) = (MemberCtx.body prm src g r).bare := rfl

section Bare

variable (c : MemberCtx) (p : SPos)

theorem bare_prm : c.bare.prm = c.prm := rfl

theorem bare_src : c.bare.src = c.src := rfl

/-- Both readings use the same reference flow at each statement. -/
theorem bare_placesAt (entry : Bool) (t : Tree) : c.bare.placesAt p t entry = c.placesAt p t entry := rfl

theorem bare_cellOf (q : ResolvedPlace) : c.bare.cellOf q = none := by
  unfold MemberCtx.cellOf
  split <;> rfl

theorem bare_passes (a : Tree) : c.bare.passes p a = false := by
  unfold MemberCtx.passes
  split
  · rename_i t _
    have none_ : c.bare.isCell = fun _ => none := funext fun r => bare_cellOf c _
    rw [none_]
    cases c.bare.wholeAt p t <;> rfl
  · rfl
  · rfl

theorem bare_referredPlaces (entry : Bool) (a : Tree) : c.bare.referredPlaces p entry a = c.referredPlaces p entry a := rfl

/-- The place an access of the reading names. -/
theorem access_root {u : Use} {q : ResolvedPlace} {w : SitePlace} (h : (c.access p u q).place = some w) :
    w.place.root = q.place.root := by
  have named : ∀ z : ResolvedPlace, (c.name p z).place = z.place := fun _ => rfl
  unfold MemberCtx.access at h
  cases h
  split <;> exact congrArg (·.root) (named _)

/-- A call's arguments that pass no cell on are all evaluated. -/
theorem evaluatedKids_all {kids : List Tree}
    (none_ : ∀ fs, Tree.node "fieldinit_list" fs ∈ kids → ∀ z x y a, Tree.node z [x, y, a] ∈ fs → c.passes p a = false) :
    c.evaluatedKids p kids = kids := by
  unfold MemberCtx.evaluatedKids
  refine (List.map_congr_left (g := id) fun k hk => ?_).trans (List.map_id _)
  split
  · rename_i fs
    refine congrArg (Tree.node "fieldinit_list") (List.filter_eq_self.mpr fun f hf => ?_)
    split
    · rename_i z x y a
      rw [none_ fs hk z x y a hf]
      rfl
    · rfl
  · rfl

end Bare

/-! ## What the two readings tell -/

/-- Tree `k` is one that the reading of a node with the children `kids` visits. -/
def Under (kids : List Tree) (k : Tree) : Prop :=
  k ∈ kids ∨ ∃ t ∈ kids, k ∈ t.kids ∨ ∃ u ∈ t.kids, k ∈ u.kids

/-- A tree has, outside the statements it nests, a call that is given the cell. -/
inductive Passes (c : MemberCtx) (p : SPos) : Tree → Prop
  | call {kids fs : List Tree} {z : String} {x y a : Tree} : Tree.node "fieldinit_list" fs ∈ kids →
      Tree.node z [x, y, a] ∈ fs → c.passes p a = true → Passes c p (.node "call" kids)
  | within {prod : String} {kids : List Tree} {k : Tree} : Under kids k → isNested prod k = false → Passes c p k →
      Passes c p (.node prod kids)

/-- For each access of `l` with no place `l'` has one, and for each below the
parameter `r` it has one of the cell, or `N` holds. -/
def Told (N : Prop) (r : String) (l l' : List (FootAccess SitePlace)) : Prop :=
  ∀ a ∈ l, (a.place = none → N ∨ ∃ b ∈ l', b.place = none) ∧
    ∀ q, a.place = some q → q.place.root = .refParam r → N ∨ ∃ b ∈ l', b.use.cell? = some 0

namespace Told

variable {N N' : Prop} {r : String} {l l' k k' : List (FootAccess SitePlace)}

theorem of (h : N) : Told N r l l' := fun _ _ => ⟨fun _ => .inl h, fun _ _ _ => .inl h⟩

theorem nil : Told N r [] l' := fun _ h => absurd h List.not_mem_nil

/-- Accesses with no place are told by the same ones. -/
theorem same (none_ : ∀ a ∈ l, a.place = none) : Told N r l l := fun a ha =>
  ⟨fun h => .inr ⟨a, ha, h⟩, fun q hq => by rw [none_ a ha] at hq; cases hq⟩

theorem unplaced {a b : FootAccess SitePlace} (none_ : a.place = none) (none' : b.place = none) :
    Told N r [a] [b] := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact ⟨fun _ => .inr ⟨b, List.mem_singleton.mpr rfl, none'⟩, fun q hq => by rw [none_] at hq; cases hq⟩

theorem unresolved : Told N r [unresolvedWrite] [unresolvedWrite] := unplaced rfl rfl

theorem kind (u : AccessKind) : Told N r (Kernel.unplaced u) (Kernel.unplaced u) := unplaced rfl rfl

theorem append (h : Told N r l l') (h' : Told N r k k') : Told N r (l ++ k) (l' ++ k') := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact ⟨fun none_ => ((h a ha).1 none_).imp id fun ⟨b, hb, e⟩ => ⟨b, List.mem_append_left _ hb, e⟩,
      fun q hq root => ((h a ha).2 q hq root).imp id fun ⟨b, hb, e⟩ => ⟨b, List.mem_append_left _ hb, e⟩⟩
  · exact ⟨fun none_ => ((h' a ha).1 none_).imp id fun ⟨b, hb, e⟩ => ⟨b, List.mem_append_right _ hb, e⟩,
      fun q hq root => ((h' a ha).2 q hq root).imp id fun ⟨b, hb, e⟩ => ⟨b, List.mem_append_right _ hb, e⟩⟩

theorem flatMap {A : Type} {xs : List A} {f g : A → List (FootAccess SitePlace)}
    (h : ∀ x ∈ xs, Told N r (f x) (g x)) : Told N r (xs.flatMap f) (xs.flatMap g) := by
  intro a ha
  obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp ha
  exact ⟨fun none_ => ((h x hx a ha).1 none_).imp id fun ⟨b, hb, e⟩ => ⟨b, List.mem_flatMap.mpr ⟨x, hx, hb⟩, e⟩,
    fun q hq root => ((h x hx a ha).2 q hq root).imp id fun ⟨b, hb, e⟩ => ⟨b, List.mem_flatMap.mpr ⟨x, hx, hb⟩, e⟩⟩

theorem map {A : Type} {xs : List A} {f g : A → FootAccess SitePlace} (h : ∀ x, Told N r [f x] [g x]) :
    Told N r (xs.map f) (xs.map g) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  have at_ := h x _ (List.mem_singleton.mpr rfl)
  exact ⟨fun none_ => (at_.1 none_).imp id fun ⟨b, hb, e⟩ =>
      ⟨g x, List.mem_map.mpr ⟨x, hx, rfl⟩, List.mem_singleton.mp hb ▸ e⟩,
    fun q hq root => (at_.2 q hq root).imp id fun ⟨b, hb, e⟩ =>
      ⟨g x, List.mem_map.mpr ⟨x, hx, rfl⟩, List.mem_singleton.mp hb ▸ e⟩⟩

theorem kindsAt {ks : Option (List AccessKind)} {f g : AccessKind → List (FootAccess SitePlace)}
    (h : ∀ u, Told N r (f u) (g u)) : Told N r (Kernel.kindsAt ks f) (Kernel.kindsAt ks g) := by
  cases ks with
  | none => exact unresolved
  | some ks => exact flatMap fun u _ => h u

theorem weaken (h : Told N r l l') (more : N → N') : Told N' r l l' :=
  fun a ha => ⟨fun none_ => ((h a ha).1 none_).imp more id, fun q hq root => ((h a ha).2 q hq root).imp more id⟩

end Told

section Tell

variable {c : MemberCtx} {r : String} {N : Prop} (one : c.cells = [r]) (through : c.through = true) (p : SPos)

include one through

theorem cellOf_param {q : ResolvedPlace} (root : q.place.root = .refParam r) : c.cellOf q = some 0 := by
  unfold MemberCtx.cellOf
  rw [root]
  simp [one, through]

theorem access_told (u u' : Use) (q : ResolvedPlace) (d d' : Bool) :
    Told N r [{ c.bare.access p u q with defines := d }] [{ c.access p u' q with defines := d' }] := by
  intro a ha
  rw [List.mem_singleton.mp ha]
  refine ⟨fun none_ => absurd none_ (Option.some_ne_none _), fun w hw root => ?_⟩
  have at_ : (c.bare.access p u q).place = some w := hw
  rw [access_root c.bare p at_] at root
  refine .inr ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  show (((c.cellOf q).map fun i => otherUse i u').getD u').cell? = some 0
  rw [cellOf_param one through root]
  show (otherUse 0 u').cell? = some 0
  unfold otherUse
  split <;> rfl

theorem placeAccess_told (entry : Bool) (u : Use) (t : Tree) : Told N r (c.bare.placeAccess p entry u t) (c.placeAccess p entry u t) := by
  unfold MemberCtx.placeAccess
  have length : c.bare.capturedLength p t = c.capturedLength p t := rfl
  rw [bare_placesAt, length]
  split
  · exact Told.nil
  refine Told.flatMap fun target _ => ?_
  cases target with
  | none =>
    refine Told.same fun a ha => ?_
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · rw [List.mem_singleton.mp ha]
  | some q => exact access_told one through p u u q false false

omit one through in
theorem binding_off (l' : List (FootAccess SitePlace)) (u : Use) (n : String) (ty : Option MT) (d : Bool) :
    Told N r [{ c.bare.access p u { place := ⟨.binding n, []⟩, ty } with defines := d }] l' := by
  intro a ha
  rw [List.mem_singleton.mp ha]
  refine ⟨fun none_ => absurd none_ (Option.some_ne_none _), fun q hq => ?_⟩
  have at_ : (c.bare.access p u { place := ⟨.binding n, []⟩, ty }).place = some q := hq
  rw [access_root c.bare p at_]
  exact fun no => by cases no

omit one through in
theorem throughRead_at (c : MemberCtx) {t s : Tree} {x : Tok} {rest : List Tree}
    (at_ : t.kids = .node "pbase" [.leaf x] :: s :: rest) :
    c.throughRead p t = if isReferentStep s then
        match List.lookup x.text (scopeAt c.f p) with
        | some r => [c.access p .read { place := ⟨.binding r, []⟩, ty := c.tys.lookup r }]
        | none => [{ use := .read, place := none }]
      else [] := by
  unfold MemberCtx.throughRead
  rw [at_]
  rfl

omit one through in
theorem throughRead_off (c : MemberCtx) {t : Tree}
    (no : ¬∃ x s rest, t.kids = .node "pbase" [.leaf x] :: s :: rest) : c.throughRead p t = [] := by
  unfold MemberCtx.throughRead
  split
  · rename_i x s rest at_
    exact absurd ⟨x, s, rest, at_⟩ no
  · rfl

omit one through in
theorem throughRead_told (t : Tree) : Told N r (c.bare.throughRead p t) (c.throughRead p t) := by
  by_cases at_ : ∃ x s rest, t.kids = .node "pbase" [.leaf x] :: s :: rest
  · obtain ⟨x, s, rest, at_⟩ := at_
    rw [throughRead_at p c.bare at_, throughRead_at p c at_]
    by_cases referent : isReferentStep s = true
    · rw [ite_eq_left referent, ite_eq_left referent]
      have scope : List.lookup x.text (scopeAt c.bare.f p) = List.lookup x.text (scopeAt c.f p) := rfl
      rw [scope]
      cases List.lookup x.text (scopeAt c.f p) with
      | none => exact Told.unplaced rfl rfl
      | some n => exact binding_off p _ .read n _ false
    · rw [ite_eq_right referent]
      exact Told.nil
  · rw [throughRead_off p c.bare at_]
    exact Told.nil

omit one through in
theorem borrowAccess_told (entry : Bool) (t : Tree) : Told N r (c.bare.borrowAccess p entry t) (c.borrowAccess p entry t) := by
  unfold MemberCtx.borrowAccess
  rw [bare_placesAt]
  refine Told.flatMap fun target _ => ?_
  cases target with
  | none => exact Told.unplaced rfl rfl
  | some q =>
    dsimp only
    rw [bare_cellOf]
    exact Told.nil

omit one through in
theorem dependencyReads_told (entry : Bool) (g : List String) (args : List (String × Tree)) :
    Told N r (c.bare.dependencyReads p entry g args) (c.dependencyReads p entry g args) := by
  have equal : c.bare.dependencyReads p entry g args = c.dependencyReads p entry g args := by
    unfold MemberCtx.dependencyReads
    simp only [bare_referredPlaces]
  rw [equal]
  refine Told.same fun a ha => ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  rfl

theorem linkedRow_told (entry : Bool) (n : Tree) :
    Told N r (c.bare.linkedRow p entry n) (c.linkedRow p entry n) := by
  unfold MemberCtx.linkedRow
  rw [show c.bare.linkedAt? n = c.linkedAt? n from rfl]
  cases c.linkedAt? n with
  | none => exact Told.unresolved
  | some d =>
    dsimp only
    refine Told.append ?_ (dependencyReads_told p entry _ _)
    have refers : c.bare.referredPlaces p entry = c.referredPlaces p entry := rfl
    have select : c.bare.selectedRegion = c.selectedRegion := rfl
    rw [refers, select]
    refine Told.flatMap fun e _ => Told.map fun target => ?_
    cases target with
    | none => exact Told.unplaced rfl rfl
    | some q => exact access_told one through p _ _ q false false

theorem formalRow_told (entry : Bool) (n : Tree) :
    Told N r (c.bare.formalRow p entry n) (c.formalRow p entry n) := by
  unfold MemberCtx.formalRow
  have refers : c.bare.referredPlaces p entry = c.referredPlaces p entry := rfl
  have select : c.bare.selectedRegion = c.selectedRegion := rfl
  have own : c.bare.ownEntries n = c.ownEntries n := rfl
  have formal : formalCallee c.bare.prm c.bare.f.name n = formalCallee c.prm c.f.name n := rfl
  rw [refers, select, own, formal]
  refine Told.flatMap fun e _ => Told.map fun target => ?_
  cases target with
  | none => exact Told.unplaced rfl rfl
  | some q => exact access_told one through p _ _ q false false

theorem calleeRow_told (entry : Bool) (name : String) (args : List (String × Tree)) :
    Told N r (c.bare.calleeRow p entry name args) (c.calleeRow p entry name args) := by
  unfold MemberCtx.calleeRow
  rw [bare_src]
  cases c.src.fnDecl? name with
  | none => exact Told.unresolved
  | some d =>
    have refers : c.bare.referredPlaces p entry = c.referredPlaces p entry := funext (bare_referredPlaces c p entry)
    rw [refers]
    refine Told.flatMap fun e _ => Told.map fun target => ?_
    cases target with
    | none => exact Told.unplaced rfl rfl
    | some q =>
      dsimp only
      rw [bare_cellOf]
      dsimp only
      by_cases root : q.place.root = .refParam r
      · rw [cellOf_param one through root]
        dsimp only
        by_cases pass : (e.writes && (args.lookup e.param).any (c.passes p)) = true
        · rw [ite_eq_left pass]
          intro a ha
          rw [List.mem_singleton.mp ha]
          exact ⟨fun none_ => absurd none_ (Option.some_ne_none _), fun _ _ _ => .inr ⟨_, List.mem_singleton.mpr rfl, rfl⟩⟩
        · rw [ite_eq_right pass]
          exact access_told one through p _ _ q false false
      · intro a ha
        rw [List.mem_singleton.mp ha]
        refine ⟨fun none_ => absurd none_ (Option.some_ne_none _), fun w hw root' => ?_⟩
        rw [access_root c.bare p hw] at root'
        exact absurd root' root

omit one through in
theorem declares_told (u : AccessKind) : Told N r (c.bare.declares p u) (c.declares p u) := by
  unfold MemberCtx.declares
  have names : declaredBy c.bare.f p = declaredBy c.f p := rfl
  rw [names]
  cases declaredBy c.f p with
  | nil => exact Told.kind u
  | cons n ns => exact Told.map fun x => binding_off p _ (footUse u) x _ _

omit one through in
/-- What is told of an atom that is a place and borrows none. -/
theorem atom_place (c : MemberCtx) (fuel : Nat) (entry : Bool) {q : String} {ks : List Tree}
    (no : ¬∃ u t, q = "borrow_expr" ∧ ks = [u, t]) :
    c.treeAccesses p (fuel + 1) entry (.node "atom" [.node q ks]) =
      if (Tree.node q ks).prod == "place" then
        kindsAt (ownKinds .function (.node q ks)) (fun k => c.placeAccess p entry (footUse k) (.node q ks)) ++
          (c.throughRead p (.node q ks) ++
            ks.flatMap fun k => if isNested "atom" k then [] else c.treeAccesses p fuel entry k)
      else [unresolvedWrite] := by
  conv =>
    lhs
    unfold MemberCtx.treeAccesses
  have proof : isProofNode "atom" = false := by decide
  simp only [proof, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  repeat' first
    | rfl
    | (exfalso; simp_all; done)
    | split
  rename_i same _ _
  cases same
  rfl

omit one through in
/-- An atom of a form the grammar does not give is told as a write of no place. -/
theorem atom_odd (c : MemberCtx) (fuel : Nat) (entry : Bool) {kids : List Tree} (single : ∀ k, kids ≠ [k])
    (moved : ∀ x t, kids ≠ [.leaf x, t]) :
    c.treeAccesses p (fuel + 1) entry (.node "atom" kids) = [unresolvedWrite] := by
  conv =>
    lhs
    unfold MemberCtx.treeAccesses
  have proof : isProofNode "atom" = false := by decide
  simp only [proof, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  split
  · exact absurd rfl (single _)
  · exact absurd rfl (moved _ _)
  · exact absurd rfl (single _)
  · exact absurd rfl (single _)
  · rfl

/-- Each access the reading with no cell tells of a tree below the parameter is
told of the cell, or the tree has a call that is given the cell. -/
theorem treeAccesses_told : ∀ (fuel : Nat) (entry : Bool) (t : Tree),
    Told (Passes c p t) r (c.bare.treeAccesses p fuel entry t) (c.treeAccesses p fuel entry t)
  | 0, _, t => by
    unfold MemberCtx.treeAccesses
    exact Told.unresolved
  | _ + 1, _, .leaf _ => by
    unfold MemberCtx.treeAccesses
    exact Told.nil
  | fuel + 1, entry, .node prod kids => by
    have visit : ∀ (before : Bool) (ks : List Tree), (∀ k ∈ ks, Under kids k) → Told (Passes c p (.node prod kids)) r
        (ks.flatMap fun k => if isNested prod k then [] else c.bare.treeAccesses p fuel before k)
        (ks.flatMap fun k => if isNested prod k then [] else c.treeAccesses p fuel before k) := by
      intro before ks under
      refine Told.flatMap fun k hk => ?_
      by_cases nested : isNested prod k = true
      · rw [ite_eq_left nested]
        exact Told.nil
      · rw [ite_eq_right nested, ite_eq_right nested]
        exact (treeAccesses_told fuel before k).weaken fun pass =>
          .within (under k hk) (Bool.eq_false_iff.mpr nested) pass
    have evaluated : ∀ (before : Bool) (t : Tree), (∀ k ∈ t.kids, Under kids k) → Told (Passes c p (.node prod kids)) r
        (c.bare.throughRead p t ++ t.kids.flatMap fun k => if isNested prod k then [] else c.bare.treeAccesses p fuel before k)
        (c.throughRead p t ++ t.kids.flatMap fun k => if isNested prod k then [] else c.treeAccesses p fuel before k) :=
      fun before t under => (throughRead_told p t).append (visit before _ under)
    by_cases bound : ∃ q ks, prod = "atom" ∧ kids = [.node q ks] ∧ ¬∃ u t, q = "borrow_expr" ∧ ks = [u, t]
    · obtain ⟨q, ks, rfl, rfl, no⟩ := bound
      rw [atom_place p c.bare fuel entry no, atom_place p c fuel entry no]
      by_cases place : ((Tree.node q ks).prod == "place") = true
      · rw [ite_eq_left place, ite_eq_left place]
        exact (Told.kindsAt fun u => placeAccess_told one through p _ _ _).append
          (evaluated entry (.node q ks) fun k hk => .inr ⟨_, List.mem_singleton.mpr rfl, .inl hk⟩)
      · rw [ite_eq_right place, ite_eq_right place]
        exact Told.unresolved
    by_cases odd : prod = "atom" ∧ (∀ k, kids ≠ [k]) ∧ ∀ x t, kids ≠ [.leaf x, t]
    · obtain ⟨rfl, single, moved⟩ := odd
      rw [atom_odd p c.bare fuel entry single moved, atom_odd p c fuel entry single moved]
      exact Told.unresolved
    unfold MemberCtx.treeAccesses
    simp only [bare_prm, bare_src]
    by_cases proof : isProofNode prod = true
    · rw [ite_eq_left proof]
      exact Told.nil
    rw [ite_eq_right proof, ite_eq_right proof]
    by_cases atom : (prod == "atom") = true
    · rw [ite_eq_left atom, ite_eq_left atom]
      rcases kids with _ | ⟨k, _ | ⟨k₂, _ | ⟨k₃, rest⟩⟩⟩
      · exact absurd ⟨eq_of_beq atom, fun _ h => by simp at h, fun _ _ h => by simp at h⟩ odd
      · cases k with
        | leaf x => exact Told.kindsAt fun u => Told.kind u
        | node q ks =>
          by_cases borrow : ∃ u t, q = "borrow_expr" ∧ ks = [u, t]
          · obtain ⟨u, t, rfl, rfl⟩ := borrow
            refine Told.append (Told.append (Told.kindsAt fun u => Told.kind u) (borrowAccess_told p entry t)) ?_
            exact evaluated _ t fun k hk => .inr ⟨_, List.mem_singleton.mpr rfl, .inr ⟨t, by simp [Tree.kids], hk⟩⟩
          · exact absurd ⟨q, ks, eq_of_beq atom, rfl, borrow⟩ bound
      · cases k with
        | leaf x =>
          refine Told.append (Told.kindsAt fun u => ?_)
            (evaluated entry k₂ fun k hk => .inr ⟨k₂, by simp, .inl hk⟩)
          by_cases single : (k₂.kids.length == 1) = true
          · rw [ite_eq_left single, ite_eq_left single]
            exact placeAccess_told one through p _ _ _
          · rw [ite_eq_right single, ite_eq_right single]
            exact Told.kind u
        | node q ks => exact absurd ⟨eq_of_beq atom, fun _ h => by simp at h, fun _ _ h => by simp at h⟩ odd
      · exact absurd ⟨eq_of_beq atom, fun _ h => by simp at h, fun _ _ h => by simp at h⟩ odd
    rw [ite_eq_right atom, ite_eq_right atom]
    by_cases call : (prod == "call") = true
    · rw [ite_eq_left call, ite_eq_left call]
      by_cases pass : ∃ fs z x y a, Tree.node "fieldinit_list" fs ∈ kids ∧ Tree.node z [x, y, a] ∈ fs ∧
          c.passes p a = true
      · obtain ⟨fs, z, x, y, a, among, arg, pass⟩ := pass
        obtain rfl := eq_of_beq call
        exact Told.of (.call among arg pass)
      have all : c.evaluatedKids p kids = kids := by
        refine evaluatedKids_all c p fun fs among z x y a arg => ?_
        cases on : c.passes p a with
        | false => rfl
        | true => exact absurd ⟨fs, z, x, y, a, among, arg, on⟩ pass
      have all' : c.bare.evaluatedKids p kids = kids :=
        evaluatedKids_all c.bare p fun _ _ _ _ _ a _ => bare_passes c p a
      refine Told.append (Told.append ?_ (Told.append ?_ (formalRow_told one through p entry _))) ?_
      · cases calleeClass? (resolveCall c.prm c.src (.node prod kids)) with
        | none => exact Told.unresolved
        | some cls => exact Told.kindsAt fun u => Told.kind u
      · cases resolveCall c.prm c.src (.node prod kids) with
        | function name =>
          dsimp only
          cases c.src.fn? name with
          | none => exact Told.unresolved
          | some g => exact (calleeRow_told one through p entry name _).append (dependencyReads_told p entry g.refParams _)
        | external _ => exact linkedRow_told one through p entry _
        | _ => exact Told.nil
      · cases resolveCall c.prm c.src (.node prod kids) with
        | function name =>
          dsimp only
          rw [all, all']
          exact visit entry kids fun k hk => .inl hk
        | _ => exact visit entry kids fun k hk => .inl hk
    rw [ite_eq_right call, ite_eq_right call]
    by_cases set_ : (prod == "set_stmt") = true
    · rw [ite_eq_left set_, ite_eq_left set_]
      rcases kids with _ | ⟨k, _ | ⟨t, rest⟩⟩
      · exact Told.unresolved
      · exact Told.unresolved
      · refine Told.append (Told.append (Told.kindsAt fun u => placeAccess_told one through p _ _ _) ?_) ?_
        · exact evaluated _ t fun k hk => .inr ⟨t, by simp, .inl hk⟩
        · exact visit entry rest fun k hk => .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))
    rw [ite_eq_right set_, ite_eq_right set_]
    by_cases rhs : (prod == "ordinary_let_rhs") = true
    · rw [ite_eq_left rhs, ite_eq_left rhs]
      exact Told.append (Told.kindsAt fun u => declares_told p u) (visit entry kids fun k hk => .inl hk)
    rw [ite_eq_right rhs, ite_eq_right rhs]
    by_cases branch : (prod == "value_match" || prod == "match_stmt") = true
    · rw [ite_eq_left branch, ite_eq_left branch]
      refine Told.append (Told.append (Told.append ?_ ?_) ?_) (visit entry kids fun k hk => .inl hk)
      · split
        · exact declares_told p _
        · exact Told.nil
      · unfold MemberCtx.armWrites
        refine Told.flatMap fun a _ => Told.map fun b => ?_
        exact binding_off (c := c) p _ .write (binderName b.2 (p ++ [a.2])) _ false
      · unfold MemberCtx.dispatchTag
        split
        · exact placeAccess_told one through p _ _ _
        · exact Told.nil
    rw [ite_eq_right branch, ite_eq_right branch]
    by_cases value : (prod == "value_if") = true
    · rw [ite_eq_left value, ite_eq_left value]
      exact Told.append (declares_told p _) (visit entry kids fun k hk => .inl hk)
    rw [ite_eq_right value, ite_eq_right value]
    by_cases block : (prod == "if_stmt" || prod == "for_stmt") = true
    · rw [ite_eq_left block, ite_eq_left block]
      exact visit entry kids fun k hk => .inl hk
    rw [ite_eq_right block, ite_eq_right block]
    by_cases ret : (prod == "return_stmt") = true
    · rw [ite_eq_left ret, ite_eq_left ret]
      let cut := kids.findIdx (callsOut c.prm c.src) + 1
      have children := Told.append (visit entry (kids.take cut) fun k hk => .inl (List.mem_of_mem_take hk))
        (visit false (kids.drop cut) fun k hk => .inl (List.mem_of_mem_drop hk))
      cases formOf (.node prod kids) with
      | none => exact children
      | some _ => exact Told.append (Told.kindsAt fun u => Told.kind u) children
    rw [ite_eq_right ret, ite_eq_right ret]
    cases formOf (.node prod kids) with
    | none => exact visit entry kids fun k hk => .inl hk
    | some _ => exact Told.append (Told.kindsAt fun u => Told.kind u) (visit entry kids fun k hk => .inl hk)

omit one through in
theorem tell_all_kept {a : FootAccess SitePlace} : ∀ (ys : List Accumulation) (l : List (FootAccess SitePlace)),
    a ∈ l → ∃ b ∈ ys.foldl (fun l y => l.map y.tell) l, b.use.cell? = a.use.cell? ∧ b.place = a.place
  | [], _, h => ⟨a, h, rfl, rfl⟩
  | y :: ys, l, h => by
    obtain ⟨b, hb, cell, place⟩ := tell_all_kept ys (l.map y.tell) (List.mem_map.mpr ⟨a, h, rfl⟩)
    exact ⟨b, hb, cell.trans (CellsTold.tell_kept y a).1, place.trans (CellsTold.tell_kept y a).2⟩

/-- The accesses the reading with no cell tells of a statement are told as `Told`
says, but for a statement with a call that is given the cell. -/
theorem bare_told {s : Tree} (stmt : c.stmt? p = some s) :
    Told (Passes c p s) r (c.bare.statementAccesses p) (c.statementAccesses p) := by
  have stmt' : c.bare.stmt? p = some s := stmt
  unfold MemberCtx.statementAccesses
  rw [stmt, stmt']
  intro a told
  have told : a ∈ c.bare.plainAccesses p s ++ c.bare.joinAccesses p := told
  rcases List.mem_append.mp told with told | told
  case inr =>
    obtain ⟨d, _, _, e, _, made⟩ := MemberCtx.mem_joinAccesses told
    have place := (c.bare.joinAccess_told made).1
    refine ⟨fun none_ => (by rw [place] at none_; cases none_), fun q at_ root => ?_⟩
    rw [place] at at_
    cases at_
    have root : SRoot.binding e.1 = .refParam r := root
    cases root
  have each := treeAccesses_told one through p _ true s a told
  exact ⟨fun none_ => (each.1 none_).imp id fun ⟨b, hb, e⟩ =>
      (tell_all_kept (c.accumulates p s) _ hb).elim fun b' ⟨hb', _, place⟩ =>
        ⟨b', List.mem_append_left _ hb', place.trans e⟩,
    fun q at_ root => (each.2 q at_ root).imp id fun ⟨b, hb, e⟩ =>
      (tell_all_kept (c.accumulates p s) _ hb).elim fun b' ⟨hb', cell, _⟩ =>
        ⟨b', List.mem_append_left _ hb', cell.trans e⟩⟩

end Tell

end MemberCtx

/-! ## What the judgment accepts of a body -/

/-- The judgment accepts what the body of the function `g` does with what its
reference parameter `x` leads to. -/
def Judges.Accepts {Q : Type} (J : Judges Q) (g x : String) : Prop :=
  ∃ roots n way, ((g, x), way) ∈ BodyAcc.resolve (BodyAcc.reached J.body J.callees roots) n

/-- What a body does with the referent is accepted use by use. -/
def BodyUse.accumulates {Q : Type} (J : Judges Q) : BodyUse → Prop
  | .op _ fromOld clean => fromOld = true ∧ clean = true
  | .mark _ clean => clean = true
  | .oldRead onlyOld => onlyOld = true
  | .measureRead reached => reached = false
  | .other => False
  | .call g y => J.Accepts g y

private theorem resolved_body {body : BodyAcc.Reading} {records : List (BodyAcc.Recorded body)}
    {key : BodyAcc.Key} {way : Option AccBy} {n : Nat} (h : (key, way) ∈ BodyAcc.resolve records n) :
    ∃ m < n, BodyAcc.summarize (BodyAcc.resolve records m) (body key.1 key.2) = some way := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [BodyAcc.resolve] at h
    rcases List.mem_append.mp h with old | fresh
    · obtain ⟨m, lt, got⟩ := ih old
      exact ⟨m, Nat.lt_succ_of_lt lt, got⟩
    obtain ⟨r, _, new⟩ := List.mem_filterMap.mp fresh
    split at new
    · cases new
    obtain ⟨w, got, eq⟩ := Option.map_eq_some_iff.mp new
    change (r.key, w) = (key, way) at eq
    cases Prod.mk.inj eq with
    | intro k v =>
      rw [r.read, k, v] at got
      exact ⟨n, Nat.lt_succ_self _, got⟩

theorem Judges.Accepts.uses {Q : Type} {J : Judges Q} {g x : String} (h : J.Accepts g x) :
    ∀ u ∈ J.body g x, u.accumulates J := by
  obtain ⟨roots, n, way, mem⟩ := h
  obtain ⟨m, _, got⟩ := resolved_body mem
  intro u hu
  unfold BodyAcc.summarize at got
  obtain ⟨xs, ys, step⟩ := foldl_each_some (fun _ => rfl) (J.body g x) none way got u hu
  cases u with
  | op row fromOld clean => cases fromOld <;> cases clean <;> first | exact ⟨rfl, rfl⟩ | simp at step
  | mark v clean => cases clean <;> first | exact rfl | simp at step
  | oldRead onlyOld => cases onlyOld <;> first | exact rfl | simp at step
  | measureRead reached => cases reached <;> first | exact rfl | simp at step
  | other => cases step
  | call f y =>
    obtain ⟨w, found, _⟩ := Option.bind_eq_some_iff.mp step
    exact ⟨roots, m, w, EntryStart.mem_of_lookup found⟩

/-- Where a cell is accepted, so is what each call that writes it does. -/
theorem cellAcc_accepts {Q : Type} {J : Judges Q} {serves : Serves} {uses : List Use} {i : Nat} {w : AccBy}
    (h : J.cellAcc serves uses i = some w) {g x : String} (call : Use.callWrite i g x ∈ uses) : J.Accepts g x := by
  unfold Judges.cellAcc at h
  dsimp only at h
  split at h
  · rename_i ways
    obtain ⟨xs, ys, step⟩ := foldl_each_some (fun _ => rfl) uses [] _ ways _ call
    dsimp only at step
    have self : ((Use.callWrite i g x).cell? != some i) = false := by simp [Use.cell?]
    rw [self] at step
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    split at step
    · split at step
      · rename_i zs got
        unfold BodyAcc.get at got
        have mem := EntryStart.mem_of_lookup got
        unfold Judges.bodyAcc at mem
        split at mem
        · cases mem
        exact ⟨_, _, zs, mem⟩
      · cases step
    · cases step
  · cases h

/-- What a source's judges accept of a body: its function is one of the source,
and each access its reading tells of the cell accumulates it. -/
theorem Judges.Accepts.body {prm : RowParams} {src : Source} {J : Judges SitePlace} (body : J.body = bodyUses prm src)
    {g x : String} (h : J.Accepts g x) :
    ∃ f, src.fn? g = some f ∧ x ∈ f.refParams ∧
      ∀ a ∈ (MemberCtx.body prm src f x).view.accesses, a.place ≠ none ∧
        (a.use.cell? ≠ none → a.use.accumulates = true) ∧ ∀ i f' y, a.use = .callWrite i f' y → J.Accepts f' y := by
  have uses := h.uses
  rw [body] at uses
  unfold bodyUses at uses
  cases fn : src.fn? g with
  | none =>
    rw [fn] at uses
    exact False.elim (uses .other List.mem_cons_self)
  | some f =>
    rw [fn] at uses
    dsimp only at uses
    split at uses
    · exact False.elim (uses .other List.mem_cons_self)
    rename_i follows
    refine ⟨f, rfl, ?_, fun a ha => ?_⟩
    · cases among : f.refParams.contains x with
      | true => simpa using among
      | false =>
        rw [among] at follows
        exact absurd rfl follows
    have use : ∀ u, (match a.place, a.use with
        | none, _ => some .other
        | _, .opWrite _ row old clean => some (.op row old clean)
        | _, .cellRead _ old => some (.oldRead old)
        | _, .callWrite _ h y => some (.call h y)
        | _, .markWrite .. => some .other
        | _, _ => none : Option BodyUse) = some u → u.accumulates J :=
      fun u made => uses u (List.mem_filterMap.mpr ⟨a, ha, made⟩)
    cases place : a.place with
    | none =>
      rw [place] at use
      exact False.elim (use _ rfl)
    | some q =>
      rw [place] at use
      refine ⟨Option.some_ne_none q, fun cell => ?_, fun i f' y is => ?_⟩
      · cases is : a.use with
        | opWrite i row old clean =>
          rw [is] at use
          obtain ⟨o, k⟩ := use _ rfl
          simp only [Use.accumulates, o, k, Bool.and_self]
        | markWrite i v clean =>
          rw [is] at use
          exact False.elim (use _ rfl)
        | cellRead i old =>
          rw [is] at use
          exact use _ rfl
        | callWrite i f' y => rfl
        | _ =>
          rw [is] at cell
          exact absurd rfl cell
      · rw [is] at use
        exact use _ rfl

/-- In an accepted body, a statement told of an access below the parameter
accumulates the cell or keeps its value in a temporary, or makes a call that writes
it, which is accepted too, or gives it to a call. An access with no place is told
of a statement of the last kind alone. -/
theorem body_statement {prm : RowParams} {src : Source} {J : Judges SitePlace} (body : J.body = bodyUses prm src)
    {g x : String} (accepts : J.Accepts g x) {f : SourceFn} (fn : src.fn? g = some f) {p : SPos}
    (at_ : p ∈ (MemberCtx.body prm src f x).member.positions f) {a : FootAccess SitePlace}
    (told : a ∈ (MemberCtx.of prm src f [] (.statement [] [])).statementAccesses p)
    (at_place : a.place = none ∨ ∃ q, a.place = some q ∧ q.place.root = .refParam x) :
    ∃ s, (MemberCtx.body prm src f x).stmt? p = some s ∧
      ((∃ y ∈ (MemberCtx.body prm src f x).accumulates p s, y.cell = 0) ∨
        (∃ b ∈ (MemberCtx.body prm src f x).statementAccesses p, ∃ h z, b.use = .callWrite 0 h z ∧ J.Accepts h z) ∨
          MemberCtx.Passes (MemberCtx.body prm src f x) p s) := by
  obtain ⟨f', fn', _, each⟩ := accepts.body body
  cases fn.symm.trans fn'
  rw [MemberCtx.calleeCtx_bare prm src f x] at told
  have among : ∀ b ∈ (MemberCtx.body prm src f x).statementAccesses p,
      b ∈ (MemberCtx.body prm src f x).view.accesses := fun b hb =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, at_, hb⟩)
  cases stmt : (MemberCtx.body prm src f x).stmt? p with
  | none =>
    refine absurd rfl (each unresolvedWrite (among _ ?_)).1
    unfold MemberCtx.statementAccesses
    rw [stmt]
    exact List.mem_singleton.mpr rfl
  | some s =>
    have told := MemberCtx.bare_told (c := MemberCtx.body prm src f x) (r := x) rfl rfl p stmt a told
    have made : MemberCtx.Passes (MemberCtx.body prm src f x) p s ∨
        ∃ b ∈ (MemberCtx.body prm src f x).statementAccesses p, b.use.cell? = some 0 := by
      rcases at_place with none_ | ⟨q, place, root⟩
      · rcases told.1 none_ with pass | ⟨b, hb, none'⟩
        · exact .inl pass
        · exact absurd none' (each b (among b hb)).1
      · exact told.2 q place root
    rcases made with pass | ⟨b, hb, cell⟩
    · exact ⟨s, rfl, .inr (.inr pass)⟩
    · obtain ⟨_, acc, calls⟩ := each b (among b hb)
      obtain ⟨s', stmt', made⟩ := (MemberCtx.body prm src f x).statementAccesses_accumulates hb cell
        (acc (by rw [cell]; exact Option.some_ne_none 0))
      cases stmt.symm.trans stmt'
      rcases made with of | ⟨h, z, is⟩ | ⟨_, inside, _⟩
      · exact ⟨s, rfl, .inl of⟩
      · exact ⟨s, rfl, .inr (.inl ⟨b, hb, h, z, is, calls _ _ _ is⟩)⟩
      · have inside : _ ∈ ([] : List InnerSite) := inside
        cases inside

/-! ## The steps under a call that touch the cell -/

/-- What the places of the statement begun `b` of activation `a` of function `f`
stand for, where the parameter `x` leads to the place `cell`: one that is no part
of that parameter stands for no place that overlaps the cell, and no word that a
place is found through is of the cell, which holds an integer or a `Bool`. Of a
binding the activation holds it is true, since the cell lies outside the
activation; of another reference parameter it is OWN-7's to say at the call. Owed
by #762 for the bindings and the words, and by #814 for the other parameters. -/
structure CalleeApart (c : SiteCode) (f : SourceFn) (b : Begun) (y : StrandId) (a : ActId) (x : String)
    (cell : Place) : Prop where
  other : ∀ u ∈ (MemberCtx.of c.base.params c.base.source f [] (.statement [] [])).accesses, u.own = false →
    ∀ q z, u.place = some q → q.place.root ≠ .refParam x → b.stands y a q = some z → z.overlaps cell = false
  words : ∀ u ∈ (MemberCtx.of c.base.params c.base.source f [] (.statement [] [])).accesses, u.own = false →
    ∀ q w, u.place = some q → (b.reading y a).words 0 q w → w.overlaps cell = false

/-- Where each access of a step under a call is told of the statement the function
executes, one that touches the cell its parameter leads to is of a statement that
accumulates the cell or keeps its value in a temporary, or makes a call that writes
it or is given it. An access of the activation's own storage, or of a place its
results go to, touches no cell. -/
theorem calleeCode_touchesAccumulate {c : SiteCode} {J : Judges SitePlace}
    (body : J.body = bodyUses c.base.params c.base.source) {g x : String} (accepts : J.Accepts g x) {f : SourceFn}
    (fn : c.base.source.fn? g = some f) {m : Machine SourcePt} {y : StrandId} {h : Frame SourcePt}
    {now : Option Begun} {a : Access} (covered : CalleeAccessCovered c m y h now a)
    (runs : ∀ b, now = some b → b.point.fn = g) {cell : Place}
    (apart : ∀ b, now = some b → CalleeApart c f b y h.act x cell)
    (target : c.AccumulationTarget cell)
    (outside : h.act.holds cell.root = false) (dests : ∀ d ∈ h.dests, (m.standsFor d).overlaps cell = false)
    (touch : (m.standsFor a.place).overlaps cell = true) :
    ∃ b p s, now = some b ∧ (MemberCtx.body c.base.params c.base.source f x).stmt? p = some s ∧
      ((c.launching? b.point = none ∧ p = b.point.pos) ∨
        ∃ s', c.launching? b.point = some s' ∧ s'.regions.any (·.isPrefixOf p) = true) ∧
      ((∃ w ∈ (MemberCtx.body c.base.params c.base.source f x).accumulates p s, w.cell = 0) ∨
        (∃ u ∈ (MemberCtx.body c.base.params c.base.source f x).statementAccesses p, ∃ k z,
          u.use = .callWrite 0 k z ∧ J.Accepts k z) ∨
          MemberCtx.Passes (MemberCtx.body c.base.params c.base.source f x) p s) := by
  have root : (m.standsFor a.place).root = cell.root := by
    simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at touch
    rcases touch with h | h
    · exact h.1.symm
    · exact h.1
  rcases covered with own | external
  · rw [root, outside] at own
    cases own
  rcases external.listed (root.symm ▸ target.mutable_root) with
    ⟨d, among, covers⟩ | ⟨b, k, at_, ctx, u, told, notOwn, _, place⟩
  · have no := dests d among
    rw [Place.covers_overlaps covers touch] at no
    cases no
  · have named := runs b at_
    have isCtx : k = MemberCtx.of c.base.params c.base.source f [] (.statement [] []) := by
      unfold SiteCode.calleeCtx? at ctx
      rw [named, fn] at ctx
      exact (Option.some.inj ctx).symm
    subst isCtx
    obtain ⟨p, position, told', where_⟩ := SiteCode.tells_accesses told
    have among : u ∈ (MemberCtx.of c.base.params c.base.source f [] (.statement [] [])).accesses :=
      List.mem_flatMap.mpr ⟨p, position, told'⟩
    rcases place with none_ | ⟨q, z, some_, stands, covers⟩ | ⟨_, q, w, some_, word, covers, _⟩
    · obtain ⟨s, stmt, made⟩ := body_statement body accepts fn position told' (.inl none_)
      exact ⟨b, p, s, at_, stmt, where_, made⟩
    · by_cases param : q.place.root = .refParam x
      · obtain ⟨s, stmt, made⟩ := body_statement body accepts fn position told' (.inr ⟨q, some_, param⟩)
        exact ⟨b, p, s, at_, stmt, where_, made⟩
      · have no := (apart b at_).other u among notOwn q z some_ param stands
        rw [Place.covers_overlaps covers touch] at no
        cases no
    · have no := (apart b at_).words u among notOwn q w some_ word
      rw [Place.covers_overlaps covers touch] at no
      cases no

#print axioms calleeCode_touchesAccumulate

end Kernel
