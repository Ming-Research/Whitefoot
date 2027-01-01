module

public import Whitefoot.DescribeProof.RootTypes.Stmt

/-!
# The rows that hold a part move's values, and those of a result list (#2031)

A part move's first row makes a slot of each value it holds, of the type of
the atom it takes the value from (`parts_wanted`), and its second leaves them.
A stage of a result list is one such row, or evaluates one value of the list
(`listEdges_row`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open _root_.Kernel.DescribeProof.Formed (Rootless rootless_append rootless_nil rootless_one Plain atom_rootless
  expr_rootless)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {m : PartMove} {pos : SPos} {pt : SourcePt}
  {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty} {phase : Nat} {st : State σ}
  {C W : String → σ.Ty → Prop} {p : Prop} {gone : List String} {acts : List (Act σ)}

/-! ## What a row reads -/

/-- The part move of a row that holds no value. -/
def noMove : PartMove := { ended := [], held := [], stmt := .node "" [] }

/-- What a row reads the names of a statement by. -/
def scopeReads (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pos : SPos) : ActReads σ :=
  { names := scopeAt f pos, referent := referentAt f pos, place := selectedReferent (prm.storage src) f pos, litTy := sp.litTy,
    exprTy := sp.exprTy f pos, measure := measured? prm src, key := prm.key src, storage := prm.storage src,
    fixed := knownReference f }

/-- Restore expressions with the local rewrite, looking up the saved
operands by the storage keys of this item. -/
def savedReads (m : PartMove) (pos : SPos) (index : Option Nat) (rd : ActReads σ) : ActReads σ :=
  { rd with names := m.savedNames pos index ++ rd.names, exprTy := fun e => rd.exprTy (m.written e) }

/-- What a second row reads them by: the held values first. -/
def heldReads (m : PartMove) (pos : SPos) (rd : ActReads σ) : ActReads σ :=
  { rd with names := m.names pos ++ rd.names, exprTy := fun e => rd.exprTy (m.written e) }

theorem scope_walks : WalkReads prm sp src f pos noMove (scopeReads prm sp src f pos) where
  names _ := rfl
  exprs e := by
    rw [written_none (m := noMove) rfl e]
    rfl
  lits := rfl
  measure := rfl
  atoms := HeldAtoms.nil
  same _ a h := by
    have h : (none : Option Tree) = some a := h
    cases h

theorem second_walks (H : HeldRead prm sp src f pos m) :
    WalkReads prm sp src f pos m (heldReads m pos (scopeReads prm sp src f pos)) :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, H.atoms, H.same⟩

section Rows

variable (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
  (map : MapRead prm sp src f rootTy pageTy) (here : pos ∈ fnPositions f)
include reads hf map here

theorem scope_rooted (w : WF st) (typed : Typed (Want prm sp src f pos phase) st) :
    Rooted (scopeReads prm sp src f pos) (nameTy sp f pos noMove rootTy) st :=
  rooted_names (words reads hf) here (roots_typed reads hf map.toMapGiven w typed)
    { atoms := HeldAtoms.nil
      typed := fun x h => by
        have h : x ∈ ([] : List (String × Tree)) := h
        cases h
      same := fun _ a h => by
        have h : (none : Option Tree) = some a := h
        cases h } (.inr rfl) (fun _ => rfl) rfl

theorem second_rooted (w : WF st) (typed : Typed (Want prm sp src f pos phase) st)
    (hm : m ∈ heldMoves prm src f pos phase) (H : HeldRead prm sp src f pos m) :
    Rooted (heldReads m pos (scopeReads prm sp src f pos)) (nameTy sp f pos m rootTy) st :=
  rooted_names (words reads hf) here (roots_typed reads hf map.toMapGiven w typed) H (.inl hm) (fun _ => rfl) rfl

include laws

/-- The first row of a part move gives each slot the type of the atom whose
value it holds. -/
theorem parts_wanted {index : Option Nat} (key : saveIndex prm src f pos phase = index)
    (hm : m ∈ slotsAt prm src f pos phase) {fuel : Nat} {nm : String → String}
    (h : partMoveActs (scopeReads prm sp src f pos) fuel pos (m.saved index) nm = some acts) (w : WF st)
    (typed : Typed (Want prm sp src f pos phase) st) (formed : st.actsFormed acts = true) :
    AllWanted (Want prm sp src f pos phase) st acts := by
  have held := slots_held hm
  obtain ⟨s0, hs⟩ : ∃ s0, stmtAt f.body pos = some s0 := by
    cases h : stmtAt f.body pos with
    | some s0 => exact ⟨s0, rfl⟩
    | none =>
      unfold heldMoves at held
      rw [h] at held
      cases held
  have all := held_reads (body_derived reads hf) hs held
  have parts : MovesParts σ prm src f pos m := by
    intro x hx
    obtain ⟨y, hy, same⟩ := PartMove.saved_mem index hx
    have result := acts_parts (prm := prm) (src := src) (f := f) (pos := pos) rfl (fun _ => rfl) h y hy
    rw [same] at result
    exact result
  unfold partMoveActs at h
  obtain ⟨holds, made, h⟩ := Option.bind_eq_some_iff.1 h
  have each : ∀ l ∈ holds, ∃ x ∈ (m.saved index).held, ∃ name as v ver, l = as ++ [Act.declare x.1 (binderName x.1 pos) v ver] ∧
      atomActs (scopeReads prm sp src f pos) name fuel (heldAtom x.2) = some (as, v) :=
    Formed.gives_mapM _ (fun ⟨x, a⟩ hx l h => by
      dsimp only at h
      obtain ⟨_, h⟩ := guarded h
      obtain ⟨⟨as, v⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact ⟨(x, a), hx, _, as, v, _, rfl, made⟩) holds made
  have h : some (holds.flatten ++ m.ended.map fun r => Act.write r [] .consumed (nm s!"{r} ended")) = some acts := h
  cases h
  refine AllWanted.append.2 ⟨flatten_wanted laws (Typed (Want prm sp src f pos phase)) holds st w typed
    (formed_append formed).1 fun l hl t wt tt ft => ?_, silent_wanted (rootless_silent (list_rootless fun _ => rfl))⟩
  obtain ⟨x, hx, name, as, v, ver, rfl, made⟩ := each l hl
  obtain ⟨f1, _⟩ := formed_append ft
  suffices one : AllWanted (Want prm sp src f pos phase) t (as ++ [Act.declare x.1 (binderName x.1 pos) v ver]) from
    ⟨one, Typed.applyAll laws wt ft one tt⟩
  refine AllWanted.append.2 ⟨silent_wanted (rootless_silent (atom_rootless made)), fun r ty g => ?_, trivial⟩
  obtain ⟨rfl, val⟩ := g
  obtain ⟨z, hz, eq⟩ : ∃ z ∈ m.held, x = (saveKey index z.1, z.2) := by
    cases index with
    | none => exact ⟨x, hx, rfl⟩
    | some i =>
      simp only [PartMove.saved] at hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      exact ⟨z, hz, rfl⟩
  subst x
  have slot := saved_slot (held_numbered reads hf held) hz index pos
  refine ⟨fun b => absurd b (slot_no_binding reads hf slot), fun b _ e => absurd e (slot_no_referent slot),
    fun no => absurd slot no, fun _ => ⟨m, hm, z, hz, by rw [key], fun mem => ?_, parts⟩⟩
  obtain ⟨ks, atom⟩ : ∃ ks, heldAtom z.2 = .node "atom" ks := by
    obtain ⟨ks, e⟩ := (all z hz).2.1
    unfold heldAtom
    rw [e]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨ks, rfl⟩
  have atomTyped : AtomTyped (scopeReads prm sp src f pos) (nameTy sp f pos noMove rootTy) (heldAtom z.2) := by
    rw [atom]
    exact atom_typed reads laws hf map scope_walks.types (by rw [written_none (m := noMove) rfl, ← atom]; exact mem)
  obtain ⟨u, hu, read⟩ := atom_value laws made wt f1 (scope_rooted reads hf map here wt tt) atomTyped
  have val : valueTy (t.applyAll as) v = some ty := val
  cases hu.symm.trans val
  exact read

end Rows

/-! ## The acts of a row -/

/-- Acts that give roots types `C` allows, and then leave each root in
`gone`. -/
def Leaving (p : Prop) (C : String → σ.Ty → Prop) (gone : List String) (s : State σ) (acts : List (Act σ)) : Prop :=
  ∃ core rest, acts = core ++ leaving rest ∧ (p → Plain core) ∧ (s.actsFormed core = true → AllWanted C s core) ∧
    ∀ r ∈ gone, r ∈ rest

theorem Good.leaving (h : Good p C st acts) (sub : ∀ r ty, C r ty → W r ty) (gone : List String) :
    Leaving p W gone st (acts ++ gone.map Act.leave) := by
  obtain ⟨core, rest, rfl, plain, all⟩ := h
  refine ⟨core, rest ++ gone, ?_, plain, fun hf => (all hf).mono sub, fun r hr => List.mem_append_right _ hr⟩
  unfold RootTypes.leaving
  rw [List.map_append, List.append_assoc]

theorem Good.leavingNone (h : Good p C st acts) (sub : ∀ r ty, C r ty → W r ty) : Leaving p W [] st acts := by
  have := h.leaving sub []
  rwa [List.map_nil, List.append_nil] at this

theorem Leaving.more (h : Leaving p C gone st acts) (l : List String) : Leaving p C gone st (acts ++ l.map Act.leave) := by
  obtain ⟨core, rest, rfl, plain, all, off⟩ := h
  refine ⟨core, rest ++ l, ?_, plain, all, fun r hr => List.mem_append_left _ (off r hr)⟩
  unfold RootTypes.leaving
  rw [List.map_append, List.append_assoc]

theorem Leaving.wanted (h : Leaving p C gone st acts) (hf : st.actsFormed acts = true) : AllWanted C st acts := by
  obtain ⟨core, rest, rfl, _, all, _⟩ := h
  exact AllWanted.append.2 ⟨all (formed_append hf).1, leaving_wanted rest _⟩

/-- An edge of a point whose row leaves the roots in `gone`. -/
structure RowGood (C : String → σ.Ty → Prop) (gone : List String) (s : State σ) (e : SymEdge σ) : Prop where
  acts : e.call = none → Leaving (e.passed ≠ []) C gone s e.acts
  before : ∀ c, e.call = some c → AllWanted C s e.acts
  after : ∀ c, e.call = some c → s.actsFormed e.acts = true → c.info.formedIn (s.applyAll e.acts) = true →
    Leaving (e.passed ≠ []) C gone (callContinuation σ (s.applyAll e.acts) c.info) c.after
  exit : e.exit.isSome = true → ∀ c, e.call = some c → ∀ t, AllWanted C t c.after
  start : ∀ x, e.start = some x → AllWanted C s x.1

theorem EdgeGood.row {e : SymEdge σ} (h : EdgeGood C st e) (sub : ∀ r ty, C r ty → W r ty) : RowGood W [] st e :=
  ⟨fun e => (h.acts e).leavingNone sub, fun c e => (h.before c e).mono sub,
    fun c e h1 h2 => (h.after c e h1 h2).leavingNone sub, fun e c e' t => (h.exit e c e' t).mono sub,
    fun x e => (h.start x e).mono sub⟩

/-- Leaving fewer roots is asking less of an edge. -/
theorem RowGood.fewer {gone : List String} {e : SymEdge σ} (h : RowGood W gone st e) (wait : Bool) :
    RowGood W (if wait then [] else gone) st e := by
  cases wait with
  | false => exact h
  | true =>
    have less : ∀ {p : Prop} {s : State σ} {acts : List (Act σ)}, Leaving p W gone s acts → Leaving p W [] s acts :=
      fun ⟨core, rest, e, plain, all, _⟩ => ⟨core, rest, e, plain, all, fun _ h => absurd h List.not_mem_nil⟩
    exact ⟨fun e => less (h.acts e), h.before, fun c e h1 h2 => less (h.after c e h1 h2), h.exit, h.start⟩

/-- An edge of the second row of a part move, from `from_`: the slots `names`
leave on it, but on an edge to where a transfer waits for a join. -/
abbrev secondEdge (names : List (String × String)) (from_ : SourcePt) (e : SymEdge σ) : SymEdge σ :=
  match e.call with
  | some c => { e with src := from_, call := some { c with after := c.after ++ (names.map fun (_, r) => .leave r : List (Act σ)) } }
  | none => { e with src := from_, acts := e.acts ++
      ((if e.dst.phase == 16 then [] else names).map fun (_, r) => .leave r : List (Act σ)) }

theorem EdgeGood.second {e : SymEdge σ} (h : EdgeGood C st e) (sub : ∀ r ty, C r ty → W r ty)
    (names : List (String × String)) (from_ : SourcePt) :
    RowGood W (if (secondEdge names from_ e).dst.phase == 16 then [] else names.map (·.2)) st
      (secondEdge names from_ e) := by
  unfold secondEdge
  cases called : e.call with
  | none =>
    have acts := (h.acts called).leaving sub (names.map (·.2))
    rw [List.map_map] at acts
    dsimp only
    by_cases wait : (e.dst.phase == 16) = true
    · rw [ite_eq_left wait, ite_eq_left wait]
      exact ⟨fun _ => (h.acts called).leaving sub [], fun _ e' => (nomatch e'), fun _ e' => (nomatch e'),
        fun _ _ e' => (nomatch e'), fun x e' => (h.start x e').mono sub⟩
    · rw [ite_eq_right wait, ite_eq_right wait]
      exact ⟨fun _ => acts, fun _ e' => (nomatch e'), fun _ e' => (nomatch e'),
        fun _ _ e' => (nomatch e'), fun x e' => (h.start x e').mono sub⟩
  | some c =>
    dsimp only
    refine RowGood.fewer ?_ _
    refine ⟨fun e' => (nomatch e'), fun _ _ => (h.before c called).mono sub, fun c' e' h1 h2 => ?_, fun e' c' e2 t => ?_,
      fun x e' => (h.start x e').mono sub⟩
    · cases e'
      have acts := (h.after c called h1 h2).leaving sub (names.map (·.2))
      rw [List.map_map] at acts
      exact acts
    · cases e2
      refine AllWanted.append.2 ⟨(h.exit e' c called t).mono sub, ?_⟩
      have acts := leaving_wanted (want := W) (names.map (·.2)) (t.applyAll c.after)
      unfold RootTypes.leaving at acts
      rw [List.map_map] at acts
      exact acts

theorem made_row {established : List String} {k : Nat} {q : Option Arrival} {owns : List (String × String)}
    (h : Leaving False C gone st acts) (no : ¬Passes q) :
    ∀ e ∈ mkEdge f pt established k q acts none owns, RowGood C gone st e := by
  intro e he
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, at_, rfl⟩ := List.mem_map.1 he
  obtain ⟨a, found, goes⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 at_)
  obtain ⟨core, rest, e, _, all, off⟩ := h.more (leavingRootsBy posInfo f pt.pos pt.phase pos phase established)
  exact ⟨fun _ => ⟨core, rest, e, fun ne => absurd ⟨a, found, through_passes goes ne⟩ no, all, off⟩,
    fun _ e => (nomatch e), fun _ e => (nomatch e), fun e => (nomatch e), fun _ e => (nomatch e)⟩

/-- An edge that makes a call leaves them after it. -/
theorem called_row {established : List String} {k : Nat} {q : Option Arrival} {owns : List (String × String)}
    {info : CallInfo σ} {after : List (Act σ)} {applies : Option String}
    (quiet : Rootless acts) (h : ∀ t, Leaving False C gone t after) (no : ¬Passes q) :
    ∀ e ∈ mkEdge f pt established k q acts (some { info, after, applies }) owns, RowGood C gone st e := by
  intro e he
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, at_, rfl⟩ := List.mem_map.1 he
  obtain ⟨a, found, goes⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 at_)
  refine ⟨fun e => (nomatch e), fun _ _ => silent_wanted (rootless_silent quiet), fun c e _ _ => ?_,
    fun e => (nomatch e), fun _ e => (nomatch e)⟩
  have e : some _ = some c := e
  cases e
  obtain ⟨core, rest, e, _, all, off⟩ := (h (callContinuation σ (st.applyAll acts) info)).more
    (leavingRootsBy posInfo f pt.pos pt.phase pos phase established)
  exact ⟨core, rest, e, fun ne => absurd ⟨a, found, through_passes goes ne⟩ no, all, off⟩

/-! ## A stage of a result list -/

variable {s0 : Tree} {es : List Tree} {i : Nat} {second : Bool}

theorem stage_held (hs : stmtAt f.body pos = some s0)
    (stage : listStage? prm src f.name s0.stmt phase = some (es, i, second)) :
    heldMoves prm src f pos phase =
      (es[i]?.bind fun e => partMove? (scopeAt f pos) (.node "return_stmt" [e])).toList := by
  unfold heldMoves
  rw [hs]
  dsimp only
  rw [stage]
  rfl

theorem stage_leaving (hs : stmtAt f.body pos = some s0)
    (stage : listStage? prm src f.name s0.stmt phase = some (es, i, second)) :
    leavingSlots prm src f pos phase = second := by
  have ne : (phase == afterPartMove) = false := by
    rw [beq_eq_false_iff_ne]
    unfold afterPartMove
    rcases (stage_return stage).2.1 with e | e <;> omega
  unfold leavingSlots
  rw [hs, Option.bind_some, stage, ne] <;> rfl

theorem stage_slots (hs : stmtAt f.body pos = some s0)
    (stage : listStage? prm src f.name s0.stmt phase = some (es, i, second)) :
    slotsAt prm src f pos phase = heldMoves prm src f pos phase := by
  unfold slotsAt hasSlots
  rw [hs, Option.bind_some, stage]
  simp

theorem gone_of {m : PartMove} (held : heldMoves prm src f pos phase = [m]) (leaves : leavingSlots prm src f pos phase = true) :
    goneAt prm src f pos phase = ((m.saved (saveIndex prm src f pos phase)).names pos).map (·.2) := by
  unfold goneAt
  rw [leaves, held, ite_eq_left rfl]
  simp

theorem gone_nil (h : heldMoves prm src f pos phase = [] ∨ leavingSlots prm src f pos phase = false) :
    goneAt prm src f pos phase = [] := by
  unfold goneAt
  rcases h with h | h
  · rw [h]
    split <;> rfl
  · rw [h, ite_eq_right (by decide)]

theorem listEdges_row (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) (here : pt.pos ∈ fnPositions f)
    (hs : stmtAt f.body pt.pos = some s0)
    (stage : listStage? prm src f.name s0.stmt pt.phase = some (es, i, second)) (w : WF st)
    (typed : Typed (Want prm sp src f pt.pos pt.phase) st) (fuel : Nat) :
    ∀ e ∈ listEdges prm sp src f pt (scopeReads prm sp src f pt.pos) fuel es i second,
      RowGood (Want prm sp src f pt.pos pt.phase) (goneAt prm src f pt.pos pt.phase) st e := by
  have held := stage_held hs stage
  have leaves := stage_leaving hs stage
  have slots := stage_slots hs stage
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e gone leaves, leaves = gone.map Act.leave → ∀ x ∈ value rd e leaves,
      RowGood (Want prm sp src f pt.pos pt.phase) gone st x := by
    intro rd e gone leaves same
    subst same
    have quiet : ∀ acts owns, Rootless acts → ∀ x ∈ mkEdge f pt [] 0
        (some ((pt.pos, afterListed es.length i), [])) (acts ++ gone.map Act.leave) none owns,
        RowGood (Want prm sp src f pt.pos pt.phase) gone st x := fun acts owns h =>
      made_row ((good_rootless (C := Want prm sp src f pt.pos pt.phase) h).leaving (fun _ _ h => h) gone) no_passes
    simp only [value]
    split
    · split
      · next made =>
        exact called_row (info_rootless (fun _ _ ⟨_, _⟩ e => atom_rootless e) made)
          (fun _ => (good_rootless (C := Want prm sp src f pt.pos pt.phase) rootless_nil).leaving (fun _ _ h => h) gone)
          no_passes
      · intro x hx
        cases hx
    · split
      · next made _ =>
        intro x hx
        obtain ⟨x0, h0, rfl⟩ := List.mem_map.1 hx
        have g := quiet _ _ (rootless_append (atom_rootless made) (rootless_one rfl)) x0 h0
        exact ⟨g.acts, g.before, g.after, g.exit, g.start⟩
      · intro x hx
        cases hx
    · intro x hx
      cases hx
    · split
      · next made => exact quiet _ _ (expr_rootless made)
      · intro x hx
        cases hx
  clear_value value
  split
  · intro x hx
    cases hx
  · next e he =>
    rw [he, Option.bind_some] at held
    dsimp only [listedItem, ListedItem.resume]
    split
    · next none_ =>
      have none_ : partMove? (scopeAt f pt.pos) (.node "return_stmt" [e]) = none := none_
      rw [none_] at held
      rw [gone_nil (.inl held)]
      exact hValue _ _ [] _ rfl
    · next m moves =>
      have moves : partMove? (scopeAt f pt.pos) (.node "return_stmt" [e]) = some m := moves
      rw [moves] at held
      have held : heldMoves prm src f pt.pos pt.phase = [m] := held
      split
      · next two =>
        rw [gone_of held (leaves.trans two), save_index hs stage]
        exact hValue _ _ _ _ (by
          simp only [Option.map_some, ListedItem.names, PartMove.names, PartMove.saved, List.map_map]
          <;> rfl)
      · next one =>
        rw [gone_nil (.inr (leaves.trans (Bool.eq_false_iff.2 one)))]
        split
        · next acts _ made =>
          refine made_row ⟨acts, [], ?_, fun h => h.elim, fun hf' => ?_, fun _ h => (by cases h)⟩ no_passes
          · unfold leaving
            rw [List.map_nil, List.append_nil]
          · exact parts_wanted reads laws hf map here (m := m) (index := some i)
              (save_index hs stage) (by rw [slots, held]; exact List.mem_cons_self) made w typed hf'
        · intro x hx
          cases hx

end Kernel.DescribeProof.RootTypes
