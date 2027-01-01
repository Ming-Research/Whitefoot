module

public import Whitefoot.DescribeProof.RootTypes.Arrive
public import Whitefoot.DescribeProof.RootTypes.Placed
public import Whitefoot.DescribeProof.RootTypes.Referents
public import Whitefoot.DescribeProof.RootTypes.Restored
public import Whitefoot.DescribeProof.RootTypes.Roots

/-!
# The types a point wants of the roots (#2031)

`Want` says what `RootsTyped` asks of the type a root has at a point, root by
root: a binding's is the source's, its referent's the one it refers to, and
the slot of a held value has the type of the atom the first row evaluated. A
slot is there only at the points of the statement that holds it
(`slotsAt`), and every other root is wanted alike everywhere (`Clean`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend
open _root_.Kernel.DescribeProof.Formed

/-! ## The expressions a row evaluates -/

theorem expr_fit {c : Tree} (range : c.prod ≠ "range_tail") (base : c.prod ≠ "pbase") (h : Each Fit c) :
    Each Fit (.node "expr" [c]) := by
  refine Each.node ⟨fun e => ?_, fun e => ?_, fun e => absurd e (by decide)⟩ fun k hk => ?_
  · have e : (c.prod == "range_tail" || false) = true := e
    rw [Bool.or_false] at e
    exact absurd (eq_of_beq e) range
  · have e : (c.prod == "pbase" || false) = true := e
    rw [Bool.or_false] at e
    exact absurd (eq_of_beq e) base
  · rw [List.mem_singleton.1 hk]
    exact h

theorem move_fit {k : Tree} (is : k.prod = "place") (h : Each Fit k) :
    Each Fit (.node "atom" [wordLeaf "move", k]) := by
  refine Each.node ⟨fun e => ?_, fun e => ?_, fun e => absurd e (by decide)⟩ fun x hx => ?_
  · have e : (("" : String) == "range_tail" || (k.prod == "range_tail" || false)) = true := e
    rw [is] at e
    exact absurd e (by decide)
  · have e : (("" : String) == "pbase" || (k.prod == "pbase" || false)) = true := e
    rw [is] at e
    exact absurd e (by decide)
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact Each.leaf (show "move".toList.head? ≠ some '#' by decide)
    · rw [List.mem_singleton.1 hx]
      exact h

/-- Where an expression a row evaluates is written. -/
theorem row_place {s e : Tree} (R : Root s) (he : e ∈ rowExprs s) :
    (e.prod = "expr" ∧ ∃ k, (k = s ∨ k ∈ s.kids) ∧ e ∈ k.kids) ∨
      (∃ c ∈ s.kids, c.prod = "call" ∧ e = .node "expr" [c]) ∨
      ∃ k ∈ s.kids, k.prod = "place" ∧ e = .node "expr" [.node "atom" [wordLeaf "move", k]] := by
  have found : ∀ {k : Tree}, (k = s ∨ k ∈ s.kids) → k.kids.find? (·.prod == "expr") = some e →
      (e.prod = "expr" ∧ ∃ k, (k = s ∨ k ∈ s.kids) ∧ e ∈ k.kids) := fun hk h =>
    ⟨eq_of_beq (by have is := List.find?_some h; exact is), _, hk, List.mem_of_find?_eq_some h⟩
  unfold rowExprs at he
  split at he
  · obtain ⟨hk, h⟩ := List.mem_filter.1 he
    exact .inl ⟨eq_of_beq h, s, .inl rfl, hk⟩
  · exact .inl (found (.inl rfl) (Option.mem_toList.1 he))
  · exact .inl (found (.inl rfl) (Option.mem_toList.1 he))
  · exact .inl (found (.inl rfl) (Option.mem_toList.1 he))
  · exact .inl (found (.inl rfl) (Option.mem_toList.1 he))
  · exact .inl (found (.inl rfl) (Option.mem_toList.1 he))
  · next is =>
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 he)
    obtain ⟨ks, rfl⟩ := node_of is (by decide)
    cases ks with
    | nil => cases hc
    | cons c' l =>
      cases hc
      exact .inr (.inl ⟨_, List.mem_cons_self, stmt_call R.derived.self, rfl⟩)
  · obtain ⟨k, hk, h⟩ := List.exists_of_findSome?_eq_some (Option.mem_toList.1 he)
    split at h
    · next call =>
      cases h
      exact .inr (.inl ⟨k, hk, eq_of_beq call, rfl⟩)
    · split at h
      · exact .inl (found (.inr hk) h)
      · split at h
        · next moves =>
          cases h
          exact .inr (.inr ⟨k, hk, eq_of_beq (Bool.and_eq_true_iff.1 moves).1, rfl⟩)
        · cases h
  · cases he

theorem row_written {s : Tree} (R : Root s) {e : Tree} (he : e ∈ rowExprs s) : Written e := by
  have fits : Each Fit s := R.derived.imp fun _ h => h.fit
  have place := row_place R he
  have prod : e.prod = "expr" := by
    rcases place with ⟨is, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact is
    · rfl
    · rfl
  have fit : Each Fit e := by
    rcases place with ⟨_, k, rfl | hk, inner⟩ | ⟨c, hc, is, rfl⟩ | ⟨k, hk, is, rfl⟩
    · exact fits.kid inner
    · exact (fits.kid hk).kid inner
    · exact expr_fit (by rw [is]; decide) (by rw [is]; decide) (fits.kid hc)
    · exact expr_fit (show "atom" ≠ "range_tail" by decide) (show "atom" ≠ "pbase" by decide) (move_fit is (fits.kid hk))
  rcases row_sourced R he with S | ⟨w, k, _, _, _, rfl⟩
  · refine ⟨prod, fit, fun ck hk => ?_, fun a ha => (operands_own R S a ha).2⟩
    exact (S.own (.node "call" ck) (by rw [hk]; exact List.mem_cons_self) (show "call" ∈ exprNames by decide)).derived R
  · refine ⟨prod, fit, fun ck hk => ?_, fun a ha => ?_⟩
    · have hk : [Tree.node "atom" [.leaf w, k]] = [.node "call" ck] := hk
      have e := congrArg Tree.prod (List.cons.inj hk).1
      exact absurd (show "atom" = "call" from e) (by decide)
    · have ha : a ∈ [Tree.node "atom" [.leaf w, k]] := ha
      rw [List.mem_singleton.1 ha] <;> rfl

/-! ## The values a statement holds -/

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pos : SPos}

theorem stage_exprs {c : String} {s : Tree} {ph : Nat} {x : List Tree × Nat × Bool}
    (h : listStage? prm src c s ph = some x) : x.1 = s.kids.filter (·.prod == "expr") := by
  rw [listStage_eq] at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h
       rfl)
    | cases h

theorem held_numbered (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {phase : Nat} {m : PartMove}
    (hm : m ∈ heldMoves prm src f pos phase) : Numbered m.held := by
  unfold heldMoves at hm
  split at hm
  · cases hm
  · next s0 hs =>
    have R := root_of (stmt_derived reads hf hs)
    split at hm
    · next es i _ stage =>
      obtain ⟨e, he, moves⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hm)
      have mem := List.mem_of_getElem? he
      have list := stage_exprs stage
      dsimp only at list
      rw [list] at mem
      refine (partMove_restored moves fun e' he' => ?_).1
      have he' : e' ∈ [e].filter (·.prod == "expr") := he'
      rw [List.mem_singleton.1 (List.mem_filter.1 he').1]
      refine row_written R ?_
      unfold rowExprs
      rw [(stage_return stage).1]
      exact mem
    · exact (partMove_restored (statementMove_some (Option.mem_toList.1 hm)) fun e he => row_written R he).1

theorem held_one {phase : Nat} {m m' : PartMove} (h : m ∈ heldMoves prm src f pos phase)
    (h' : m' ∈ heldMoves prm src f pos phase) : m = m' := by
  have shape : ∃ o : Option PartMove, heldMoves prm src f pos phase = o.toList := by
    unfold heldMoves
    split
    · exact ⟨none, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  obtain ⟨o, shape⟩ := shape
  rw [shape] at h h'
  have h := Option.mem_toList.1 h
  have h' := Option.mem_toList.1 h'
  exact Option.some.inj (h.symm.trans h')

/-- Whether a state at a phase may have the slots of a statement's held
values: where its first row makes them, at its second, and where a transfer
waits for a join. -/
def hasSlots (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (phase : Nat) : Bool :=
  phase == 0 || phase == 16 || leavingSlots prm src f pos phase ||
    ((stmtAt f.body pos).bind fun s => listStage? prm src f.name s.stmt phase).isSome

/-- The part moves whose slots a state at a phase may have. -/
def slotsAt (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (phase : Nat) : List PartMove :=
  if hasSlots prm src f pos phase = true then heldMoves prm src f pos phase else []

theorem save_index {s : Tree} {phase : Nat} {stage : Option (List Tree × Nat × Bool)}
    (hs : stmtAt f.body pos = some s) (at_ : listStage? prm src f.name s.stmt phase = stage) :
    saveIndex prm src f pos phase = stage.map (·.2.1) := by
  rw [saveIndex, hs, Option.bind_some, at_]

theorem saved_slot {m : PartMove} (number : Numbered m.held) {x : String × Tree} (hx : x ∈ m.held)
    (index : Option Nat) (p : SPos) : Slot (binderName (saveKey index x.1) p) := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
  refine ⟨(i, index), p, ?_⟩
  rw [number i x hi]
  cases index <;> rfl

theorem local_not_listed (k j i : Nat) : s!"#held{k}" ≠ listedKey i s!"#held{j}" := by
  intro eq
  have mem : '@' ∈ (s!"#held{k}").toList := by
    rw [eq, listedKey, binder_chars]
    exact List.mem_append_right _ List.mem_cons_self
  rw [held_chars] at mem
  have digit : '@' ∈ (toString k).toList := by simpa using mem
  exact absurd (L3.digits_toList k '@' digit) (by decide)

theorem save_key_local {a b : Option Nat} {x y : String × Tree} {m : PartMove}
    (number : Numbered m.held) (hx : x ∈ m.held) (hy : y ∈ m.held)
    (eq : saveKey a x.1 = saveKey b y.1) : x.1 = y.1 := by
  cases a <;> cases b
  · exact eq
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
    rw [number i x hi, number j y hj] at eq
    exact absurd eq (local_not_listed i j _)
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
    rw [number i x hi, number j y hj] at eq
    exact absurd eq.symm (local_not_listed j i _)
  · simp only [saveKey, listedKey] at eq
    exact binder_name eq

/-- The slots that leave with the row at a phase. -/
def goneAt (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (phase : Nat) : List String :=
  if leavingSlots prm src f pos phase = true then (heldMoves prm src f pos phase).flatMap fun m => ((m.saved (saveIndex prm src f pos phase)).names pos).map (·.2)
  else []

/-- The slots that leave on an edge: those of the row at its source, but none
where a transfer waits for a join, whose own edge lets them leave. -/
def rowGone (prm : RowParams) (src : Source) (f : SourceFn) (e : SymEdge σ) (pos : SPos) (phase : Nat) : List String :=
  if e.dst.phase == 16 then []
  else if (saveIndex prm src f pos phase).isSome then [] else goneAt prm src f pos phase

def collectingAt (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (phase : Nat) : Bool :=
  phase == 17 && ((stmtAt f.body pos).bind fun s => listStage? prm src f.name s.stmt 0).isSome

def goneOn (prm : RowParams) (src : Source) (f : SourceFn) (e : SymEdge σ) (pos : SPos) (phase : Nat) : List String :=
  if collectingAt prm src f pos phase then listedEndsAt f pos else rowGone prm src f e pos phase

/-- What the roots that are no slot are: bindings, what the bindings refer to,
and the machine's own. -/
def Kinds (f : SourceFn) (r : String) : Prop := r ∈ bindingRoots f ∨ (∃ b ∈ bindingRoots f, r = referentName b) ∨ Machine r

theorem slots_held {phase : Nat} {m : PartMove} (h : m ∈ slotsAt prm src f pos phase) :
    m ∈ heldMoves prm src f pos phase := by
  unfold slotsAt at h
  split at h
  · exact h
  · cases h

variable {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}

/-- What every point wants of the type of a root that is no slot. -/
structure Clean (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (r : String) (ty : σ.Ty) :
    Prop where
  binding : r ∈ bindingRoots f → Fixed prm sp src f r ty
  referent : ∀ b ∈ bindingRoots f, r = referentName b → ∃ t, Fixed prm sp src f b t ∧ σ.referent t = some ty
  kind : Kinds f r
  slot : ¬Slot r

/-- The current rewrite, including the saving row itself. -/
def Current (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pos : SPos) (phase : Nat)
    (r : String) (ty : σ.Ty) : Prop :=
  ∃ m ∈ slotsAt prm src f pos phase, ∃ x ∈ m.held, r = binderName (saveKey (saveIndex prm src f pos phase) x.1) pos ∧
    ((pos, atomExpr (heldAtom x.2)) ∈ typedExprs f → operandTy sp f pos (heldAtom x.2) = some ty) ∧
    MovesParts σ prm src f pos m

/-- An earlier item keeps its own source move and type through collection.
The witness uses the original saving phase, without replaying earlier items. -/
def Earlier (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pos : SPos) (phase : Nat)
    (r : String) (ty : σ.Ty) : Prop :=
  ∃ j saved, saveIndex prm src f pos saved = some j ∧
    (phase = 17 ∨ ∃ i, saveIndex prm src f pos phase = some i ∧ j < i) ∧
    ∃ m ∈ heldMoves prm src f pos saved, ∃ x ∈ m.held, r = binderName (listedKey j x.1) pos ∧
      ((pos, atomExpr (heldAtom x.2)) ∈ typedExprs f → operandTy sp f pos (heldAtom x.2) = some ty) ∧
      MovesParts σ prm src f pos m

/-- What a point wants of the type of a root. A slot is of a move whose first
row has acts, so its parts are places that have types (`MovesParts`). -/
structure Want (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pos : SPos) (phase : Nat)
    (r : String) (ty : σ.Ty) : Prop where
  binding : r ∈ bindingRoots f → Fixed prm sp src f r ty
  referent : ∀ b ∈ bindingRoots f, r = referentName b → ∃ t, Fixed prm sp src f b t ∧ σ.referent t = some ty
  kind : ¬Slot r → Kinds f r
  slot : Slot r → Current prm sp src f pos phase r ty ∨ Earlier prm sp src f pos phase r ty

theorem Want.current {phase : Nat} {ty : σ.Ty} {index : Option Nat} {m : PartMove} {x : String × Tree}
    (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (number : Numbered m.held) (hx : x ∈ m.held)
    (idx : index = none ∨ index = saveIndex prm src f pos phase)
    (h : Want prm sp src f pos phase (binderName (saveKey index x.1) pos) ty) :
    Current prm sp src f pos phase (binderName (saveKey index x.1) pos) ty := by
  rcases h.slot (saved_slot number hx index pos) with cur | ⟨j, _, _, before, n, hn, y, hy, eq, _⟩
  · exact cur
  have key := binder_name eq
  cases index with
  | none =>
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
    obtain ⟨l, hl⟩ := List.getElem?_of_mem hy
    rw [number k x hk, held_numbered reads hf hn l y hl] at key
    exact absurd key (local_not_listed k l j)
  | some i =>
    change binderName x.1 [i] = binderName y.1 [j] at key
    have same : i = j := (List.cons.inj (binder_position key)).1
    have now := (idx.resolve_left (Option.some_ne_none _)).symm
    rcases before with rfl | ⟨k, at_, lt⟩
    · unfold saveIndex listStage? at now
      cases hs : stmtAt f.body pos with
      | none => simp [hs] at now
      | some s =>
        cases ht : stagedList? prm src f.name s.stmt <;> simp [hs, ht] at now
    · have := Option.some.inj (now.symm.trans at_)
      omega

theorem Clean.want {r : String} {ty : σ.Ty} (h : Clean prm sp src f r ty) (pos : SPos) (phase : Nat) :
    Want prm sp src f pos phase r ty := ⟨h.binding, h.referent, fun _ => h.kind, fun s => absurd s h.slot⟩

theorem want_left {phase : Nat} {r : String} {ty : σ.Ty} (h : Want prm sp src f pos phase r ty)
    (active : ¬Earlier prm sp src f pos phase r ty)
    (stays : r ∉ goneAt prm src f pos phase) : Clean prm sp src f r ty ∨
      leavingSlots prm src f pos phase = false ∧ slotsAt prm src f pos phase ≠ [] := by
  by_cases s : Slot r
  · obtain ⟨m, hm, x, hx, e, _⟩ := (h.slot s).resolve_right active
    refine .inr ⟨?_, fun none_ => by rw [none_] at hm; cases hm⟩
    cases leaves : leavingSlots prm src f pos phase with
    | false => rfl
    | true =>
      refine absurd ?_ stays
      unfold goneAt
      rw [ite_eq_left leaves]
      let index := saveIndex prm src f pos phase
      let y := saveKey index x.1
      refine List.mem_flatMap.2 ⟨m, slots_held hm, List.mem_map.2 ⟨(y, binderName y pos), ?_, e.symm⟩⟩
      refine List.mem_map.2 ⟨(y, x.2), ?_, rfl⟩
      change (saveKey index x.1, x.2) ∈ (m.saved index).held
      cases index with
      | none => exact hx
      | some i => exact List.mem_map.2 ⟨x, hx, rfl⟩
  · exact .inl ⟨h.binding, h.referent, h.kind s, s⟩

/-- Where every root has a type the point wants, the roots have the source's
types. -/
theorem roots_typed (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (map : MapGiven prm sp src f rootTy pageTy) {phase : Nat} {st : State σ} (w : WF st)
    (typed : Typed (Want prm sp src f pos phase) st) : RootsTyped prm sp src f rootTy pos phase st := by
  have at_ : ∀ {r ver : String}, st.rootVer r = some ver → ∃ ty, st.tyOf ver = some ty ∧
      Want prm sp src f pos phase r ty := fun hv => by
    obtain ⟨ty, ht⟩ := Writes.version_typed w hv
    exact ⟨ty, ht, typed _ ty (rootTyOf_some hv ht)⟩
  have bindings : ∀ b ∈ bindingRoots f, ∀ ver, st.rootVer b = some ver → st.tyOf ver = rootTy b := by
    intro b hb ver hv
    obtain ⟨ty, ht, want⟩ := at_ hv
    rw [ht, want.binding hb _ _ map]
  refine ⟨bindings, roots_referent reads hf map bindings fun b hb ver hv => ?_, fun index idx m hm x hx mem ver hv => ?_⟩
  · obtain ⟨ty, ht, want⟩ := at_ hv
    obtain ⟨t, fixed, refers⟩ := want.referent b hb rfl
    rw [ht, fixed _ _ map, Option.bind_some, refers]
  · obtain ⟨ty, ht, want⟩ := at_ hv
    have number := held_numbered reads hf hm
    obtain ⟨m', hm', x', hx', e, is, _⟩ := Want.current reads hf number hx idx want
    cases held_one (slots_held hm') hm
    cases number.one hx' hx (save_key_local number hx hx' (binder_name e)).symm
    rw [ht, is mem]

/-! ## The roots an act may give a type -/

variable {phase : Nat} {r : String} {ty : σ.Ty}

/-- A binding's root is to have the type the source gives the binding. -/
theorem want_binding (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (hb : r ∈ bindingRoots f)
    (h : Fixed prm sp src f r ty) : Clean prm sp src f r ty :=
  ⟨fun _ => h, fun b _ e => absurd e (binding_no_referent reads hf hb b), .inl hb, fun s => slot_no_binding reads hf s hb⟩

/-- A binding's referent is to have the type the binding refers to. -/
theorem want_referent (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {b : String} {t : σ.Ty}
    (bound_ : b ∈ bindingRoots f) (fixed : Fixed prm sp src f b t) (h : σ.referent t = some ty) :
    Clean prm sp src f (referentName b) ty := by
  refine ⟨fun hb => absurd rfl (binding_no_referent reads hf hb b), fun b' _ e => ?_, .inr (.inl ⟨b, bound_, rfl⟩),
    fun s => absurd rfl (slot_no_referent s)⟩
  have same : some b = some b' := by rw [← referentBinding_referentName b, e, referentBinding_referentName]
  cases same
  exact ⟨t, fixed, h⟩

/-- The machine's own roots may have any type. -/
theorem want_machine (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (m : Machine r) (ty : σ.Ty) :
    Clean prm sp src f r ty :=
  ⟨fun hb => absurd hb (machine_no_binding reads hf m), fun _ _ e => absurd e (machine_no_referent m), .inr (.inr m),
    machine_no_slot m⟩

/-- The roots a function's state begins with have the types its entry states. -/
theorem want_entry (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    {sig : EntrySig σ} (entry : sp.entry f = some sig)
    (formed : sig.formed = true) (h : (stateAtEntry σ sig).rootTyOf r = some ty) : Clean prm sp src f r ty := by
  obtain ⟨p, hp, h⟩ := rootTyOf_entry laws formed h
  have param : p.1 ∈ bindingRoots f := by
    obtain ⟨sig', entry', _, names, _⟩ := reads.entry f hf
    rw [entry] at entry'
    cases entry'
    exact List.mem_append_left _ (by rw [← names]; exact List.mem_map.2 ⟨p, hp, rfl⟩)
  have typed : Fixed prm sp src f p.1 p.2.1 := by
    intro rootTy pageTy map
    obtain ⟨t, e, h⟩ := map.given (some p.2.1, rootTy p.1) (by
      unfold typeEquations
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨p, ?_, rfl⟩))
      rw [entry]
      exact hp)
    exact (show rootTy p.1 = some t from h).trans (show some p.2.1 = some t from e).symm
  rcases h with ⟨rfl, rfl⟩ | ⟨_, rfl, refers⟩
  · exact want_binding reads hf param typed
  · exact want_referent reads hf param typed refers

end Kernel.DescribeProof.RootTypes
