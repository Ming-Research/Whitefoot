import Whitefoot.OwnProofs.CallCover
import Whitefoot.OwnProofs.CallProjection
import Whitefoot.OwnProofs.LiveTargets
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.ReleaseOwners
import Whitefoot.OwnProofs.RowKept
import Whitefoot.OwnProofs.RowPrefixReferences
import Whitefoot.OwnProofs.RowShares
import Whitefoot.OwnProofs.RowTailSelections
import Whitefoot.OwnProofs.StateLanding

/-!
# What a reference argument at a written parameter selects

The row of a callee writes the storage of its parameter `x`, so the reference
passed for `x` selects a part of its root's type and no descriptor word. No
premise says so. The judgment refuses an argument whose location crosses a
measure (`writesMeasure`, TYPE-2), and one that starts at a parameter of the
caller is under a `writes` entry of the caller's row (`rowsCover`), whose own
argument selected no word (`Loc.mayWord`).
-/

namespace Kernel

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

omit [DecidableEq Ty] in
theorem PassesArgs.calledRow {prog : OwnProgram Ty} {e : Ev Ty} {cb : Body Ty} {args : List (Arg Ty)} {off : Nat}
    (h : PassesArgs prog e cb args off) : ∃ ws, e.calledRow prog = some (substRow cb args off, ws) := by
  rcases h with ⟨f, ws, dest, tail, rfl, rfl, body⟩ | ⟨q, f, ws, rfl, rfl, body⟩ <;>
    exact ⟨ws, by simp [Ev.calledRow, body]⟩

/-- A typed reference argument starts at no saved target of a parameter. -/
theorem PassesArgs.direct {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn : Nat} {b : Body Ty} {e : Ev Ty}
    {cb : Body Ty} {args : List (Arg Ty)} {off i : Nat} {p : RPlace Ty} {x : String} {t : Ty} {mode : BindMode}
    (h : PassesArgs prog e cb args off) (typed : evTyped tc prog fn b e = true) (actual : args[i]? = some (.ref p))
    (param : cb.params[i + off]? = some (x, t, mode)) : ∀ y, p.root ≠ .refParam y := by
  have all : argsTyped tc b cb args off = true := by
    rcases h with ⟨f, ws, dest, tail, rfl, rfl, body⟩ | ⟨q, f, ws, rfl, rfl, body⟩
    · simp only [evTyped, body, Bool.and_eq_true] at typed
      exact typed.1.1
    · cases ty : b.placeTy tc q with
      | none => simp [evTyped, body, ty] at typed
      | some tp =>
        simp only [evTyped, body, ty, Bool.and_eq_true] at typed
        exact typed.2
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp actual).1)
  intro y eq
  obtain ⟨r, steps⟩ := p
  cases eq
  cases mode with
  | own => simp [actual, param] at one
  | ref => cases steps <;> simp [actual, param, argumentReferentTyped] at one

omit [DecidableEq Ty] in
/-- An argument for a parameter the callee's row writes crosses no measure
[TYPE-2]. -/
theorem PassesArgs.noMeasure {prog : OwnProgram Ty} {e : Ev Ty} {cb : Body Ty} {args : List (Arg Ty)} {off i : Nat}
    {a : AState Ty} {p : RPlace Ty} {x : String} {t : Ty} {mode : BindMode}
    (h : PassesArgs prog e cb args off) (clean : writesMeasure prog a e = false) (actual : args[i]? = some (.ref p))
    (param : cb.params[i + off]? = some (x, t, mode)) (written : cb.writesParam x = true) :
    (resolve a p).any Loc.throughMeasure = false := by
  have idx : i < args.length := (List.getElem?_eq_some_iff.mp actual).1
  cases through : (resolve a p).any Loc.throughMeasure with
  | false => rfl
  | true =>
    exfalso
    rcases h with ⟨f, ws, dest, tail, rfl, rfl, body⟩ | ⟨q, f, ws, rfl, rfl, body⟩
    · simp only [Nat.add_zero] at param
      simp only [writesMeasure, List.any_eq_false, List.mem_range] at clean
      have here := clean i idx
      simp [actual, body, param, written, through] at here
    · simp only [writesMeasure, Bool.or_eq_false_iff] at clean
      have here := List.any_eq_false.mp clean.2 i (List.mem_range.mpr idx)
      simp [actual, body, param, written, through] at here

omit [DecidableEq Ty] in
/-- `noMeasure` at one location of the argument. -/
theorem PassesArgs.noMeasure_at {prog : OwnProgram Ty} {e : Ev Ty} {cb : Body Ty} {args : List (Arg Ty)} {off i : Nat}
    {a : AState Ty} {p : RPlace Ty} {x : String} {t : Ty} {mode : BindMode} {l : Loc Ty}
    (h : PassesArgs prog e cb args off) (clean : writesMeasure prog a e = false) (actual : args[i]? = some (.ref p))
    (param : cb.params[i + off]? = some (x, t, mode)) (written : cb.writesParam x = true)
    (mem : l ∈ resolve a p) : l.throughMeasure = false :=
  Bool.eq_false_iff.mpr (List.any_eq_false.mp (h.noMeasure clean actual param written) l mem)

omit [DecidableEq Ty] in
/-- An argument for a parameter the callee's row writes enters no frozen
object's value [TYPE-2, SHARE-1]. -/
theorem PassesArgs.noContent_at {prog : OwnProgram Ty} {e : Ev Ty} {cb : Body Ty} {args : List (Arg Ty)} {off i : Nat}
    {a : AState Ty} {p : RPlace Ty} {x : String} {t : Ty} {mode : BindMode} {l : Loc Ty}
    (h : PassesArgs prog e cb args off) (clean : writesFrozen prog a e = false) (actual : args[i]? = some (.ref p))
    (param : cb.params[i + off]? = some (x, t, mode)) (written : cb.writesParam x = true)
    (mem : l ∈ resolve a p) : l.throughContent = false := by
  have idx : i < args.length := (List.getElem?_eq_some_iff.mp actual).1
  suffices none_ : (resolve a p).any Loc.throughContent = false from
    Bool.eq_false_iff.mpr (List.any_eq_false.mp none_ l mem)
  cases through : (resolve a p).any Loc.throughContent with
  | false => rfl
  | true =>
    exfalso
    rcases h with ⟨f, ws, dest, tail, rfl, rfl, body⟩ | ⟨q, f, ws, rfl, rfl, body⟩
    · simp only [Nat.add_zero] at param
      simp only [writesFrozen, List.any_eq_false, List.mem_range] at clean
      have here := clean i idx
      simp [actual, body, param, written, through] at here
    · simp only [writesFrozen, Bool.or_eq_false_iff] at clean
      have here := List.any_eq_false.mp clean.2 i (List.mem_range.mpr idx)
      simp [actual, body, param, written, through] at here

/-- A location at a reference parameter that a row covers for a write is at a
parameter the row writes. -/
theorem writesParam_of_under {tc : TypeCells Ty} {pr : Query Ty → Bool} {b : Body Ty} {l : Loc Ty} {y : String}
    (under : underRow tc pr b.row true l = true) (root : l.root = .refParam y) : b.writesParam y = true := by
  obtain ⟨f, hf, covers⟩ := underRow_write under root
  simp only [entryCovers, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or] at covers
  exact List.any_eq_true.mpr ⟨f, hf, by simp [covers.1.1.1, covers.1.1.2]⟩

/-- A written location that crosses no measure is no descriptor word. -/
theorem plain_of_under {tc : TypeCells Ty} {pr : Query Ty → Bool} {b : Body Ty} {l : Loc Ty}
    (under : underRow tc pr b.row true l = true) (through : l.throughMeasure = false) :
    l.mayWord b = false := by
  refine Bool.eq_false_iff.mpr fun mark => ?_
  simp only [Loc.mayWord, through, Bool.false_or] at mark
  cases root : l.known.root with
  | refParam y =>
    simp only [root] at mark
    rw [writesParam_of_under under ((RowKept.root_known l).trans root)] at mark
    cases mark
  | _ => simp [root] at mark

/-- No location of an argument for a parameter the callee's row writes may
be a descriptor word. -/
theorem RowContext.argument_plain (d : RowContext C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {cb : Body Ty}
    {args : List (Arg Ty)} {off i : Nat} {p : RPlace Ty} {x : String} {t : Ty} {mode : BindMode}
    (split : d.node.evs = pre ++ e :: post) (passes : PassesArgs d.R.prog e cb args off)
    (actual : args[i]? = some (.ref p)) (param : cb.params[i + off]? = some (x, t, mode))
    (written : cb.writesParam x = true) :
    (resolve (d.captures pre).input p).any (Loc.mayWord d.b) = false := by
  have input : (d.captures pre).input = pre.foldl (fun st e => (evStep d.context st e).1) d.input :=
    (d.capturePositions pre).2.2.1
  have clean : writesMeasure d.R.prog (d.captures pre).input e = false := by
    rw [input]
    exact measuresUnwritten_of_accepted d.reached.1.1 d.body d.atWhole (Realized.ins_of_stateAt d.body d.state)
      (d.whole_split split)
  have through := passes.noMeasure clean actual param written
  refine Bool.eq_false_iff.mpr fun mark => ?_
  obtain ⟨l, hl, mark⟩ := List.any_eq_true.mp mark
  have plain : l.throughMeasure = false := by
    cases h : l.throughMeasure with
    | false => rfl
    | true =>
      rw [List.any_eq_true.mpr ⟨l, hl, h⟩] at through
      cases through
  simp only [Loc.mayWord, plain, Bool.false_or] at mark
  cases root : l.known.root with
  | refParam y =>
    simp only [root] at mark
    obtain ⟨r, hr, named⟩ := List.any_eq_true.mp written
    obtain ⟨named, cat⟩ := Bool.and_eq_true_iff.mp named
    have cat : r.cat = .writes := beq_iff_eq.mp cat
    have sub := substRow_mem (off := off) actual param hr (beq_iff_eq.mp named)
    rw [cat] at sub
    have cover : (resolve (d.captures pre).input (r.path.subst p)).all
        (underRow d.R.tc d.context.proves d.b.row true) = true := by
      obtain ⟨_, _, _, _, _, covered, _⟩ := d.reached.1
      unfold rowsCover at covered
      have check := ReleaseOwners.check_at (R := d.R) _ (Bool.and_eq_true_iff.mp covered).2 d.body d.atWhole
        d.state (d.whole_split split)
      have called := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).2
      obtain ⟨ws, row⟩ := passes.calledRow
      rw [row] at called
      rw [input]
      have entries := List.all_eq_true.mp called _ sub
      exact List.all_eq_true.mpr fun u hu => underRow_of_entry (List.all_eq_true.mp entries u hu)
    rw [RowComparison.resolve_row_subst] at cover
    have under := List.all_eq_true.mp cover _ (List.mem_map_of_mem hl)
    rw [writesParam_of_under under
      ((LiveTargets.root_extend l _).trans ((RowKept.root_known l).trans root))] at mark
    cases mark
  | _ => simp [root] at mark

omit [DecidableEq Ty] in
/-- A place whose root holds and is declared the same in two stores is a word
position in both or in neither. -/
theorem wordPos_root {tc : TypeCells Ty} {s u : Store} {rt : Root → Option Ty} {q : Place}
    (h : s.root? q.root = u.root? q.root) : RowEdit.wordPos tc s rt q = RowEdit.wordPos tc u rt q :=
  wordPos_congr fun _ root => RowTail.addressTy_congr (by rw [root]; exact h) rfl

/-- An argument for a written parameter selects no descriptor word: its steps
are checked in the store `now`, and in the store `s` at the start of its event,
where the frame's references share their targets, it selects the same place,
which is a word there if it is one in `now`. -/
theorem RowDone.argument_strict (d : RowDone C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {cb : Body Ty}
    {args : List (Arg Ty)} {off i : Nat} {p : RPlace Ty} {x : String} {t : Ty} {mode : BindMode}
    {s now : Store} {prior : List RowEvent} {n : Nat} {q : Place}
    (split : d.node.evs = pre ++ e :: post) (passes : PassesArgs d.R.prog e cb args off)
    (actual : args[i]? = some (.ref p)) (param : cb.params[i + off]? = some (x, t, mode))
    (written : cb.writesParam x = true) (cut : d.boundary pre s prior)
    (ready : (holderOf d.context p).all (fun r =>
      ((d.captures pre).input.holders.find? (·.name == r)).any (·.invalid.isNone)) = true)
    (bound : n ≤ (RowEvent.accesses d.events).length) (atNow : d.snapshot n = some now)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store now (d.typesIn now (d.captures pre) p) d.f.act
      (d.captures pre).refs p = some (.one q)) (nf : q.root.isFrozen = false)
    (formed : resolveFormation d.context (d.R.val d.m d.f) s d.f.act [] p = some (.one q))
    (back : RowEdit.wordPos d.R.tc now (d.R.rootTy d.st.frames now) q = true →
      RowEdit.wordPos d.R.tc s (d.R.rootTy d.st.frames s) q = true) :
    RowEdit.wordPos d.R.tc now (d.R.rootTy d.st.frames now) q = false := by
  refine Bool.eq_false_iff.mpr fun word => ?_
  have here := back word
  have mem : e ∈ d.node.evs := by rw [split]; simp
  have root : ∀ y, p.root ≠ .refParam y :=
    passes.direct (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atNode) mem).1 actual param
  obtain ⟨G, entry⟩ := d.shares
  have shared := d.sharedAtBoundary RowShares.rowBoundaryWitnesses entry cut
  have valid : ∀ name, holderOf d.context p = some name →
      FirstEvent.Valid (d.captures pre).input.holders name := by
    intro name hh
    rw [hh] at ready
    obtain ⟨h, found, valid⟩ := any_witness ready
    exact ⟨h, found, Option.isNone_iff_eq_none.mp valid⟩
  have wf := RowPrefixReferencesProof.held_at_cut d.toRowContext (rowPrefixBindings C P Ty d.toRowContext).1 bound atNow
  have ranges : rangesWellFormed now = true := (Bool.and_eq_true_iff.mp
    (show (passedRefsOutside now d.f.act && rangesWellFormed now) = true from wf)).2
  have plain := d.argument_plain split passes actual param written
  have nd := RowTail.fresh_noDeref fresh
  have marked := RowBinding.source_marked (c := d.context) (val := d.R.val d.m d.f) (act := d.f.act)
    shared (RowBinding.boundary_ranges cut) ?_ valid nd root ?_ ?_ fresh
    ((RowEdit.wordPos_root (d.typesIn_of nf)).trans word) ?_ here
  · have marked : (resolve (d.captures pre).input p).any (Loc.mayWord d.b) = true := marked
    rw [plain] at marked
    cases marked
  · intro name z ks hh stored
    cases inside : z.inFrozen with
    | false => rfl
    | true =>
      have start : (s.root? (.binding d.f.act name)).bind Held.sel? = some z := by
        rw [stored]
        cases z <;> rfl
      unfold resolveFormation at formed
      rw [RowTail.resolve_split] at formed
      simp only [RowTail.startSel, hh, List.lookup, start] at formed
      have there := RowComparison.formation_frozen (RowBinding.boundary_ranges cut) nd
        (RowComparison.stored_sibs (RowBinding.boundary_ranges cut) start) inside formed
      rw [show (Sel.one q).inFrozen = false from nf] at there
      cases there
  · intro name _
    cases held : now.root? (.binding d.f.act name) with
    | none => trivial
    | some v =>
      cases v with
      | owned => trivial
      | ref => trivial
      | range b es => exact (ov_root_range ranges held).1
  · intro name z ks _ stored
    exact RowBinding.boundary_lookup (d := d.toRowContext) cut (by rw [stored]; cases z <;> rfl)
  · intro name hh nil
    unfold resolveFormation at formed
    rw [RowTail.resolve_split, nil, List.foldl_nil] at formed
    simpa only [RowTail.startSel, hh, List.lookup] using formed

/-- What a self-call passes for a parameter is what the parameter may receive
in the store the row leaves. -/
theorem RowDone.tailArgumentPlaced (d : RowDone C P Ty) {pre post : List (Ev Ty)} {fn : Nat}
    {args : List (Arg Ty)} {writes : List (RPlace Ty)} {dest : Option String} {s : Store}
    {prior : List RowEvent} (split : d.node.evs = pre ++ .call fn args writes dest true :: post)
    (cut : d.boundary pre s prior) {i : Nat} {x : String} {t : Ty} (param : d.b.params[i]? = some (x, t, .ref)) :
    ∃ v sel, d.store.root? (.binding d.f.act (tempName "arg" i)) = some v ∧ v.sel? = some sel ∧
      argPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b x t sel = true := by
  obtain ⟨_, selected⟩ := rowTailSelections C P Ty d pre fn args writes dest post s prior split cut
  obtain ⟨p, v, sel, actual, stored, held, formed, _, valid, placed, now, _, _, atNow, fresh, _⟩ :=
    selected i x t param
  refine ⟨v, sel, stored, held, ?_⟩
  cases side : sel.inFrozen with
  | true => exact Bool.or_eq_true_iff.mpr (.inl side)
  | false =>
  have placed := placed.resolve_left (by rw [side]; exact Bool.false_ne_true)
  refine Bool.or_eq_true_iff.mpr (.inr ?_)
  cases written : d.b.writesParam x with
  | false => exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨by simp [written], placed⟩))
  | true =>
    refine Bool.or_eq_true_iff.mpr (.inl ?_)
    cases sel with
    | elems b es => rwa [selectionPlaced_elems] at placed
    | one q =>
      rcases selectionPlaced_one.mp placed with typed | ⟨_, word⟩
      · simp [RowEdit.selectionTyped, typed]
      exfalso
      have mem : Ev.call fn args writes dest true ∈ d.node.evs := by rw [split]; simp
      obtain ⟨rfl, _⟩ := RowTail.call_typed d.toRowContext mem
      have exits := (RowTail.tail_split (post := post) (e := .call d.fn args writes dest true) rfl pre
        (by rw [← split]; exact StateLanding.tail_ends d.toRowWhole)).2
      have total := RowTail.tail_total d.toRowContext split exits
      have takeLe := RowTail.flatMap_take_le (RowTail.argAccesses d.widths d.context (d.captures pre).input) args i
      have bound : (d.captures pre).accesses +
          ((args.take i).flatMap (RowTail.argAccesses d.widths d.context (d.captures pre).input)).length ≤
            (RowEvent.accesses d.events).length := by
        rw [total, RowTail.call_accesses, List.length_append]
        omega
      have start := (d.toRowRun.position_of_boundary pre s prior cut).2.2.2.1
      have final := RowPrefixReferencesProof.final_snapshot d.toRowContext
      have early := RowTail.agree_between d.toRowContext split total (Nat.le_refl _) (Nat.le_add_right _ _) bound start atNow
      have late := RowTail.agree_between d.toRowContext split total (Nat.le_add_right _ _) bound (Nat.le_refl _) atNow final
      obtain ⟨_, _, wfEnd⟩ := rowPrefixReferences C P Ty d.toRowContext (rowPrefixBindings C P Ty d.toRowContext).1
      have outside : passedRefsOutside d.store d.f.act = true :=
        (Bool.and_eq_true_iff.mp (show (passedRefsOutside d.store d.f.act && rangesWellFormed d.store) = true from wfEnd)).1
      have away : ∀ y, q.root ≠ .binding d.f.act y :=
        RowTail.anchor_outside (x := .one q) outside stored held
      have strict := d.argument_strict split (.inl ⟨d.fn, writes, dest, true, rfl, rfl, d.body⟩) actual param
        written cut valid bound atNow fresh side formed fun word => by
          rw [RowTail.rootTy_agree d.toRowContext early, wordPos_root (early _ fun y _ => away y)]
          exact word
      rw [RowTail.rootTy_agree d.toRowContext late, wordPos_root (late _ fun y _ => away y)] at strict
      rw [strict] at word
      cases word

end Kernel
