module

public import Whitefoot.ReadProgram.CloseHistory
public import Whitefoot.StateProof.Edges

/-! # Recover the state handed back by the installed shared close -/

@[expose] public section

namespace Kernel.SuppliedRunsFor
open FrameSlot Prelude StrandLocal

/-- Follow the installed handle to the actual close and the private result
from its receiver to the return. Both intervals use the supplied history. -/
theorem closeHandback {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {c : LinkedSites} {m₀ m : Machine SourcePt} {s₀ s : StrandId} {st₀ st : Strand SourcePt}
    {f₀ f : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {before later : List (Machine SourcePt)} {i : Nat} {app : Application}
    {sel : Specialization} {param : BoundaryParam Ty}
    {store : Store} {evs : List RowEvent} {rs : List Owned}
    (h : SuppliedRunsFor (R := R) src env start c (c.layout (R.layout src))
      m₀ s₀ st₀ f₀ m s st f fn sig ty written)
    (formed : start.Formed) (prepared : R.codeFor src env.inputs = some c)
    (history : Execution (⟨c, start, formed⟩ : Started LinkedSites) env (m :: later))
    (same : FrameSlot.Same (m₀ :: before) (m :: later) s₀ s st₀ st f₀ f)
    (point : f₀.point = suppliedPt i)
    (index : (R.library src).applications[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts (R.library src).inventory = some sel)
    (name : sel.fn.name = "shared_close") (params : sel.fn.boundary.params = [param])
    (returned : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.ret rs))
    {vs : List String} {state : (R.setting src).Ty} {H Z : Root → Prop}
    (handle : ∀ o, m₀.store.get? (st₀.reached (Place.binding f₀.act param.name)) =
      some (.owned (.handle o)) → ∃ e ∈ R.enteredWith src sig m₀ s₀ f₀, e.held = .owned (.handle o))
    (apart : (st₀.reached (Place.binding f₀.act param.name)).overlaps
      (st₀.reached (resultPlace f₀.act)) = false)
    (binding : H (st₀.reached (Place.binding f₀.act param.name)).root)
    (root : Z (st₀.reached (resultPlace f₀.act)).root)
    (keepHandle : ∀ u v past src',
      (m₀ :: before) <:+ (u :: past) → (v :: u :: past) <:+ (m :: later) →
      stepAt c env u src' = some v → u.strand? s₀ = some st₀ →
      src' ≠ .strand s₀ → src' ≠ .host s₀ → SameOn H u.store v.store)
    (keepResult : ∀ u v past src' z fs,
      (m₀ :: before) <:+ (u :: past) → (v :: u :: past) <:+ (m :: later) →
      stepAt c env u src' = some v → u.strand? s₀ = some z →
      z.frames = { f₀ with point := resumePt i } :: fs → z.mode = .run → z.pending = [] →
      src' ≠ .strand s₀ → src' ≠ .host s₀ → SameOn Z u.store v.store)
    (counted : ∀ x : Machine SourcePt, Reaches (⟨c, start, formed⟩ : Started LinkedSites)
      env (startWith c start) x → HandlesCountedIn x)
    (shared : ∀ o, m₀.store.get? (st₀.reached (Place.binding f₀.act param.name)) =
      some (.owned (.handle o)) → ∀ x : Machine SourcePt, Reaches (⟨c, start, formed⟩ : Started LinkedSites)
      env (startWith c start) x → ∀ ob, x.obj? o = some ob → ob.kind = .shared)
    (variants : (R.setting src).variants ty = some vs)
    (tag : (packResults rs).tag? = some 1) (someIndex : indexIn "Some" vs = some 1)
    (field : (R.setting src).payloadField ty "Some" "value" = some (0, state)) :
    ∃ o, m₀.store.get? (st₀.reached (Place.binding f₀.act param.name)) = some (.owned (.handle o)) ∧
      ∃ n prior, HandedBack (R.setting src).toRelSetting (R.enteredWith src sig m₀ s₀ f₀)
      (m₀ :: before) (m :: later) (packResults rs) ty o n prior := by
  obtain ⟨a, b, earlier, fs, out, events, z, value, left, right, prior, turn, ran,
    init, found, scan, frame, rsEq, got, take⟩ :=
    h.closeTurn formed prepared history same point index chosen name params returned
  let code : Started LinkedSites := ⟨c, start, formed⟩
  have ex := (executionFrom_started (c := code) _).mpr history
  have now := h.runs.2.2.1
  rw [same.strand] at now
  have since := left.trans (List.suffix_cons b _)
  have path := same.through
  rw [turn.2.2.2.1, List.tail_cons] at path
  have through := path.restrict since right (List.suffix_refl _)
  have reach := DescribeProof.newest_reached (DescribeProof.execution_suffix _ _ _ history right)
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start code)
  rw [frame] at got scan take
  have changed : m.store.get? (st.reached (resultPlace f₀.act)) ≠ some (.owned (.agg false 0 .nil)) := by
    intro no
    have eq := Held.owned.inj (Option.some.inj (got.symm.trans no))
    rw [rsEq, eq] at tag
    cases tag
  obtain ⟨enter, resume⟩ := LinkedSites.close_rows (c := c)
    (Reader.execution_parts prepared).1 index chosen name params
  obtain ⟨_, _, _, _, _, stack, mode, reachEq, _⟩ := turn.closeQueue ran found
  obtain ⟨o, ob, get, hit, _, queue⟩ := turn.lastClose ran init apart found (resume f₀.act)
    ex inv through h.runs.2.1 now changed root (by
      intro empty u v past src' l r step look
      exact keepResult u v past src' z fs (since.trans l) r step look stack mode empty)
  have sub := (List.suffix_cons b (a :: earlier)).trans right
  have kept := prior.sameOn sub keepHandle
  have sameHandle : out.get? (st₀.reached (Place.binding f₀.act param.name)) =
      m₀.store.get? (st₀.reached (Place.binding f₀.act param.name)) := by
    rw [point, enter] at ran
    simp only [execRow] at ran
    split at ran
    · rename_i u _ put
      cases ran
      have disjoint := apart
      rw [StateProof.overlaps_comm] at disjoint
      exact (StateProof.get?_put_apart put disjoint).trans
        (kept.get? (st₀.reached (Place.binding f₀.act param.name)).path binding)
    · cases ran
  have installed := sameHandle.symm.trans get
  refine ⟨o, installed, ?_⟩
  have kind := shared o installed
  have pre := DescribeProof.newest_reached (DescribeProof.execution_suffix _ _ _ history sub)
  rw [kind a pre ob hit] at queue
  refine scan.handback (c := code) (σ := (R.setting src).toRelSetting) (ty := ty) history since queue now h.runs.2.2.2.1
    (handle o installed) counted kind
    ?_ take variants someIndex field
  intro x y xs l r _ look step
  have after := l.trans (List.suffix_cons y _)
  have segment := through.restrict after r (List.suffix_refl _)
  have invX := FrameStep.inv_reaches
    (FrameSlot.interval (FrameSlot.interval ex ((List.suffix_cons y _).trans r)).1 l).2 inv
  have place : (resultPlace f₀.act).redirectBy z.reach.redirect = st₀.reached (resultPlace f₀.act) := by
    unfold Strand.reached
    rw [reachEq]
  refine receiverKept look queue step mode stack (resume f₀.act) place ex invX segment
    h.runs.2.1 now root ?_
  intro u v past src' lp rp action active
  exact keepResult u v past src' _ fs (since.trans (after.trans lp)) rp action active stack mode rfl

#print axioms closeHandback

end Kernel.SuppliedRunsFor
