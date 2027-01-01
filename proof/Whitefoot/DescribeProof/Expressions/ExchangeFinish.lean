module

public import Whitefoot.DescribeProof.Expressions.ActsRead
public import Whitefoot.DescribeProof.Expressions.ExchangeRecords
public import Whitefoot.DescribeProof.Expressions.ExchangeReads
public import Whitefoot.DescribeProof.Expressions.RowReads
public import Whitefoot.DescribeProof.Expressions.Walking
public import Whitefoot.DescribeProof.Forms.Evaluating
public import Whitefoot.DescribeProof.Forms.Names
public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeProof.HeldReferences.Access
public import Whitefoot.ExchangeDestination
public import Whitefoot.StateProof.Values

/-! # The two reads, crossed writes and unit of an indirect exchange [OP-11] -/

@[expose] public section

namespace Kernel.ActsTaken

/-- A completed walk may precede another completed walk. Neither can
borrow a pending write from the other. -/
theorem Edge.append {σ : StateSetting} {st : State σ} {xs ys : List (Act σ)}
    {a b c : ArrivalAt σ} {input mid out : SValuation → Prop}
    (one : Edge σ st xs a b input mid) (two : Edge σ (st.applyAll xs) ys b c mid out) :
    Edge σ st (xs ++ ys) a c input out := by
  unfold Edge at one two ⊢
  rw [State.applyAll_append]
  exact one.append two

/-- Use the two actual operand walks in order. The first walk may have
changed the store, and the second may have consumed a binding. -/
theorem Edge.exchange_walks {σ : StateSetting} (e : ExchangeOrigin.Site σ)
    {st : State σ} {a b c : ArrivalAt σ} {input mid reads final : SValuation → Prop}
    (first : Edge σ st e.leftActs a b input mid)
    (second : Edge σ (st.applyAll e.leftActs) e.rightActs b e.atReads mid reads)
    (start : e.start = (st.applyAll e.leftActs).applyAll e.rightActs)
    (tail : Edge σ e.start [e.i, e.j, e.put, e.last, .lit e.name .unit e.unitTy] e.atReads c reads final)
    {acts : List (Act σ)}
    (translated : exchangeActs e.rd e.fuel e.name e.first e.second = some (acts, e.name)) :
    Edge σ st acts a c input final := by
  have eq := congrArg Prod.fst (Option.some.inj (translated.symm.trans e.translated))
  change acts = e.leftActs ++ e.rightActs ++ [e.i, e.j, e.put, e.last, .lit e.name .unit e.unitTy] at eq
  rw [eq]
  apply (first.append second).append
  rw [State.applyAll_append, ← start]
  exact tail

end Kernel.ActsTaken

namespace Kernel.DescribeProof

open StateProof
open Kernel.DescribeProof.Formed (writing_rootless rootless_one)

/-- Each read precedes both writes, including when the places coincide. -/
def _root_.Kernel.ExchangeOrigin.Site.readEvents {σ : StateSetting} (e : ExchangeOrigin.Site σ) :
    List RowEvent :=
  [.access { kind := .read, place := e.p } none, .access { kind := .read, place := e.q } none]

/-- The first put preserves the entry and placement used to recover
formal captures. Extract this from the actual step at a covered input. -/
theorem exchange_same {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ}
    {l : PlaceAt} {right fst : String} {act : Act σ} {v : SValuation}
    (written : l.writing right fst = some act) (step : ActTaken σ st v a b act) :
    a.sameBut b := by
  cases via : l.through with
  | some ref =>
    simp only [PlaceAt.writing, via, Option.some.injEq] at written
    subst act
    obtain ⟨_, _, _, _, _, _, _, _, _, _, same, _⟩ := step
    exact same
  | none =>
    simp only [PlaceAt.writing, via] at written
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 written
    obtain ⟨_, _, _, _, _, _, same, _⟩ := step
    exact same

open HeldReferences in
/-- Prior storage for the reference that the right read selected.
These facts concern only the store before the first edit. -/
def ExchangeBacking {σ : StateSetting} (e : ExchangeOrigin.Site σ) (v : SValuation) : Prop :=
  ∀ tg g tr ty,
    (e.read.targetsOf e.read.nodes.length e.ref).filter (RefTarget.selected v (evalAll σ v e.read)) = [tg] →
    throughPlace σ e.read v e.atReads.store e.ref tg e.right.path = some e.q →
    contentIn (evalAll σ v e.read) (e.read.canon e.ref) = some g →
    e.read.tyOf (e.read.canon e.ref) = some tr → σ.referent tr = some ty →
    selectedPlace σ e.atReads.store (contentIndex (evalAll σ v e.read)) ty g (e.right.path.canonical e.read.canon) =
      some e.q →
    ∃ A, Aligned σ e.atReads.store A ∧ HeldReferences.Reached σ e.atReads.store A e.p e.ty ∧
      ReferentThere σ e.atReads.store ty g ∧
      (∀ x ∈ g.typedPlaces ty, HeldReferences.Placed σ e.atReads.store A x) ∧
      Spares e.p (some (.owned e.y)) (some g) ∧
      (∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootPlaces e.read e.atReads tg.root, ∃ q, x.1 = u.1.below q ∧
        TypeLeads σ (tagsAt e.atReads.store u.1) u.2 q x.2) ∧
      ∀ d, e.read.formal? tg.root = some d → ∃ c k t, e.atReads.capture d = some c ∧
        e.read.rootVer tg.root = some k ∧ e.read.tyOf k = some t ∧ ReferentThere σ e.atReads.store t c ∧
        (∀ x ∈ c.typedPlaces t, HeldReferences.Placed σ e.atReads.store A x) ∧ Spares e.p (some (.owned e.y)) (some c)

/-- The version must reach the original place in the intermediate
store. For a sparse entry the physical slot and default representation
are checked there, even if the address in the version did not change. -/
def ExchangeVersion {σ : StateSetting} (st : State σ) (v : SValuation) (store : Store)
    (ref : String) (t : RefTarget) (path : SPath) (p : Place) : Prop :=
  (t.capture == .plain) = true ∧ placeAtPath σ st v t.root (t.path ++ path.canonical st.canon) = some p ∨
    (t.capture == .plain) = false ∧ heldWithin σ st v t (t.capture.source (st.canon ref)) = true ∧
      ∃ q, rangeAddress σ st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
        (t.capture.below ++ path.canonical st.canon) = some (p, q) ∧
        slotBacked ((st.rootVer t.root).bind (contentValue (evalAll σ v st))) store p q = true

/-- Given the physical selection, the version test is both necessary
and sufficient. It grants no permission to use the reference later. -/
theorem exchange_selected {σ : StateSetting} {st : State σ} {v : SValuation} {store : Store}
    {ref : String} {t : RefTarget} {path : SPath} {p : Place} {g : Held} {ty : σ.Ty}
    (chosen : t.selected v (evalAll σ v st) = true)
    (value : contentIn (evalAll σ v st) (st.canon ref) = some g)
    (type : (st.tyOf (st.canon ref)).bind σ.referent = some ty)
    (physical : selectedPlace σ store (contentIndex (evalAll σ v st)) ty g (path.canonical st.canon) = some p) :
    throughPlace σ st v store ref t path = some p ↔ ExchangeVersion st v store ref t path p := by
  refine ⟨Writes.throughPlace_backed, ?_⟩
  intro version
  unfold throughPlace
  dsimp only
  refine Option.bind_eq_some_iff.2 ⟨(), by rw [chosen]; rfl, Option.bind_eq_some_iff.2 ⟨g, value,
    Option.bind_eq_some_iff.2 ⟨ty, type, Option.bind_eq_some_iff.2 ⟨p, physical, ?_⟩⟩⟩⟩
  rcases version with ⟨plain, addr⟩ | ⟨other, within, q, addr, backed⟩
  · simp only [plain, ↓reduceIte, addr]
    simp [guard]
  · simp only [other, Bool.false_eq_true, ↓reduceIte, addr, Option.bind_some, backed, within]
    simp [guard]

/-- At a pending cut, either constructor must resolve the original
address under every covered input. Fresh names cannot change the
selection or repair a mismatch between version and physical slot. -/
theorem exchange_finish_address {σ : StateSetting} {e : ExchangeOrigin.Site σ}
    {mid : ArrivalAt σ} {out : SValuation → Prop} {last : ExchangeOrigin.Cut σ}
    (p : ExchangeOrigin.Pending e mid out) (run : ActsTaken.At p.cut [e.last] last)
    {v : SValuation} (input : out v) (cover : CoversUnder σ p.cut.st mid v)
    {t : RefTarget} (one : (p.cut.st.targetsOf p.cut.st.nodes.length e.ref).filter
      (RefTarget.selected v (evalAll σ v p.cut.st)) = [t]) :
    ExchangeVersion p.cut.st v mid.store e.ref t e.right.path e.q := by
  obtain ⟨batch, fresh, step, _⟩ := run.pending_one.2.1.prepare_one v input cover
  change ExchangeOrigin.SecondWrite e p.cut.st (v.supply batch) mid last.arrival at step
  obtain ⟨target, selected, address, _⟩ := step.address
  have memo := evalAll_supply v p.cut.st batch fresh
  rw [memo] at selected
  change (p.cut.st.targetsOf p.cut.st.nodes.length e.ref).filter
    (RefTarget.selected v (evalAll σ v p.cut.st)) = [target] at selected
  cases (List.cons.inj (one.symm.trans selected)).1
  rw [Writes.throughPlace_val (u := v.supply batch) (v := v) rfl rfl memo] at address
  exact Writes.throughPlace_backed address

open StateProof.Growing StateProof.Extend FormsProof HeldReferences in
/-- The first write changes the store but retains the reference node
and its selection. Use the old typed paths for that exact selection
and check the address and temporary resolution in the new store. -/
theorem exchange_resolved {σ : StateSetting} (laws : StateLaws σ) (e : ExchangeOrigin.Site σ)
    {b : ArrivalAt σ} {v z : SValuation} {root old : String} {bt : σ.Ty} {base : Place} {steps : Path}
    (wf : e.read.WellFormed = true)
    (write : Writes.Wrote e.read (e.read.perform e.put) e.atReads z root old bt base e.p steps (some (.owned e.y)))
    (same : e.atReads.sameBut b) (put : e.atReads.store.put e.p (some (.owned e.y)) = some b.store)
    (memo : evalAll σ z e.read = evalAll σ v e.read) (places : z.place = v.place) (took : z.took = v.took)
    (captured : ExchangeOrigin.Captured e v)
    (saved : ValueTyped e.read v (e.name ++ " operand 1"))
    (backing : ExchangeBacking e v)
    (safe : e.p.covers e.q = true → e.p = e.q)
    (temporary : TemporaryResolves σ (e.read.perform e.put) z b e.ref)
    (version : ∀ t, (e.read.targetsOf e.read.nodes.length e.ref).filter
        (RefTarget.selected v (evalAll σ v e.read)) = [t] →
      throughPlace σ e.read v e.atReads.store e.ref t e.right.path = some e.q →
      ExchangeVersion (e.read.perform e.put) z b.store e.ref t e.right.path e.q) :
    ExchangeOrigin.Resolved e (e.read.perform e.put) b z := by
  obtain ⟨tg, one, oldAddress⟩ := (captured.rightPlace.2 e.ref e.indirect).1
  obtain ⟨g, tr, ty, value, type, refers, sel⟩ := HeldReferences.through_parts oldAddress
  obtain ⟨_, aligned, led, was, placed, spared, paths, formal⟩ :=
    backing tg g tr ty one oldAddress value type refers sel
  have replacement := saved _ _ captured.right captured.rightType
  have carry : Carried e.read (e.read.perform e.put) v z :=
    ⟨wf, write.wf.wellFormed, write.rooted.adds, write.rooted.known, fun _ _ => by rw [write.rooted.canon],
      fun _ _ => by rw [memo], took, places⟩
  have node := has_of_tyOf type
  have now := (filter_carried carry (known_of_content value) node).trans one
  have chosen := (List.mem_filter.1 (show tg ∈
      ((e.read.perform e.put).targetsOf (e.read.perform e.put).nodes.length e.ref).filter
        (RefTarget.selected z (evalAll σ z (e.read.perform e.put))) by rw [now]; exact List.mem_singleton_self _)).2
  have content : contentIn (evalAll σ z (e.read.perform e.put)) ((e.read.perform e.put).canon e.ref) = some g := by
    rw [write.rooted.canon, carry.content node, value]
  have refer : ((e.read.perform e.put).tyOf ((e.read.perform e.put).canon e.ref)).bind σ.referent = some ty := by
    rw [write.rooted.canon, carry.type node, type]
    exact refers
  have physical : selectedPlace σ b.store (contentIndex (evalAll σ z (e.read.perform e.put))) ty g
      (e.right.path.canonical (e.read.perform e.put).canon) = some e.q := by
    obtain ⟨_, indices⟩ := known_subscripts (selectedPlace_indexed sel)
    rw [write.rooted.canon, selectedPlace_congr fun x hx => carry.index (indices x hx)]
    exact source_kept laws aligned led put sel (fun _ x mem _ => placed x mem) safe (fun h => nomatch h)
  have address := (exchange_selected (path := e.right.path) chosen content refer physical).2 (version tg one oldAddress)
  refine ⟨⟨⟨tg, now, address⟩, temporary⟩, ?_⟩
  intro target selected
  cases (List.cons.inj (now.symm.trans selected)).1
  exact exchange_storage (ref := e.ref) (r := tg.root) (g := g) (ty := ty) laws wf write same put aligned led
    (by rw [ownedAt_some e.oldLeft]; rfl)
    replacement content refer was placed spared paths formal

/-- A successful resolution supplies an actual path type. The write
typing rule equates it to the type of the left name, retained across
the first edit. No inhabitedness of the output predicate is needed. -/
theorem exchange_target_type {σ : StateSetting} {e : ExchangeOrigin.Site σ}
    {mid : ArrivalAt σ} {out : SValuation → Prop} (p : ExchangeOrigin.Pending e mid out)
    (laws : StateLaws σ) (wf : e.read.WellFormed = true) (formed : e.read.actsFormed [e.put] = true)
    (known : e.last.WritesTyped p.cut.st) {z : SValuation} (hz : out z)
    (d : ExchangeOrigin.Destination p.cut.st mid z e.ref e.right.path e.q) :
    ((p.cut.st.tyOf (p.cut.st.canon e.ref)).bind σ.referent).bind (pathTy σ · e.right.path) = some e.ty := by
  obtain ⟨v, _, _, _, captured, _⟩ := p.before hz
  have left := FormsProof.type_kept laws wf formed
    (rootless_one (writing_rootless _ _ _ _ e.writeLeft)) captured.leftType
  obtain ⟨t, _, address⟩ := d.address
  unfold throughPlace at address
  dsimp only at address
  obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
  obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
  obtain ⟨ty, refer, address⟩ := Option.bind_eq_some_iff.1 address
  obtain ⟨_, selected, _⟩ := Option.bind_eq_some_iff.1 address
  obtain ⟨u, path⟩ := selected_path_type selected
  have actual : ((p.cut.st.tyOf (p.cut.st.canon e.ref)).bind σ.referent).bind
      (pathTy σ · e.right.path) = some u := by
    rw [refer, Option.bind_some]
    exact (ValueActs.pathTy_canonical p.cut.st.canon e.right.path ty).symm.trans path
  exact actual.trans ((known u actual).symm.trans left)

/-- Retain both singleton reads and the first write, including their known
outputs. The second write uses the saved left name across the first edit.
The old storage paths are transported across that edit. The destination
must still resolve in the intermediate store. The unit act leaves the resulting history unchanged. -/
theorem exchange_finish {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {w : Witness R} {permits : HostPermits} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (writes : WritesTake R src env start m prior) (ready : Ready m s f) (found : m.strand? s = some strand)
    (e : ExchangeOrigin.Site (R.setting src)) {input : SValuation → Prop}
    (strandReach : e.reach = strand.reach)
    (sourceRow : e.row = Code.rowAt (R.code src) f.point f.act) (initial : e.initial = m.store)
    (ordinary : (R.code src).preparationNames f.point = none)
    (startRow : InRow R src m prior s f e.records
      [e.i, e.j, e.put, e.last, .lit e.name .unit e.unitTy] e.start e.atReads input)
    (well : e.start.WellFormed = true)
    (allFormed : e.start.actsFormed [e.i, e.j, e.put, e.last, .lit e.name .unit e.unitTy] = true)
    (runs : FormsProof.RunsListed (R.setting src) e.start)
    (readLeft : ∀ v, input v → CoversUnder (R.setting src) e.start e.atReads v →
      e.left.Is e.start e.atReads v e.p ∧ e.right.Is e.start e.atReads v e.q ∧
        FormsProof.ReadsAt e.start e.atReads v e.left e.p e.x)
    (readRight : ∀ out, InRow R src m prior s f (e.records ++ [.access { kind := .read, place := e.p } none])
        [e.j, e.put, e.last, .lit e.name .unit e.unitTy] (e.start.perform e.i) e.atReads out →
      ∀ z, out z → CoversUnder (R.setting src) (e.start.perform e.i) e.atReads z →
        e.right.Is (e.start.perform e.i) e.atReads z e.q →
        FormsProof.ReadsAt (e.start.perform e.i) e.atReads z e.right e.q e.y)
    (leftType : e.read.tyOf (e.read.canon (e.name ++ " operand 0")) = some e.ty)
    (rightType : e.read.tyOf (e.read.canon (e.name ++ " operand 1")) = some e.ty)
    (unit : typedHeld (R.setting src) (.owned .unit) e.unitTy = true)
    (firstTyped : e.put.WritesTyped e.read)
    {middle store : Store}
    (one : e.atReads.store.put e.p (some (.owned e.y)) = some middle)
    (safe : e.p.covers e.q = true → e.p = e.q)
    (known : e.last.WritesTyped (e.read.perform e.put))
    (resolve : ∀ right, ActsTaken (R.setting src) e.start [e.i, e.j] e.atReads e.atReads input right →
      Saved e.read e.atReads right (e.name ++ " operand 0") (.owned e.x) →
      Saved e.read e.atReads right (e.name ++ " operand 1") (.owned e.y) →
      (∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
        e.left.Is e.read e.atReads v e.p ∧ e.right.Is e.read e.atReads v e.q) →
      ∀ mid out, ActsTaken (R.setting src) e.read [e.put] e.atReads mid right out →
      mid.store = middle → mid.place = e.atReads.place →
      InRow R src m prior s f (e.records ++ e.readEvents ++ changeRecords e.p (some (.owned e.y)))
        [e.last, .lit e.name .unit e.unitTy] (e.read.perform e.put) mid out →
      ∀ z, out z → CoversUnder (R.setting src) (e.read.perform e.put) mid z →
      ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      evalAll (R.setting src) z e.read = evalAll (R.setting src) v e.read →
      z.place = v.place → z.took = v.took →
      ∀ root old ty base path, Writes.Wrote e.read (e.read.perform e.put) e.atReads z root old ty base e.p path
        (some (.owned e.y)) → ExchangeBacking e v ∧
          TemporaryResolves (R.setting src) (e.read.perform e.put) z mid e.ref ∧
          ∀ t, (e.read.targetsOf e.read.nodes.length e.ref).filter
              (RefTarget.selected v (evalAll (R.setting src) v e.read)) = [t] →
            throughPlace (R.setting src) e.read v e.atReads.store e.ref t e.right.path = some e.q →
            ExchangeVersion (e.read.perform e.put) z mid.store e.ref t e.right.path e.q)
    (put : middle.put e.q (some (.owned e.x)) = some store) :
    let acts := [e.i, e.j, e.put, e.last, Act.lit e.name .unit e.unitTy]
    let events := e.readEvents ++ (changeRecords e.p (some (.owned e.y)) ++ changeRecords e.q (some (.owned e.x)))
    ∃ b final, ActsTaken.Edge (R.setting src) e.start acts e.atReads b input final ∧
      b.store = store ∧ b.place = e.atReads.place ∧
      (∃ last, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store e.next last
        (e.records ++ events)) ∧
      ValidOn m s f.readAct e.records events e.start e.atReads (e.start.applyAll acts) b ∧
      ∀ z, final z → contentIn (evalAll (R.setting src) z (e.start.applyAll acts))
        ((e.start.applyAll acts).canon e.name) = some (.owned .unit) ∧
        TypeHolds (e.start.applyAll acts) e.name (.owned .unit) := by
  have laws := h.laws
  change e.start.actsFormed ([e.i, e.j] ++ [e.put, e.last, .lit e.name .unit e.unitTy]) = true at allFormed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at allFormed
  have wf : e.read.WellFormed = true := FormsProof.acts_wellFormed laws well allFormed.1
  have formed : e.read.actsFormed [e.put, e.last, .lit e.name .unit e.unitTy] = true := allFormed.2
  obtain ⟨left, right, i, j, sx, sy, readHistory, edge, named⟩ :=
    exchange_saved laws well allFormed.1 startRow e.readLeft e.readRight e.oldLeft e.oldRight runs readLeft readRight
  have second := resolve right (i.append j) sx sy named
  have path := e.stands
  rw [strandReach, sourceRow, initial] at path
  have actual : RowAt R src m s f strand False (.exchange e.p e.q e.next) e.records e.start e.atReads :=
    ⟨⟨e.machine, path, e.agrees, False.elim⟩, startRow.2.1, ordinary⟩
  obtain ⟨_, t, firstMade, firstKept, made, kept, done⟩ :=
    exchange_records h free reach ready found (by rw [← strandReach]; exact e.plain) actual e.oldLeft e.oldRight one put
  have both : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v → ExchangeOrigin.Captured e v :=
    fun v hv cv => ⟨(named v hv cv).1, (named v hv cv).2, leftType, rightType, (sx v hv cv).1, (sy v hv cv).1⟩
  have writtenLeft : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      WrittenAt e.read v e.atReads e.p (some (.owned e.y)) e.put ∧ WriteStands e.read v e.atReads e.put :=
    fun v hv cv => FormsProof.writing_written e.writeLeft (both v hv cv).leftPlace
      (sy v hv cv)
  obtain ⟨mid, out, first, same, placed, firstHistory, next⟩ :=
    exchange_write writes ready found edge firstTyped writtenLeft firstMade (firstKept _) one
  have edit := one.trans (congrArg some same.symm)
  have row : InRow R src m prior s f (e.records ++ e.readEvents ++ changeRecords e.p (some (.owned e.y)))
      [e.last] (e.read.perform e.put) mid out :=
    ⟨onEdge_first (xs := [e.last]) (ys := [.lit e.name .unit e.unitTy]) next.1, next.2⟩
  let p : ExchangeOrigin.Pending e mid out :=
    ⟨input, left, right, .of_one i, .of_one j, both, .of_one first, edit, placed⟩
  simp only [State.actsFormed, Bool.and_true] at formed
  rw [Bool.and_eq_true, Bool.and_eq_true] at formed
  have resolved : ∀ z, out z → CoversUnder (R.setting src) (e.read.perform e.put) mid z →
      ExchangeOrigin.Resolved e (e.read.perform e.put) mid z := by
    intro z hz cv
    obtain ⟨v, hv, before, memo, place, took, root, _, old, ty, base, path, change⟩ :=
      exchange_wrote laws wf e.writeLeft formed.1 first placed edit (fun w hw cw => (writtenLeft w hw cw).1) hz cv
    obtain ⟨backing, temporary, version⟩ :=
      second mid out first same placed next z hz cv v hv before memo place took root old ty base path change
    obtain ⟨_, _, step⟩ := FormsProof.prepare_one first v hv before
    exact exchange_resolved laws e wf change (exchange_same e.writeLeft step) edit memo place took
      (both v hv before) (sy v hv before).2 backing safe temporary version
  have single : e.read.actsFormed [e.put] = true := Bool.and_eq_true_iff.mpr ⟨formed.1, rfl⟩
  have saved := FormsProof.valued_kept laws first wf single
    (rootless_one (writing_rootless _ _ _ _ e.writeLeft))
    (x := e.name ++ " operand 0") (h := .owned e.x)
    sx
  obtain ⟨b, after, finish, stored, place, valid, _⟩ :=
    writes.finish s f strand ready found e mid out p _ row known
      (fun z hz cv => exchange_target_type p laws wf single known hz (resolved z hz cv).destination)
      resolved saved t store made (kept _) (by rw [same]; exact put)
  let st := (e.read.perform e.put).perform e.last
  have well : st.WellFormed = true := FormsProof.acts_wellFormed laws (acts := [e.put, e.last]) wf
    (by simp only [State.actsFormed, Bool.and_true]; exact Bool.and_eq_true_iff.mpr ⟨formed.1, formed.2.1⟩)
  obtain ⟨returns, value⟩ := named_after (prior := after) fun z _ _ =>
    lit_named laws well formed.2.2 unit b z
  have silent : ValidOn m s f.readAct _ [] st b (st.perform (.lit e.name .unit e.unitTy)) b :=
    validOn_reads (fun _ mem => by cases mem) valid.1 (addValue_roots st e.name (.lit .unit) e.unitTy) rfl
  have history := validOn_after valid silent
  rw [List.append_nil] at history
  have reads : ActsTaken.At (.plain e.start e.atReads input) [e.i, e.j, e.put] p.cut :=
    ⟨[.act e.i, .act e.j, .act e.put], rfl, p.prefix_run⟩
  have written : ActsTaken.At p.cut [e.last] (.plain st b after) := ⟨[.finish e], rfl, finish⟩
  refine ⟨b, _, reads.append (written.append (ActsTaken.At.ordinary returns)), stored,
    place.trans placed, ⟨t, ?_⟩, validOn_after readHistory (validOn_after firstHistory history), value⟩
  simpa only [ExchangeOrigin.Site.readEvents, List.append_assoc] using done

end Kernel.DescribeProof
