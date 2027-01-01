module

public import Whitefoot.DescribeProof.Expressions.ActsRead
public import Whitefoot.DescribeProof.Expressions.ExchangeMark
public import Whitefoot.DescribeProof.Expressions.ExchangeTransfer
public import Whitefoot.DescribeProof.Expressions.FoundBefore
public import Whitefoot.DescribeProof.Expressions.ExchangeRecords
public import Whitefoot.DescribeProof.Expressions.ExchangeReads
public import Whitefoot.DescribeProof.Expressions.RowReads
public import Whitefoot.DescribeProof.Expressions.StaysFound
public import Whitefoot.DescribeProof.Expressions.Walking
public import Whitefoot.DescribeProof.Forms.Evaluating
public import Whitefoot.DescribeProof.Forms.Names
public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeProof.HeldReferences.CapturedPaths
public import Whitefoot.ExchangeDestination
public import Whitefoot.StateProof.Values

/-! # The two reads, crossed writes and unit of an indirect exchange [OP-11] -/

@[expose] public section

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
    ∃ A track, AliveWith σ e.read v e.atReads A track ∧ tg.writable = true ∧
      HeldReferences.Reached σ e.atReads.store A e.p e.ty ∧
      ReferentThere σ e.atReads.store ty g ∧
      HeldReferences.Settled σ e.read v e.atReads.store A tg g ty ∧
      (∀ run es ks, g = .range run es ks → ExchangeSlots run.toPlace es) ∧
      (∀ d, e.read.formal? tg.root = some d → e.read.formalsRooted = true ∧ d.writes ≠ []) ∧
      ∀ d, e.read.formal? tg.root = some d → ∃ c k t, e.atReads.capture d = some c ∧
        e.read.rootVer tg.root = some k ∧ e.read.tyOf k = some t ∧ ReferentThere σ e.atReads.store t c ∧
        (∀ x ∈ c.typedPlaces t, HeldReferences.Placed σ e.atReads.store A x) ∧ Spares e.p (some (.owned e.y)) (some c)

/-- What the arrival between the writes has of the reference the second write goes through:
it is a temporary, which nothing ends, or the arrival saved the version of a binding that
held it. -/
def ExchangeMarked {σ : StateSetting} (e : ExchangeOrigin.Site σ) (b : ArrivalAt σ) : Prop :=
  e.read.temporaryReference (e.read.canon e.ref) = true ∨
    ∃ r ver, (r, ver) ∈ e.read.holdersOf e.ref ∧ b.saved = some (ver, e.read.roots.map (·.1))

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
    (before : CoversUnder σ e.read e.atReads v) (captured : ExchangeOrigin.Captured e v)
    (saved : ValueTyped e.read v (e.name ++ " operand 1"))
    (backing : ExchangeBacking e v) (marked : ExchangeMarked e b)
    (safe : e.p.covers e.q = true → e.p = e.q)
    (origins : ExchangeOrigins e.read (e.read.perform e.put) v z e.atReads b e.ref)
    (version : ∀ t, (e.read.targetsOf e.read.nodes.length e.ref).filter
        (RefTarget.selected v (evalAll σ v e.read)) = [t] →
      throughPlace σ e.read v e.atReads.store e.ref t e.right.path = some e.q → t.root = root →
      ExchangeRangeFacts e.read (e.read.perform e.put) z root e.ref steps e.y t e.right.path e.q) :
    ExchangeOrigin.Resolved e (e.read.perform e.put) b z := by
  obtain ⟨tg, one, oldAddress⟩ := (captured.rightPlace.2 e.ref e.indirect).1
  obtain ⟨g, tr, ty, value, type, refers, sel⟩ := HeldReferences.through_parts oldAddress
  obtain ⟨_, _, alive, writable, led, was, settled, slots, authority, formal⟩ :=
    backing tg g tr ty one oldAddress value type refers sel
  have aligned := alive.aligned
  have paths : ∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootPlaces e.read e.atReads tg.root,
      LedFrom σ e.atReads.store u.1 u.2 x.1 x.2 := by
    by_cases own : e.read.formal? tg.root = none
    · exact settled.ordinary_paths laws before alive own writable
    · obtain ⟨d, param⟩ := Option.ne_none_iff_exists'.1 own
      obtain ⟨rooted, writes⟩ := authority d param
      obtain ⟨_, _, _, cap, ver, typed, there, placed, _⟩ := formal d param
      exact settled.captured_paths laws before rooted aligned writable param writes cap ver typed there placed
  have spared := exchange_slots_spare settled sel safe slots (.owned e.y)
  have placed := settled.places
  have replacement := saved _ _ captured.right captured.rightType
  obtain ⟨now,content,newType,moved,physical⟩ :=
    exchange_moved_target (b := b) (path := e.right.path) laws wf write memo places took aligned led put safe
      one value type settled sel spared
  have chosen := (List.mem_filter.1 (show tg ∈
      ((e.read.perform e.put).targetsOf (e.read.perform e.put).nodes.length e.ref).filter
        (RefTarget.selected z (evalAll σ z (e.read.perform e.put))) by rw [now]; exact List.mem_singleton_self _)).2
  have refer : ((e.read.perform e.put).tyOf ((e.read.perform e.put).canon e.ref)).bind σ.referent = some ty := by
    rw [newType]
    exact refers
  have address : throughPlace σ (e.read.perform e.put) z b.store e.ref tg e.right.path = some e.q := by
    apply (exchange_selected (path := e.right.path) chosen content refer physical).2
    have mem : tg ∈ e.read.targetsOf e.read.nodes.length e.ref :=
      (List.mem_filter.1 (show tg ∈ (e.read.targetsOf e.read.nodes.length e.ref).filter
        (RefTarget.selected v (evalAll σ v e.read)) by rw [one]; exact List.mem_singleton_self _)).1
    by_cases sameRoot : tg.root = root
    · exact exchange_same_version laws wf before write memo places took aligned led put safe sameRoot mem
        oldAddress value type refers sel (ownedAt_some e.oldRight) settled (version tg one oldAddress sameRoot)
    exact exchange_other_version_at (b := b) wf write memo places took put safe sameRoot mem oldAddress
  have storage := exchange_edit_storage (ref := e.ref) (r := tg.root) (g := g) (ty := ty) laws wf write same put aligned led
    (by rw [ownedAt_some e.oldLeft]; rfl)
    replacement content refer was placed spared paths formal
  have temporary := exchange_temporary_resolves (b := b) write put spared
    (captured.rightPlace.2 e.ref e.indirect).2.2 origins one value type refers now content newType moved.at_ storage
  refine ⟨⟨⟨tg, now, address⟩, temporary⟩, ?_, ?_⟩
  · intro target selected
    cases (List.cons.inj (now.symm.trans selected)).1
    exact storage
  rcases marked with temp | ⟨r, ver, mem, mark⟩
  · refine .inl (exchange_temporary_write (b := b) wf e.writeLeft captured.right value ?_ temp write memo).2
    obtain ⟨_, shape, _⟩ := selected_below sel
    rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
  · have carry : FormsProof.Carried e.read (e.read.perform e.put) v z :=
      ⟨wf, write.wf.wellFormed, write.rooted.adds, write.rooted.known, fun _ _ => by rw [write.rooted.canon],
        fun _ _ => by rw [memo], took, places⟩
    exact .inr (saved_target_of_holder laws carry write.rooted.canon alive.plain mem value type refers
      write.keeps mark (storage g ty content refer).1)

/-- A successful resolution supplies an actual path type. The write
typing rule equates it to the type of the left name, retained across
the first edit. No inhabitedness of the output predicate is needed. -/
theorem exchange_target_type {σ : StateSetting} {e : ExchangeOrigin.Site σ}
    {mid : ArrivalAt σ} {out : SValuation → Prop} (p : ExchangeOrigin.Pending e mid out)
    (laws : StateLaws σ) (wf : e.read.WellFormed = true) (formed : e.read.actsFormed [e.put] = true)
    (known : e.last.WritesTyped e.written) {z : SValuation} (hz : out z)
    (d : ExchangeOrigin.Destination e.written mid z e.ref e.right.path e.q) :
    ((e.written.tyOf (e.written.canon e.ref)).bind σ.referent).bind (pathTy σ · e.right.path) = some e.ty := by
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
  have actual : ((e.written.tyOf (e.written.canon e.ref)).bind σ.referent).bind
      (pathTy σ · e.right.path) = some u := by
    rw [refer, Option.bind_some]
    exact (ValueActs.pathTy_canonical e.written.canon e.right.path ty).symm.trans path
  exact actual.trans ((known u actual).symm.trans left)

open StateProof.Growing StateProof.Extend FormsProof HeldReferences in
/-- Take the first write, and where a binding holds the reference of the second one, save
that binding's version in the arrival after it. Where no valuation is admitted after the
first write there is no holder to find and none to save. -/
theorem exchange_marked {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} (writes : WritesTake R src env start m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (e : ExchangeOrigin.Site (R.setting src))
    (laws : StateLaws (R.setting src)) (wf : e.read.WellFormed = true) {unit : Act (R.setting src)}
    (formed : e.read.actsFormed [e.put, e.last, unit] = true) {right : SValuation → Prop} {acc : List RowEvent}
    (edge : InRow R src m prior s f acc [e.put, e.last, unit] e.read e.atReads right)
    (typed : e.put.WritesTyped e.read)
    (both : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v → ExchangeOrigin.Captured e v)
    (saved : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      ValueTyped e.read v (e.name ++ " operand 1")) {u middle : Store}
    (made : RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc e.p (some (.owned e.y)) u)
    (kept : KeepsReferences (e.read.perform e.put) f.readAct u middle)
    (one : e.atReads.store.put e.p (some (.owned e.y)) = some middle)
    (safe : e.p.covers e.q = true → e.p = e.q)
    (unheld : e.read.holdersOf e.ref = [] → e.read.temporaryReference (e.read.canon e.ref) = true)
    (backing : ∀ mid out, ActsTaken (R.setting src) e.read [e.put] e.atReads mid right out →
      mid.store = middle → mid.place = e.atReads.place →
      InRow R src m prior s f (acc ++ changeRecords e.p (some (.owned e.y))) [e.last, unit]
        (e.read.perform e.put) mid out →
      ∀ z, out z → CoversUnder (R.setting src) (e.read.perform e.put) mid z →
      ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      evalAll (R.setting src) z e.read = evalAll (R.setting src) v e.read →
      z.place = v.place → z.took = v.took →
      ∀ root old ty base path, Writes.Wrote e.read (e.read.perform e.put) e.atReads z root old ty base e.p path
        (some (.owned e.y)) → ExchangeBacking e v) :
    ∃ mid out, ActsTaken (R.setting src) e.read [e.put] e.atReads mid right out ∧ mid.store = middle ∧
      mid.place = e.atReads.place ∧
      ValidOn m s f.readAct acc (changeRecords e.p (some (.owned e.y))) e.read e.atReads (e.read.perform e.put) mid ∧
      InRow R src m prior s f (acc ++ changeRecords e.p (some (.owned e.y))) [e.last, unit]
        (e.read.perform e.put) mid out ∧
      ∀ z, out z → CoversUnder (R.setting src) (e.read.perform e.put) mid z → ExchangeMarked e mid := by
  have written : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      WrittenAt e.read v e.atReads e.p (some (.owned e.y)) e.put ∧ WriteStands e.read v e.atReads e.put :=
    fun v hv cv => writing_written e.writeLeft (both v hv cv).leftPlace ⟨(both v hv cv).right, saved v hv cv⟩
  obtain ⟨mid, out, first, same, placed, history, next⟩ :=
    exchange_write writes ready found edge typed written made kept one
  rcases Classical.em (¬ ∃ z, out z ∧ CoversUnder (R.setting src) (e.read.perform e.put) mid z) with occupied | occupied
  · exact ⟨mid, out, first, same, placed, history, next, fun z hz cv => (occupied ⟨z, hz, cv⟩).elim⟩
  by_cases held : e.read.holdersOf e.ref = []
  · exact ⟨mid, out, first, same, placed, history, next, fun _ _ _ => .inl (unheld held)⟩
  obtain ⟨z, hz, cv⟩ := Classical.not_not.1 occupied
  simp only [State.actsFormed, Bool.and_true] at formed
  rw [Bool.and_eq_true, Bool.and_eq_true] at formed
  obtain ⟨v, hv, before, memo, place, took, root, _, old, ty0, base, path, change⟩ :=
    exchange_wrote laws wf e.writeLeft formed.1 first placed (one.trans (congrArg some same.symm))
      (fun w hw cw => (written w hw cw).1) hz cv
  have captured := both v hv before
  obtain ⟨⟨tg, only, address⟩, valid, _⟩ := captured.rightPlace.2 e.ref e.indirect
  obtain ⟨g, tr, ty, value, type, refers, sel⟩ := HeldReferences.through_parts address
  obtain ⟨_, _, alive, _, _, _, settled, slots, _⟩ :=
    backing mid out first same placed next z hz cv v hv before memo place took root old ty0 base path change
      tg g tr ty only address value type refers sel
  have single : e.read.actsFormed [e.put] = true := Bool.and_eq_true_iff.mpr ⟨formed.1, rfl⟩
  have known := placesKnown_before laws wf (acts := [e.put]) single type
    (placesKnown_act (path := e.right.path) (ref := e.ref) rfl formed.2.1)
  obtain ⟨⟨r, ver⟩, mem, q, at_, still, stored⟩ :=
    heldReferenceValid_source (referenceValid_held valid held) held
  obtain ⟨listed, _, knows, types⟩ := holder_link_of_plain laws wf alive.plain mem
  have formal : e.read.formal? r = none := by
    cases eq : e.read.formal? r with
    | none => rfl
    | some d =>
      have no := alive.clean r ver tr listed (.inl (by rw [eq]; rfl)) (types.symm.trans type) (by rw [refers]; rfl)
      unfold State.placesKnown at knows known
      rw [known_canon e.read _ (canon_of_has wf (has_of_tyOf type)), known] at knows
      exact nomatch knows.trans no
  have spared := exchange_slots_spare settled sel safe slots (.owned e.y)
  obtain ⟨out', marked⟩ := marked_run e.writeLeft first (e.ordinary_put both) (fun w hw cw => (written w hw cw).1)
    listed formal at_ still ((sameHeld_eq stored).trans value) (spared_of_spares spared)
  have on : OnEdge R src m prior s f ([e.put] ++ [e.last, unit]) e.read e.atReads right := edge.1
  refine ⟨markedAt e.read ver mid, out', marked, same, placed, history, ⟨onEdge_after on marked, next.2.1, ?_⟩,
    fun _ _ _ => .inr ⟨r, ver, mem, rfl⟩⟩
  intro w hw cw x
  obtain ⟨⟨v', hv', cv'⟩, _⟩ := acts_back marked ⟨w, hw, cw⟩
  have at_ := edge.2.2 v' hv' cv' x
  rw [← placed] at at_
  exact at_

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
    (unheld : e.read.holdersOf e.ref = [] → e.read.temporaryReference (e.read.canon e.ref) = true)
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
          ExchangeOrigins e.read (e.read.perform e.put) v z e.atReads mid e.ref ∧
          ∀ t, (e.read.targetsOf e.read.nodes.length e.ref).filter
              (RefTarget.selected v (evalAll (R.setting src) v e.read)) = [t] →
            throughPlace (R.setting src) e.read v e.atReads.store e.ref t e.right.path = some e.q → t.root = root →
            ExchangeRangeFacts e.read (e.read.perform e.put) z root e.ref path e.y t e.right.path e.q)
    (put : middle.put e.q (some (.owned e.x)) = some store) :
    let acts := [e.i, e.j, e.put, e.last, Act.lit e.name .unit e.unitTy]
    let events := e.readEvents ++ (changeRecords e.p (some (.owned e.y)) ++ changeRecords e.q (some (.owned e.x)))
    ∃ b final, ActsTaken (R.setting src) e.start acts e.atReads b input final ∧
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
  obtain ⟨mid, out, first, same, placed, firstHistory, next, marked⟩ :=
    exchange_marked writes ready found e laws wf formed edge firstTyped both (fun v hv cv => (sy v hv cv).2)
      firstMade (firstKept _) one safe unheld fun mid out first same placed next z hz cv v hv before memo place took
        root old ty base path change =>
          (second mid out first same placed next z hz cv v hv before memo place took root old ty base path change).1
  have edit := one.trans (congrArg some same.symm)
  have row : InRow R src m prior s f (e.records ++ e.readEvents ++ changeRecords e.p (some (.owned e.y)))
      [e.last] (e.read.perform e.put) mid out :=
    ⟨onEdge_first (xs := [e.last]) (ys := [.lit e.name .unit e.unitTy]) next.1, next.2⟩
  let p : ExchangeOrigin.Pending e mid out :=
    ⟨input, left, right, .of_one i, .of_one j, both, .of_one first, edit, placed⟩
  have writtenLeft : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      WrittenAt e.read v e.atReads e.p (some (.owned e.y)) e.put :=
    fun v hv cv => (FormsProof.writing_written e.writeLeft (both v hv cv).leftPlace (sy v hv cv)).1
  simp only [State.actsFormed, Bool.and_true] at formed
  rw [Bool.and_eq_true, Bool.and_eq_true] at formed
  have resolved : ∀ z, out z → CoversUnder (R.setting src) (e.read.perform e.put) mid z →
      ExchangeOrigin.Resolved e (e.read.perform e.put) mid z := by
    intro z hz cv
    obtain ⟨v, hv, before, memo, place, took, root, _, old, ty, base, path, change⟩ :=
      exchange_wrote laws wf e.writeLeft formed.1 first placed edit writtenLeft hz cv
    obtain ⟨backing, origins, version⟩ :=
      second mid out first same placed next z hz cv v hv before memo place took root old ty base path change
    obtain ⟨_, _, step⟩ := FormsProof.prepare_one first v hv before
    exact exchange_resolved laws e wf change (exchange_same e.writeLeft step) edit memo place took
      before (both v hv before) (sy v hv before).2 backing (marked z hz cv) safe origins version
  have single : e.read.actsFormed [e.put] = true := Bool.and_eq_true_iff.mpr ⟨formed.1, rfl⟩
  have saved := FormsProof.valued_kept laws first wf single
    (rootless_one (writing_rootless _ _ _ _ e.writeLeft))
    (x := e.name ++ " operand 0") (h := .owned e.x)
    sx
  obtain ⟨b, after, finish, stored, place, valid⟩ :=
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
  refine ⟨b, _, (p.pair_run finish).append returns, stored,
    place.trans placed, ⟨t, ?_⟩, validOn_after readHistory (validOn_after firstHistory history), value⟩
  simpa only [ExchangeOrigin.Site.readEvents, List.append_assoc] using done

end Kernel.DescribeProof
