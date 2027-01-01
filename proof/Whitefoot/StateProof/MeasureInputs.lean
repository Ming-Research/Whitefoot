module

public import Whitefoot.StateProof.CheckedSources
public import Whitefoot.StateProof.Bounds.Contents
public import Whitefoot.StateProof.CallWrites
public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.Extend
public import Whitefoot.StateProof.ReadMap
public import Whitefoot.StateProof.ValuesFor

/-!
# The values available to measure at entry

The entry versions are complete snapshots. Later formal versions agree
only at observations, so the step below uses the entry version explicitly.
The clause inputs extend the very valuation giving these snapshots.
-/

@[expose] public section


namespace Kernel.StateProof

open PointReads PointValues

variable {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ} {v : SValuation}

/-- The capture and its physical typing at the entry version, even
after the fresh inputs for the clauses have been supplied. -/
theorem entry_capture_at (entry : EntryArrival σ sig a)
    (covered : CoversUnder σ (entryRoots σ sig) a v)
    {r ver : String} {d : FormalReads} {ty : σ.Ty}
    (formal : (entryRoots σ sig).formal? r = some d)
    (root : (entryRoots σ sig).rootVer r = some ver)
    (type : (entryRoots σ sig).tyOf ver = some ty) :
    ∃ p h, a.place r = some p ∧ contentIn (evalAll σ v (entryRoots σ sig)) d.capture = some h ∧
      captureTyped σ ty d.mode a.entry p h = true ∧
      contentValue (evalAll σ v (entryRoots σ sig)) ver = captureContents a.entry h := by
  obtain ⟨rfl, isVer⟩ := entryRoots_rootVer entry.1 r ver root
  obtain ⟨p, placed, agreement⟩ := covered.2.2.2.1 (r, entryVerName r) (mem_of_lookup _ root)
  have snapshot := version_entry agreement (has_of_isVer isVer)
  unfold VersionOf at snapshot
  dsimp only at snapshot
  rw [formal] at snapshot
  obtain ⟨h, t, value, typed, capture, same⟩ := snapshot
  rw [type] at typed
  cases typed
  exact ⟨p, h, placed, value, capture, same⟩

theorem entry_single_bases (entry : EntryArrival σ sig a)
    (covered : CoversUnder σ (entryRoots σ sig) a v) :
    SingleBases (entryRoots σ sig) v := by
  intro r d ver ty formal single root type w value
  obtain ⟨p, h, _, _, capture, same⟩ := entry_capture_at entry covered formal root type
  rw [value] at same
  cases h with
  | owned => cases capture
  | range => simp [captureTyped, single] at capture
  | ref q ks =>
    change some w = ownedAt a.entry q at same
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at capture
    rw [← capture.1.2] at same
    have actual := capture.2
    simp only [← same, Option.any_some, typedHeld, Bool.and_eq_true] at actual
    exact actual.2

/-- A projected element is addressed by its ordinal in the original
capture. An empty capture has no such ordinal. -/
theorem entry_element_at (entry : EntryArrival σ sig a)
    (covered : CoversUnder σ (entryRoots σ sig) a v)
    {r ver : String} {d : FormalReads} {ty : σ.Ty}
    (formal : (entryRoots σ sig).formal? r = some d)
    (root : (entryRoots σ sig).rootVer r = some ver)
    (type : (entryRoots σ sig).tyOf ver = some ty)
    {b : RunBase} {es ks : List Place}
    (range : contentIn (evalAll σ v (entryRoots σ sig)) d.capture = some (.range b es ks))
    {i : Nat} {q : Place} (slot : es[i]? = some q) :
    ∃ el w, σ.element ty = some el ∧ ownedAt a.entry q = some w ∧
      ((contentValue (evalAll σ v (entryRoots σ sig)) ver).bind (·.at? [i])) = some w ∧
      typedHeld σ (.owned w) el = true := by
  obtain ⟨p, h, _, held, capture, same⟩ := entry_capture_at entry covered formal root type
  rw [range] at held
  cases held
  simp only [captureTyped, Bool.and_eq_true] at capture
  cases he : σ.element ty with
  | none => rw [he] at capture; cases capture.2
  | some el =>
    rw [he] at capture
    have all := capture.2
    simp only [Option.any_some] at all
    have atSlot := List.all_eq_true.1 all q (List.mem_of_getElem? slot)
    simp only [Bool.and_eq_true] at atSlot
    cases hw : ownedAt a.entry q with
    | none => rw [hw] at atSlot; cases atSlot.2
    | some w =>
      rw [hw] at atSlot
      refine ⟨el, w, rfl, rfl, ?_, atSlot.2⟩
      rw [same, captureContents, Option.bind_some, projectRange_get, slot, Option.bind_some, hw]

/-- Entry before measure closure, with the clause inputs and the
typing of each single selection in the state that allocated it. -/
theorem entry_inputs (laws : StateLaws σ) (entry : EntryArrival σ sig a) :
    let st := entryRoots σ sig
    let pair := st.valuesFor (entryNames σ sig) st.rootVer (some (entryUses σ sig))
    let initial := entryValuation σ sig a
    let w := initial.supply (pair.2.batch σ (pointFrame σ st initial a))
    KeepsInputs st initial w ∧ CoversUnder σ st a w ∧ CoversUnder σ (stateAtEntry σ sig) a w ∧
      SingleBases st w ∧
      ∀ u ∈ entryUses σ sig, ∀ b y, u.selection = some b → u.mapped pair.2 = some y →
        pair.2.length u.root = none → ∃ x ty, Holds1 pair.1 w y x ty ∧ typedHeld σ (.owned x) ty = true := by
  have wf := entryRoots_wellFormed laws entry.1
  have versions := entryRoots_rootVer entry.1
  have held := entryRoots_heldAt entry (entryNames σ sig)
  obtain ⟨keeps, roots, own, raw⟩ := entryCovered_at_roots transfersExtend readMapMeans valuesForCovered
    laws entry wf versions (entryRoots_apart entry.1 _) held (entryRoots_covered_at laws entry)
    (entryRoots_sources laws entry) (entryRoots_frame entry)
  have bases := entry_single_bases entry roots
  refine ⟨keeps, roots, raw, bases, ?_⟩
  intro u member b y sel mapped len
  have ev : EntryVers (entryRoots σ sig) (entryRoots σ sig).rootVer :=
    fun r ver h => ⟨(versions r ver h).1, (versions r ver h).2, fun cur hr => by
      rw [Option.some.inj (h.symm.trans hr)]⟩
  let pair := (entryRoots σ sig).valuesFor (entryNames σ sig) (entryRoots σ sig).rootVer (some (entryUses σ sig))
  exact (covered_with_selections laws wf ev roots held (entryRoots_sources laws entry _ roots)
    (t := pair.1) (m := pair.2) rfl own).2.2.2.2 u member b y sel mapped len (bases.selected _)

section Read

variable {st t : State σ} {ver y : String} {path : SPath} {ty : σ.Ty} {w : Owned}

/-- A path into a complete value has the type the symbolic walk names.
The empty path also covers reuse of the value of a whole write. -/
theorem read_content_typed (laws : StateLaws σ) (type : st.tyOf ver = some ty)
    (base : ∀ x, contentValue (evalAll σ v st) ver = some x → σ.typed x ty = true)
    {target : σ.Ty} (result : pathTy σ ty path = some target)
    (read : readContent σ (evalAll σ v st) st.tyOf ver path = some (.owned w)) :
    σ.typed w target = true := by
  by_cases empty : path = []
  · subst path
    have eq : ty = target := Option.some.inj result
    rw [← eq]
    exact base w (Growing.contentValue_of read)
  rw [Growing.readContent_look empty type] at read
  obtain ⟨x, hx, eq⟩ := Option.map_eq_some_iff.1 read
  cases eq
  obtain ⟨b, hb, look⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨⟨q, el⟩, walk, atPart⟩ := Option.bind_eq_some_iff.1 look
  have eq := Option.some.inj (result.symm.trans (Writes.walk_type walk))
  rw [eq]
  exact laws.parts _ _ _ _ _ _ _ (base b hb) walk atPart

/-- The read can name a canonical value already present in the state.
The filter proves the range check and the completed base proves the type. -/
theorem reads_at_typed (laws : StateLaws σ) (wf : st.WellFormed = true)
    (read : Bounds.ReadsAt st ver path y) (type : st.tyOf ver = some ty)
    (base : ∀ x, contentValue (evalAll σ v st) ver = some x → σ.typed x ty = true)
    (value : contentIn (evalAll σ v st) y = some (.owned w)) :
    ∃ target, Holds1 st v y w target ∧ typedHeld σ (.owned w) target = true := by
  obtain ⟨n, member, name, kind, result, filtered⟩ := Bounds.reads_value laws v wf read type
  obtain ⟨content, ranged⟩ := Option.filter_eq_some_iff.1 (filtered.symm.trans value)
  refine ⟨n.ty, ⟨⟨n, member, name, rfl, kind⟩, value⟩, ?_⟩
  simp only [typedHeld, Bool.and_eq_true]
  exact ⟨ranged, read_content_typed laws type base result content⟩

/-- Keep an earlier value across a change of inputs and node growth.
No property of the other nodes of the larger state is required. -/
theorem Holds1.kept_in {u : SValuation} (held : Holds1 st v y w ty)
    (wf : st.WellFormed = true) (next : t.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ t.nodes) (keep : KeepsInputs st v u) :
    Holds1 t u y w ty := by
  obtain ⟨⟨n, member, rfl, type, kind⟩, value⟩ := held
  refine ⟨⟨n, sub _ member, rfl, type, kind⟩, ?_⟩
  rw [Growing.content_cases u wf next sub (Or.inl (has_of_mem member)), ← keep _ member, value]

end Read

/-- The original valuation suffices for each prepared return map.
The node equality starts after the private snapshots have been taken. -/
def ReturnDelivery (s : State σ) (m : ReadMap) (versions : String → Option String)
    (info : CallInfo σ) (f : RelFrame σ.toRelSetting) (a' : ArrivalAt σ) (w : SValuation) : Prop :=
  ∀ t bs, ContractMeasures.Prepared s m versions
    (info.returnClauses.flatMap fun p => p.1.readUses) (t, bs) → t.WellFormed = true →
    (ContractMeasures.posts t info m bs).nodes = t.nodes ∧
    CoversUnder σ (ContractMeasures.posts t info m bs) a' w ∧
    (∀ b ∈ bs, ContractMeasures.Realized t w (frameOf σ t (evalAll σ w t) a'.entry a'.store a'.history) b) ∧
    ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m f
      (frameOf σ t (evalAll σ w t) a'.entry a'.store a'.history) info.contract c

/-- A call's clause batch is installed only after its writes and its
table result. Keep the intermediate valuation to connect the completed
versions to the same witness as the result and selected clause values. -/
theorem call_batches {comparison : Prop} {st : State σ} {info : CallInfo σ} {a' : ArrivalAt σ}
    {prior : SValuation → Prop} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (input : prior v) (covered : CoversUnder σ st a v)
    (returned : ReturnWith comparison σ st info v a a' params result)
    (args : ReturnArgs σ st info v params) (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history)) :
    ∃ w, (let s := (callReadMap σ st info).1
          KeepsInputs st v w ∧
          (∀ n ∈ st.nodes, n ∈ s.nodes) ∧
          (∀ c ∈ info.returnClauses, ∀ u ∈ c.1.readUses, ∀ b y, u.selection = some b →
            u.mapped (callReadMap σ st info).2 = some y → (callReadMap σ st info).2.length u.root = none →
            ∃ x ty, Holds1 s w y x ty ∧ typedHeld σ (.owned x) ty = true) ∧
          (∀ f ∈ s.facts, f ∈ st.facts ∨ TypeFactHolds s w f) ∧
          ReturnDelivery s (callReadMap σ st info).2 st.rootVer info
            (returnFrame σ params result a.store a'.store a'.history) a' w) ∧
      FromCall st info a a' result.held prior w ∧ CoversUnder σ (callContinuation σ st info) a' w ∧
      (∃ before, KeepsInputs st v before ∧ CallInputs st info a' before ∧
        CoversUnder σ (callValued σ st info) a' before ∧ KeepsInputs (callValued σ st info) before w ∧
        w = before.supply ((info.result, some result.held) :: (callReadMap σ st info).2.batch σ
          (returnFrame σ params result a.store a'.store a'.history)) ∧
        before = v.supply (CallWrites.newInputs st (callWritten σ st info) (rootContent st a')) ∧
        CallWrites.Reached st before (rootContent st a') (CallWrites.PathAt st info before a.store)
          (CallWrites.PathAt st info before a.store) (callWritten σ st info) ∧
        CallWrites.Storing st (callWritten σ st info) info a a' before (callValued σ st info)) ∧
      ∀ c ∈ info.returnClauses, ∀ u ∈ c.1.readUses, ∀ b y, u.selection = some b →
        u.mapped (callReadMap σ st info).2 = some y → (callReadMap σ st info).2.length u.root = none →
        ∃ x ty, Holds1 (callContinuation σ st info) w y x ty ∧ typedHeld σ (.owned x) ty = true := by
  obtain ⟨before, raw, kept, inputs, supply, reached, stored, names⟩ :=
    callWritesReached σ st info a a' v params result laws wf formed covered returned
  obtain ⟨w, witness, batch, versions, selected, sub, facts, reads, old, value, own, lookup, agrees⟩ :=
    CallReads.returned_batch transfersExtend tableReads σ st info a a' v before params result
      laws wf formed covered returned args res raw kept names
  have keep : KeepsInputs st v w := fun n hn => (kept n hn).trans (old n hn)
  let s := (callReadMap σ st info).1
  let m := (callReadMap σ st info).2
  have delivery : ReturnDelivery s m st.rootVer info
      (returnFrame σ params result a.store a'.store a'.history) a' w := by
    intro t bs prepared later
    exact ContractMeasures.batch_posts readMapMeans laws formed returned args res posts invs
      witness selected reads lookup agrees prepared later
  let uses := info.returnClauses.flatMap fun p => p.1.readUses
  let made := ContractMeasures.prepare s m st.rootVer uses
  have wellS : s.WellFormed = true := CallReads.reads_wf transfersExtend laws wf formed
  have prepared : ContractMeasures.Prepared s m st.rootVer uses (made.1, made.2) :=
    ContractMeasures.prepare_spec laws s m st.rootVer uses
  have wellT : made.1.WellFormed = true :=
    (Extend.prepare_quiet laws (Extend.wellFormed_iff.1 wellS) m st.rootVer uses).2.wellFormed
  obtain ⟨nodes, after, _, _⟩ := delivery made.1 made.2 prepared wellT
  have after : CoversUnder σ (callContinuation σ st info) a' w := after
  have wellN : (callContinuation σ st info).WellFormed = true :=
    (Extend.callContinuation_wf laws (Extend.wellFormed_iff.1 wf) formed).2.wellFormed
  have grown : ∀ n ∈ s.nodes, n ∈ (callContinuation σ st info).nodes := by
    intro n hn
    rw [show (callContinuation σ st info).nodes = made.1.nodes from nodes]
    exact prepared.1.mem n hn
  have observed : ∀ c ∈ info.returnClauses, ∀ u ∈ c.1.readUses, ∀ b y, u.selection = some b →
      u.mapped m = some y → m.length u.root = none →
      ∃ x ty, Holds1 s w y x ty ∧ typedHeld σ (.owned x) ty = true := by
    rintro ⟨s, tag⟩ member u use b y sel mapped single
    have available : u.available σ (returnFrame σ params result a.store a'.store a'.history) := by
      rcases returned.2.2.2.2.2.2.1 s tag member u use with ⟨available, _⟩ | ⟨param, free, _, count, _⟩
      · exact available
      · -- A count is of a range, whose map has a length.
        obtain ⟨early, e, ty, base, es, ks, picked, _, he, ref, _, _, held, _⟩ := count
        have legs := selected u (List.mem_flatMap.2 ⟨(s, tag), member, use⟩) early picked e ty he ref (by simp [held])
        obtain ⟨z, length⟩ := CallReads.mapped_length legs picked mapped held
        cases single.symm.trans length
    obtain ⟨e, ty, x, he, _, ref, capture, kind, _⟩ := available_selection sel available
    have legs := selected u (List.mem_flatMap.2 ⟨(s, tag), member, use⟩) b sel e ty he ref (by
      intro z eq
      rw [eq] at kind
      exact kind)
    have actual : captureContents (if b then a.store else a'.store) e.held = some x := by
      cases b <;> exact capture
    obtain ⟨z, held, typed⟩ := mapped_typed_of_version sel mapped legs single actual (by
      intro plain
      cases eq : e.held with
      | ref => rw [eq] at kind; exact kind
      | owned => rw [eq] at kind; exact kind.elim
      | range => exact (plain _ _ _ eq).elim) (fun _ _ h => h.elim)
    exact ⟨z, ty, held, typed⟩
  refine ⟨w, ⟨keep, sub, observed, facts, delivery⟩, ⟨⟨v, input, covered, keep⟩, ?_, ?_⟩,
    after, ⟨before, kept, inputs, raw, versions, batch, supply, reached, stored⟩, ?_⟩
  · obtain ⟨n, member, named⟩ := node_of_content value
    rw [← named] at value ⊢
    exact (content_sub w wellS wellN grown n member).trans value
  · intro n hn fresh prev start src row kind
    exact (own n (callValued_nodes st info n hn)).trans (inputs n hn fresh prev start src row kind)
  · intro c member u use b y sel mapped single
    obtain ⟨x, ty, held, typed⟩ := observed c member u use b y sel mapped single
    exact ⟨x, ty, held.kept_in wellS wellN grown (fun _ _ => rfl), typed⟩

theorem call_inputs {st : State σ} {info : CallInfo σ} {a' : ArrivalAt σ}
    {prior : SValuation → Prop} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (input : prior v) (covered : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a a' params result)
    (args : ReturnArgs σ st info v params) (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history)) :
    ∃ w, FromCall st info a a' result.held prior w ∧ CoversUnder σ (callContinuation σ st info) a' w ∧
      (∃ before, KeepsInputs st v before ∧ CallInputs st info a' before ∧
        CoversUnder σ (callValued σ st info) a' before ∧ KeepsInputs (callValued σ st info) before w ∧
        w = before.supply ((info.result, some result.held) :: (callReadMap σ st info).2.batch σ
          (returnFrame σ params result a.store a'.store a'.history)) ∧
        before = v.supply (CallWrites.newInputs st (callWritten σ st info) (rootContent st a')) ∧
        CallWrites.Reached st before (rootContent st a') (CallWrites.PathAt st info before a.store)
          (CallWrites.PathAt st info before a.store) (callWritten σ st info) ∧
        CallWrites.Storing st (callWritten σ st info) info a a' before (callValued σ st info)) ∧
      ∀ c ∈ info.returnClauses, ∀ u ∈ c.1.readUses, ∀ b y, u.selection = some b →
        u.mapped (callReadMap σ st info).2 = some y → (callReadMap σ st info).2.length u.root = none →
        ∃ x ty, Holds1 (callContinuation σ st info) w y x ty ∧ typedHeld σ (.owned x) ty = true := by
  obtain ⟨w, _, h⟩ := call_batches laws wf formed input covered returned args res posts invs
  exact ⟨w, h⟩

/-- **Piece 9**: the state after a return covers the caller's arrival there,
the private operands of the returned measures included. -/
theorem callContinuationCovered : CallContinuationCovered := by
  intro σ st info a a' v params result laws wf formed covered returned args res posts invs
  obtain ⟨w, ⟨keep, _⟩, ⟨_, value, inputs⟩, after, _⟩ :=
    call_batches (prior := fun _ => True) laws wf formed trivial covered returned args res posts invs
  exact ⟨w, after, keep, value, inputs⟩

end Kernel.StateProof
