module

public import Whitefoot.StateProof.CheckedSources
public import Whitefoot.StateProof.Bounds.Contents
public import Whitefoot.StateProof.CallWrites
public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.JoinStages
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

/-- Recover the declaration order before looking up the back-row
operands. The count of successful table lookups alone is insufficient. -/
theorem returned_names {st : State σ} {info : CallInfo σ} {params : List (RootEntry σ.toRelSetting)}
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params) :
    params.map (·.name) = info.contract.params := by
  rw [← (CallReads.formed_of formed).params, ← args.1]
  simp [List.map_map, Function.comp_def]

private theorem held_at_name {s : State σ} {w : SValuation} {x : String}
    {ty : σ.Ty} {value : Owned} (wf : s.WellFormed = true) (node : s.isVal x = true)
    (type : s.tyOf x = some ty) (content : contentIn (evalAll σ w s) x = some (.owned value)) :
    Holds1 s w x value ty := by
  obtain ⟨n, member, rfl, kind⟩ := isVal_mem node
  rw [tyOf_of_mem (wf_parts wf).1 member] at type
  exact ⟨⟨n, member, rfl, Option.some.inj type, kind⟩, content⟩

/-- The operand of a placement is the original passed value, including
when the caller no longer has its binding. -/
theorem placed_operand {st s : State σ} {info : CallInfo σ} {params : List (RootEntry σ.toRelSetting)}
    {e : RootEntry σ.toRelSetting} {w : SValuation} {source : String}
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (member : e ∈ params) (lookup : info.values.lookup e.name = some source)
    (wf : st.WellFormed = true) (next : s.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ s.nodes) (keep : KeepsInputs st v w) :
    ∃ x, e.held = .owned x ∧ st.tyOf (st.canon source) = some e.ty ∧
      Holds1 s w (st.canon source) x e.ty ∧ typedHeld σ (.owned x) e.ty = true := by
  have F := CallReads.formed_of formed
  obtain ⟨y, passed, _⟩ := CallReads.passed_of F args member
  have named := passed.arg
  rw [List.lookup_append, lookup] at named
  have eq : source = y := Option.some.inj named
  subst y
  obtain ⟨ok, value | ref⟩ := args.2.2 e member
  · obtain ⟨_, x, _, held, _⟩ := value
    have content := passed.held
    rw [held] at content ok
    have old := held_at_name wf passed.val passed.type content
    exact ⟨x, held, passed.type, old.kept_in wf next sub keep, ok⟩
  · obtain ⟨r, _, found, _⟩ := ref
    exact absurd (List.mem_map.mpr ⟨_, mem_of_lookup _ found, rfl⟩)
      (CallReads.nodup_apart F.keys e.name (List.mem_map.mpr ⟨_, mem_of_lookup _ lookup, rfl⟩))

/-- A reference at the head of the declaration remains at the same
name and type in the state of the returned reads. -/
theorem back_reference {st s : State σ} {info : CallInfo σ}
    {ref result : RootEntry σ.toRelSetting} {rest : List (RootEntry σ.toRelSetting)}
    {w : SValuation} {r : String} {a' : ArrivalAt σ}
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v (ref :: rest))
    (res : ResultEntry σ info result) (lookup : info.refs.lookup ref.name = some r)
    (wf : st.WellFormed = true) (next : s.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ s.nodes) (keep : KeepsInputs st v w) :
    (returnFrame σ (ref :: rest) result a.store a'.store a'.history).lookup ref.name = some ref ∧
    CallReads.Passed st info v ref r ∧ (∀ x, ref.held ≠ .owned x) ∧
    contentIn (evalAll σ w s) (st.canon r) = some ref.held ∧ s.tyOf (st.canon r) = some ref.ty := by
  obtain ⟨y, passed, refs⟩ := CallReads.passed_of (CallReads.formed_of formed) args
    (e := ref) List.mem_cons_self
  obtain ⟨rfl, shape⟩ := refs r (mem_of_lookup _ lookup)
  obtain ⟨n, hn, name, _⟩ := isVal_mem passed.val
  refine ⟨?_, passed, ?_, ?_, ?_⟩
  · have nd : ((result :: ref :: rest).map (·.name)).Nodup := by
      rw [List.map_cons, res.1]
      exact args.2.1
    exact CallReads.lookup_named nd (e := ref) (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro x
    rcases shape with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] <;> nofun
  · rw [← name, Growing.content_cases w wf next sub (Or.inl (has_of_mem hn)), ← keep n hn, name]
    exact passed.held
  · rw [← name, tyOf_of_mem (wf_parts next).1 (sub n hn),
      ← tyOf_of_mem (wf_parts wf).1 hn, name]
    exact passed.type

/-- Both supplied equations read the current length first and the
entry length second, irrespective of which side has the increment. -/
theorem back_uses (d : BackExit) (p : String) :
    (d.writtenLength p).readUses =
      [⟨[], p, .measure (.deref (.name p)) "len", some false⟩,
       ⟨[], p, .measure (.deref (.entry (.name p))) "len", some true⟩] := by
  unfold BackExit.writtenLength BackExit.lengthEquation
  cases d.placed <;> rfl

/-- A selection the map names without a length is no run's: a run's would
have a length name too. -/
theorem Mapped.not_run {s : State σ} {w : SValuation} {S : Bool → Store} {m : ReadMap} {p y : String}
    {h : Held} {ty : σ.Ty} {P : Bool → Owned → Prop} (mapped : Mapped s w S m p h ty P)
    (current : m.deref p = some y) (ordinary : m.length p = none) : ∀ b es ks, h ≠ .range b es ks := by
  rintro b es ks rfl
  obtain ⟨_, _, _, _, length⟩ := mapped
  obtain ⟨x, found, _⟩ := length (.inl (by rw [current]; rfl))
  rw [ordinary] at found
  cases found

/-- Use availability at each occurrence before eliminating the read
map's default. A captured run would require a shared length name. -/
theorem Mapped.return_windows {s : State σ} {w : SValuation} {m : ReadMap}
    {f : RelFrame σ.toRelSetting} {ref : RootEntry σ.toRelSetting} {ty : σ.Ty}
    {d : BackExit} {p : String}
    (mapped : Mapped s w (fun b => if b then f.entry else f.now) m p ref.held ty (fun _ _ => False))
    (lookup : f.lookup p = some ref) (referent : σ.referent ref.ty = some ty)
    (available : ∀ u ∈ (d.writtenLength p).readUses, u.available σ f)
    (entry : m.entryDeref p = some d.entryName) (current : m.deref p = some d.exitName)
    (ordinary : m.length p = none) :
    ∃ z ks a b, ref.held = .ref z ks ∧ ownedAt f.entry z = some a ∧ ownedAt f.now z = some b ∧
      Holds1 s w d.entryName a ty ∧ Holds1 s w d.exitName b ty ∧
      typedHeld σ (.owned a) ty = true ∧ typedHeld σ (.owned b) ty = true := by
  rw [back_uses] at available
  have exitUse := available _ List.mem_cons_self
  have entryUse := available _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨e, t, a, h, _, ht, old, oldOk, _⟩ := available_selection (a := true) rfl entryUse
  obtain ⟨e', t', b, h', _, ht', now, newOk, _⟩ := available_selection (a := false) rfl exitUse
  have eq : e = ref := Option.some.inj (h.symm.trans lookup)
  have eq' : e' = ref := Option.some.inj (h'.symm.trans lookup)
  subst e e'
  have same : t = ty := Option.some.inj (ht.symm.trans referent)
  have same' : t' = ty := Option.some.inj (ht'.symm.trans referent)
  subst t t'
  cases kind : ref.held with
  | owned _ => rw [kind] at oldOk; cases oldOk
  | range base es deps => exact absurd kind (mapped.not_run current ordinary _ _ _)
  | ref z ks =>
    rw [kind] at mapped old now oldOk newOk
    obtain ⟨_, before, after⟩ := mapped.plain_windows entry current old now
    exact ⟨z, ks, a, b, rfl, old, now, before, after, oldOk, newOk⟩

private theorem mapped_length {s : State σ} {w : SValuation} {y : String}
    {ty : σ.Ty} {x : Owned} {z : Int} (wf : s.WellFormed = true) (held : Holds1 s w y x ty)
    (b : ArrivalAt σ) (measure : σ.measure ty "len" x = some z) :
    evalVal σ.toRelSetting (frameOf σ s (evalAll σ w s) b.entry b.store b.history)
      (.measure (.name y) "len") = some (.int z) := by
  obtain ⟨⟨n, member, rfl, rfl, sv, kind⟩, content⟩ := held
  exact ValueActs.evalVal_node_measure wf member kind content b.entry b.store b.history "len" z measure

/-- The kept capacity a callee's frame states, as the measure of the window before and
after the call. -/
private theorem kept_capacity {f : RelFrame σ.toRelSetting} {p : String}
    {ref : RootEntry σ.toRelSetting} {z : Place} {ks : List Place} {ty : σ.Ty} {x y : Owned}
    (free : f.bound = []) (lookup : f.lookup p = some ref) (held : ref.held = .ref z ks)
    (referent : σ.referent ref.ty = some ty) (valid : σ.refValid f.history ref.root = true)
    (before : ownedAt f.entry z = some x) (after : ownedAt f.now z = some y)
    (holds : Holds σ.toRelSetting f (BackExit.keptCapacity p)) :
    σ.measure ty "cap" x = σ.measure ty "cap" y := by
  have name : ∀ b, readAt σ.toRelSetting f b (.name p) = some (.held ref.root (.ref z ks), ref.ty, false) := by
    intro b
    simp only [readAt, free, List.lookup, lookup, held]
  have now : evalVal σ.toRelSetting f (.measure (.deref (.name p)) "cap") =
      (σ.measure ty "cap" y).map Val.int := by
    rw [rel_evalVal_measure, rel_readAt_deref, name, Option.bind_some, rel_stepDeref_valid referent valid]
    show ((Cursor.place f.now z).value?.bind (σ.measure ty "cap")).map Val.int = _
    have got : (Cursor.place f.now z).value? = some y := by
      unfold Cursor.value?
      simp only [ownedAt_get after]
    rw [got, Option.bind_some]
  have old : evalVal σ.toRelSetting f (.measure (.deref (.entry (.name p))) "cap") =
      (σ.measure ty "cap" x).map Val.int := by
    rw [rel_evalVal_measure, rel_readAt_deref, rel_readAt_entry, name]
    show relMeasureOf σ.toRelSetting "cap" (stepDeref σ.toRelSetting f false
      (.held ref.root (.ref z ks), ref.ty, true)) = _
    rw [rel_stepDeref_valid referent valid]
    show ((Cursor.place f.entry z).value?.bind (σ.measure ty "cap")).map Val.int = _
    have got : (Cursor.place f.entry z).value? = some x := by
      unfold Cursor.value?
      simp only [ownedAt_get before]
    rw [got, Option.bind_some]
  unfold BackExit.keptCapacity Kernel.Holds at holds
  simp only [evalRel, now, old] at holds
  cases first : σ.measure ty "cap" x with
  | none => rw [first] at holds; cases second : σ.measure ty "cap" y <;> rw [second] at holds <;> cases holds
  | some n =>
    cases second : σ.measure ty "cap" y with
    | none => rw [first, second] at holds; cases holds
    | some m =>
      rw [first, second] at holds
      simp only [Option.map_some, Option.some.injEq, Cmp.eval, decide_eq_true_eq] at holds
      rw [holds]

/-- At a genuine return, the checked occurrence still reads the original
exit length. The mapped PRE-1 equation supplies the domain. The capacity used for
placement is kept by the frame at the back, where the row writes one slot, and by the
row's own postcondition at the front, where it writes the whole window. No successful
row is assumed. -/
theorem checked_back_return {st s : State σ} {info : CallInfo σ} {a' : ArrivalAt σ}
    {w : SValuation} {d : BackExit} {ref result : RootEntry σ.toRelSetting}
    {rest : List (RootEntry σ.toRelSetting)} {p : Place} {ks : List Place}
    {ty : σ.Ty} {initial current value : Owned}
    (laws : StateLaws σ) (wf : s.WellFormed = true)
    (returned : CallReturned σ st info v a a' (ref :: rest) result)
    (held : ref.held = .ref p ks) (target : σ.referent ref.ty = some ty)
    (before : ownedAt a.store p = some initial) (after : ownedAt a'.store p = some current)
    (output : result.held = .owned value)
    (capture : contentIn (evalAll σ w s) d.target.src.ref = some (.ref p ks))
    (reference : s.tyOf d.target.src.ref = some ref.ty)
    (valid : typedHeld σ (.ref p ks) ref.ty = true)
    (old : Holds1 s w d.entryName initial ty) (new : Holds1 s w d.exitName current ty)
    (out : Holds1 s w d.result value result.ty)
    (oldOk : typedHeld σ (.owned initial) ty = true)
    (newOk : typedHeld σ (.owned current) ty = true)
    (outOk : typedHeld σ (.owned value) result.ty = true)
    (clause : Holds σ.toRelSetting (frameOf σ s (evalAll σ w s) a'.entry a'.store a'.history)
      d.lengthClause)
    (args : match d.placed with
      | none => rest = [] ∧ σ.rowOp info.callee = some (endRow d.front false) ∧
          σ.endAdmits d.front ty none = true
      | some name => ∃ e x, rest = [e] ∧ e.held = .owned x ∧
          σ.rowOp info.callee = some (endRow d.front true) ∧ σ.endAdmits d.front ty (some e.ty) = true ∧
          Holds1 s w name x e.ty ∧ typedHeld σ (.owned x) e.ty = true ∧
          ((d.front = false ∧ ∀ q ∈ callWrites σ info st.canon,
            contentIn (evalAll σ v st) (st.canon q.1) = some (.ref p ks) ∧
            (st.tyOf (st.canon q.1)).bind σ.referent = some ty ∧
            (q.2 = { path := [], selection := .measure "len" } ∨
             q.2 = { path := [], selection := .window "next" })) ∨
           σ.measure ty "cap" initial = σ.measure ty "cap" current)) :
    ∃ z, σ.measure ty "len" current = some z ∧
      d.read σ (contentIn (evalAll σ w s)) s.tyOf = some z := by
  have domain := fun (n m : Nat) (hn : σ.measure ty "len" initial = some (n : Int))
      (hm : σ.measure ty "len" current = some (m : Int)) =>
    back_domain (d := d) (n := n) (m := m) (mapped_length wf old a' hn)
      (mapped_length wf new a' hm) clause
  have initTy : σ.typed initial ty = true := (Bool.and_eq_true_iff.mp oldOk).2
  have exitTy : σ.typed current ty = true := (Bool.and_eq_true_iff.mp newOk).2
  have read := fun {z : Int} => BackExit.read_of_return (z := z) (d := d) (get := contentIn (evalAll σ w s))
    (types := s.tyOf) capture reference valid target (laws.same_ty_refl ty)
    old.content (old.tyOf wf) oldOk new.content (new.tyOf wf) newOk out.content (out.tyOf wf) outOk
  cases h : d.placed with
  | none =>
    rw [h] at args domain
    obtain ⟨rfl, row, admitted⟩ := args
    obtain ⟨z, b, r, length, success⟩ := laws.end_rows.take d.front ty initial current admitted initTy exitTy domain
    have actual := CallWrites.back_outputs returned row held target before after output
      (by simp) (args := []) rfl ⟨b, r, success⟩
    exact ⟨z, length, read (by rw [h]; exact actual) length⟩
  | some name =>
    rw [h] at args domain
    obtain ⟨e, x, rfl, arg, row, admitted, operand, ok, writes⟩ := args
    have cap : initial.at? [Layout.cap] = current.at? [Layout.cap] ∨
        σ.measure ty "cap" initial = σ.measure ty "cap" current := by
      rcases writes with ⟨back, writes⟩ | kept
      · rw [back] at admitted
        exact .inl (CallWrites.append_capacity (laws.end_rows.layout ty e.ty admitted)
          returned writes before after)
      · exact .inr kept
    have typed : σ.typed x e.ty = true := (Bool.and_eq_true_iff.mp ok).2
    obtain ⟨z, b, length, success⟩ := laws.end_rows.place d.front ty e.ty initial x current admitted
      initTy typed exitTy cap domain
    have actual := CallWrites.back_outputs returned row held target before after output
      (by intro y hy; rw [List.mem_singleton.mp hy]; exact ⟨x, arg⟩) (args := [(e.ty, x)])
      (by simp [List.mapM_cons, storeOperand, arg]) ⟨b, .unit, success⟩
    refine ⟨z, length, read ?_ length⟩
    rw [h]
    exact ⟨e.ty, x, operand.content, operand.tyOf wf, ok, actual⟩

/-- What the ordered argument checks must establish for the return proof. -/
def BackArguments (st : State σ) (info : CallInfo σ) (d : BackExit) (p : String)
    (rest : List (RootEntry σ.toRelSetting)) (r : String) (ty : σ.Ty) : Prop :=
  match d.placed with
      | none => rest = [] ∧ σ.rowOp info.callee = some (endRow d.front false) ∧
          σ.endAdmits d.front ty none = true
      | some name => ∃ e y t, rest = [e] ∧ info.values.lookup e.name = some y ∧ st.canon y = name ∧
          st.tyOf name = some t ∧ σ.rowOp info.callee = some (endRow d.front true) ∧
          σ.endAdmits d.front ty (some t) = true ∧
          ((d.front = false ∧ ∀ q ∈ callWrites σ info st.canon, st.canon q.1 = st.canon r ∧
            (q.2 = { path := [], selection := .measure "len" } ∨
             q.2 = { path := [], selection := .window "next" })) ∨
           ∃ c ∈ info.contract.ensures, c.route = none ∧ c.body = BackExit.keptCapacity p)

theorem back_arguments {st : State σ} {info : CallInfo σ} {d : BackExit}
    {ref : RootEntry σ.toRelSetting} {rest : List (RootEntry σ.toRelSetting)}
    (order : (ref :: rest).map (·.name) = info.contract.params)
    (record : d.recordOk st info ref.name = true)
    (op : σ.rowOp info.callee = some (endRow d.front d.placed.isSome)) :
    ∃ r ty, info.refs.lookup ref.name = some r ∧ st.canon r = d.target.src.ref ∧
      (st.tyOf (st.canon r)).bind σ.referent = some ty ∧ BackArguments st info d ref.name rest r ty := by
  unfold BackExit.recordOk at record
  obtain ⟨r, source, h⟩ := CallWrites.any_some record
  obtain ⟨ty, target, checks⟩ := CallWrites.any_some h
  obtain ⟨both, arg⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨first, whole⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨complete, named⟩ := Bool.and_eq_true_iff.mp first
  have writes := (Bool.and_eq_true_iff.mp complete).2
  refine ⟨r, ty, source, beq_iff_eq.mp named, target, ?_⟩
  unfold BackArguments
  unfold BackExit.argumentsOk at arg
  rw [← order] at arg
  cases h : d.placed with
  | none =>
    rw [h] at arg op
    cases rest with
    | nil => exact ⟨rfl, op, arg⟩
    | cons e es => cases es <;> cases arg
  | some name =>
    rw [h] at arg op
    cases rest with
    | nil => cases arg
    | cons e es =>
      cases es with
      | cons _ _ => cases arg
      | nil =>
        obtain ⟨y, found, valid⟩ := CallWrites.any_some arg
        obtain ⟨named, type⟩ := Bool.and_eq_true_iff.mp valid
        obtain ⟨t, ht, admitTy⟩ := CallWrites.any_some type
        refine ⟨e, y, t, rfl, found, beq_iff_eq.mp named, ht, op, admitTy, ?_⟩
        unfold BackExit.writesOk at writes
        cases front : d.front with
        | true =>
          rw [front, ite_eq_left rfl] at writes
          obtain ⟨c, member, kept⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp writes).2
          obtain ⟨unrouted, body⟩ := Bool.and_eq_true_iff.mp kept
          exact .inr ⟨c, member, Option.isNone_iff_eq_none.mp unrouted, JoinStages.stated_same_eq _ _ body⟩
        | false =>
          rw [front, ite_eq_right Bool.false_ne_true, h] at writes
          refine .inl ⟨rfl, fun q hq => ⟨beq_iff_eq.mp (List.all_eq_true.mp whole q hq), ?_⟩⟩
          have region := List.all_eq_true.mp (Bool.and_eq_true_iff.mp writes).2 q.2
            (List.mem_map.mpr ⟨q, hq, rfl⟩)
          rcases Bool.or_eq_true_iff.mp region with len | slot
          · exact .inl (beq_iff_eq.mp len)
          · exact .inr (beq_iff_eq.mp slot)

private theorem back_op {call : TableCall} {target : TableTarget} {placed : Option String} {front : Bool}
    (h : BackExit.operandsOf call = some (target, placed, front)) :
    call.op = endRow front placed.isSome := by
  unfold BackExit.operandsOf at h
  split at h
  · split at h
    · rename_i eq
      cases h
      exact beq_iff_eq.mp eq
    · split at h
      · rename_i eq
        cases h
        exact beq_iff_eq.mp eq
      · cases h
  · split at h
    · rename_i eq
      cases h
      exact beq_iff_eq.mp eq
    · split at h
      · rename_i eq
        cases h
        exact beq_iff_eq.mp eq
      · cases h
  · cases h

/-- Invert the occurrence check before using the equation. Neither
the source spelling alone nor the mapped relation alone suffices. -/
theorem back_occurrence {st s : State σ} {info : CallInfo σ} {m : ReadMap}
    {written mapped : Stated} {d : BackExit} (laws : StateLaws σ)
    (found : BackExit.atReturn st s info m written mapped = some d) :
    ∃ p, info.contract.params.head? = some p ∧ d.recordOk st info p = true ∧
      σ.rowOp info.callee = some (endRow d.front d.placed.isSome) ∧
      d.result = info.result ∧ s.isVal info.result = true ∧ s.tyOf info.result = some info.resultTy ∧
      written = d.writtenLength p ∧ mapped = d.lengthClause ∧ m.length p = none ∧
      m.entryDeref p = some d.entryName ∧ m.deref p = some d.exitName := by
  unfold BackExit.atReturn at found
  obtain ⟨op, row, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨p, first, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨⟨target, placed, front⟩, operands, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨before, entry, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨after, current, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨post, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, checked, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, nodes, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, type, found⟩ := Option.bind_eq_some_iff.mp found
  have eq : (⟨target, post, before, after, info.result, placed, front⟩ : BackExit) = d := Option.some.inj found
  subst d
  obtain ⟨matching, record⟩ := Bool.and_eq_true_iff.mp (of_guard_some checked)
  simp only [BackExit.matchesLength, Bool.and_eq_true, beq_iff_eq] at matching
  obtain ⟨⟨⟨⟨⟨original, ordinary⟩, _⟩, _⟩, _⟩, image⟩ := matching
  obtain ⟨t, ty, same⟩ := CallWrites.any_some (of_guard_some type)
  have opEq : op = endRow front placed.isSome := back_op operands
  refine ⟨p, first, record, row.trans (congrArg some opEq), rfl, ?_,
    ty.trans (congrArg some (laws.same_ty _ _ same).symm), JoinStages.stated_same_eq _ _ original,
    JoinStages.stated_same_eq _ _ image, ordinary, entry, current⟩
  have names := (Bool.and_eq_true_iff.mp (of_guard_some nodes)).2
  exact List.all_eq_true.mp names info.result (by simp [BackExit.names])

/-- Interpret a checked written equation with the witnesses from the
return batch. The reference and the placed operand are read at the
call. Only their saved contents are used in the extended state. -/
theorem checked_return_of_mapping {st s : State σ} {info : CallInfo σ} {a' : ArrivalAt σ}
    {w : SValuation} {m : ReadMap} {d : BackExit} {r : String} {ty : σ.Ty}
    {ref result : RootEntry σ.toRelSetting} {rest : List (RootEntry σ.toRelSetting)}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (next : s.WellFormed = true)
    (formed : info.formedIn st = true)
    (returned : CallReturned σ st info v a a' (ref :: rest) result)
    (args : ReturnArgs σ st info v (ref :: rest)) (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info
      (returnFrame σ (ref :: rest) result a.store a'.store a'.history))
    (sub : ∀ n ∈ st.nodes, n ∈ s.nodes) (keep : KeepsInputs st v w)
    (resultContent : contentIn (evalAll σ w s) info.result = some result.held)
    (resultNode : s.isVal info.result = true) (resultTy : s.tyOf info.result = some info.resultTy)
    (selected : let f := returnFrame σ (ref :: rest) result a.store a'.store a'.history
      ∀ u ∈ info.returnClauses.flatMap (fun c => c.1.readUses), ∀ b, u.selection = some b →
        ∀ e t, f.lookup u.root = some e → σ.referent e.ty = some t → (∀ x, e.held ≠ .owned x) →
          Mapped s w (fun b => if b then a.store else a'.store) m u.root e.held t (fun _ _ => False))
    (source : info.refs.lookup ref.name = some r) (named : st.canon r = d.target.src.ref)
    (target : (st.tyOf (st.canon r)).bind σ.referent = some ty)
    (binder : d.result = info.result)
    (written : (d.writtenLength ref.name, none) ∈ info.returnClauses)
    (entry : m.entryDeref ref.name = some d.entryName) (current : m.deref ref.name = some d.exitName)
    (ordinary : m.length ref.name = none)
    (clause : Holds σ.toRelSetting (frameOf σ s (evalAll σ w s) a'.entry a'.store a'.history)
      d.lengthClause)
    (record : BackArguments st info d ref.name rest r ty) :
    ∃ z, d.read σ (contentIn (evalAll σ w s)) s.tyOf = some z := by
  obtain ⟨lookup, passed, notOwned, capture, reference⟩ :=
    back_reference (a := a) (a' := a') formed args res source wf next sub keep
  have referent : σ.referent ref.ty = some ty := by
    rw [passed.type] at target
    exact target
  let u : ReadUse := ⟨[], ref.name, .measure (.deref (.name ref.name)) "len", some false⟩
  have use : u ∈ (d.writtenLength ref.name).readUses := by rw [back_uses]; exact List.mem_cons_self
  have mapped := selected u (List.mem_flatMap.mpr ⟨_, written, use⟩) false rfl ref ty lookup referent notOwned
  have available : ∀ x ∈ (d.writtenLength ref.name).readUses,
      x.available σ (returnFrame σ (ref :: rest) result a.store a'.store a'.history) := by
    intro x hx
    have root : x.root = ref.name := by
      rw [back_uses] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    rcases returned.2.2.2.2.2.2.1 _ _ written x hx with
      ⟨physical, _⟩ | ⟨_, _, _, ⟨_, e, _, b, es, ks, _, _, found, _, _, _, held, _⟩, _⟩
    · exact physical
    · rw [root, lookup] at found
      rw [← Option.some.inj found] at held
      exact absurd held (mapped.not_run current ordinary _ _ _)
  obtain ⟨p, ks, initial, exit, held, before, after, old, new, oldOk, newOk⟩ :=
    Mapped.return_windows (d := d) (p := ref.name)
      (f := returnFrame σ (ref :: rest) result a.store a'.store a'.history)
      mapped lookup referent available entry current ordinary
  obtain ⟨value, output, typed⟩ := res.2.2
  rw [output] at resultContent
  have out := held_at_name next resultNode resultTy resultContent
  have outOk : typedHeld σ (.owned value) info.resultTy = true :=
    Bool.and_eq_true_iff.mpr ⟨out.range next, typed⟩
  rw [← res.2.1] at out outOk
  rw [← binder] at out
  rw [named, held] at capture
  rw [named] at reference
  have valid := passed.typed
  rw [held] at valid
  suffices proof : ∃ z, σ.measure ty "len" exit = some z ∧
      d.read σ (contentIn (evalAll σ w s)) s.tyOf = some z by
    obtain ⟨z, _, read⟩ := proof
    exact ⟨z, read⟩
  refine checked_back_return laws next returned held referent before after output capture reference
    valid old new out oldOk newOk outOk clause ?_
  unfold BackArguments at record
  cases h : d.placed with
  | none => rw [h] at record; exact record
  | some name =>
    rw [h] at record
    obtain ⟨e, y, t, rfl, found, eq, type, op, admitted, writes⟩ := record
    obtain ⟨x, given, argTy, operand, ok⟩ := placed_operand formed args
      (List.mem_cons_of_mem _ List.mem_cons_self) found wf next sub keep
    rw [eq] at argTy operand
    rw [Option.some.inj (type.symm.trans argTy)] at admitted
    refine ⟨e, x, rfl, given, op, admitted, operand, ok, ?_⟩
    rcases writes with ⟨back, writes⟩ | ⟨c, member, unrouted, body⟩
    · refine .inl ⟨back, fun q hq => ?_⟩
      obtain ⟨same, region⟩ := writes q hq
      rw [same]
      exact ⟨passed.held.trans (congrArg some held), target, region⟩
    · have kept := posts c member
      simp only [Ensures.atResult, unrouted, body] at kept
      obtain ⟨entry', _, _, found', live, _⟩ :=
        available_selection (a := false) rfl (available u use)
      rw [Option.some.inj (found'.symm.trans lookup)] at live
      exact .inr (kept_capacity (f := returnFrame σ (ref :: _) result a.store a'.store a'.history)
        rfl lookup held referent live before after kept)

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
theorem call_batches {st : State σ} {info : CallInfo σ} {a' : ArrivalAt σ}
    {prior : SValuation → Prop} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (input : prior v) (covered : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a a' params result)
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
  have checks : CheckedReturns st (callReadMap σ st info).1 info (callReadMap σ st info).2 a' w := by
    intro body member mapped d found holds
    obtain ⟨p, first, record, op, binder, node, resultType, original, image, ordinary, entry, current⟩ :=
      back_occurrence laws found
    refine ⟨image, ?_⟩
    rw [original] at member
    rw [image] at holds
    have order := returned_names formed args
    rw [← order] at first
    cases params with
    | nil => cases first
    | cons ref rest =>
      have eq : ref.name = p := Option.some.inj first
      subst p
      obtain ⟨r, ty, source, named, target, inputs⟩ := back_arguments order record op
      exact checked_return_of_mapping laws wf (CallReads.reads_wf transfersExtend laws wf formed)
        formed returned args res posts sub keep value node resultType selected source named target binder
        member entry current ordinary holds inputs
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
