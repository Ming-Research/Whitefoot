module

public import Whitefoot.DescribeProof.Expressions.LaterReads
public import Whitefoot.DescribeProof.ReferentVersions.Carry
public import Whitefoot.DescribeProof.Expressions.PlaceReads
public import Whitefoot.DescribeProof.Expressions.ExchangeLocated
public import Whitefoot.DescribeProof.Expressions.PlaceCuts
public import Whitefoot.DescribeProof.Expressions.ReadsFound

/-!
# The first operand across a consumption in the second [OP-11]

A subscript may take a binding. The first read witnesses that its own
root survived, and the evaluated subscripts keep their names and values.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs RootTypes

variable {σ : StateSetting}

/-- Every prefix used to check existence is in the one surviving root. -/
theorem Emptied.exists_before {s t : Store} (h : Emptied s t) {p : Place}
    (root : (t.root? p.root).isSome = true) (exists_ : t.placeExists p = true) :
    s.placeExists p = true := by
  have same : t.rootExists p.root = s.rootExists p.root := by
    cases p.root <;> simp [Store.rootExists, h.acts]
  unfold Store.placeExists Store.holds at exists_
  simp only [same, h.same root] at exists_
  exact exists_

private theorem ordinary_root {S : State σ} {v : SValuation} {r : String} {base p : Place} {path : SPath}
    (own : S.formal? r = none) (at_ : v.place r = some base)
    (named : placeUnder σ S v r path = some p) : p.root = base.root := by
  obtain ⟨ver, hv⟩ := Writes.placeAtPath_root named
  unfold placeUnder placeAtPath at named
  rw [at_, hv] at named
  dsimp only at named
  rw [unprojected own] at named
  dsimp only at named
  split at named
  · cases named; rfl
  · split at named
    · obtain ⟨⟨_, _⟩, _, last⟩ := Option.bind_eq_some_iff.1 named
      dsimp only at last
      split at last <;> cases last
      rfl
    · cases named

/-- A changed version would mean this binding was taken, but it still
has a value. No assumption that the offsets were quiet is needed. -/
theorem root_after_operand {act : ActId} {S T : State σ} {s t : Store} {v w : SValuation}
    (after : AfterTaken act S T s t v w) {r : String} {p : Place} {path : SPath}
    (named : placeUnder σ S v r path = some p) (there : (t.root? p.root).isSome = true) :
    placeUnder σ T w r path = some p := by
  have same : T.rootVer r = S.rootVer r := by
    rcases after.roots r with eq | ⟨gone, own, at_⟩
    · exact eq
    · rw [ordinary_root own at_ named, gone] at there
      cases there
  have h := after.carried
  obtain ⟨known, has_⟩ := known_subscripts (placeUnder_indexed named)
  unfold placeUnder at named ⊢
  rw [canonical_alike path fun y mem => h.names y (known y mem), placeAtPath_carried h same has_]
  exact named

/-- A move in a later offset cannot have emptied the root containing the
selected element. Keep the symbolic version of that root, then transport
the physical selection across the actual consumptions. -/
theorem exchange_reference_after {act : ActId} {S T : State σ} {s u : Store} {v w : SValuation}
    (after : AfterTaken act S T s u v w) {ref : String} {tg : RefTarget} {path : SPath} {p : Place}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [tg])
    (place : throughPlace σ S v s ref tg path = some p)
    {g : Held} {ty : σ.Ty} (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (type : (S.tyOf (S.canon ref)).bind σ.referent = some ty)
    (at_ : targetAt σ S v s tg g ty = true) (ordinary : tg.capture ≠ .plain → tg.entriesLength = false)
    (there : (u.root? p.root).isSome = true) :
    (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) = [tg] ∧
      throughPlace σ T w u ref tg path = some p := by
  obtain ⟨e, shape, above⟩ := selected_below (selected_through content type place)
  have mem : e ∈ heldPlaces g := by
    rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, rfl, inside⟩
    · exact List.mem_singleton_self _
    · exact inside
  have root := after.root_after ordinary at_ mem (by rw [← covers_root above]; exact there)
  have ok := targetsOf_ok (wellFormed_iff.1 after.carried.before) S.nodes.length ref tg
    (List.mem_filter.1 (by rw [one]; exact List.mem_singleton_self _)).1
  obtain ⟨_, typed, _⟩ := Option.bind_eq_some_iff.1 type
  refine ⟨(filter_carried after.carried (known_of_content content) (has_of_tyOf typed)).trans one, ?_⟩
  have old := throughPlace_carried after.carried root ok place
  unfold throughPlace at old ⊢
  dsimp only at old ⊢
  obtain ⟨a, ha, old⟩ := Option.bind_eq_some_iff.1 old
  obtain ⟨g', hg, old⟩ := Option.bind_eq_some_iff.1 old
  obtain ⟨ty', ht, old⟩ := Option.bind_eq_some_iff.1 old
  obtain ⟨q, selected, rest⟩ := Option.bind_eq_some_iff.1 old
  have eq : q = p := by
    split at rest
    all_goals
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 rest
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 rest
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 rest
      exact Option.some.inj rest
  subst q
  have sameRoot : u.root? p.root = s.root? p.root := (after.store.roots p.root).resolve_right fun gone => by
    rw [gone] at there
    cases there
  have backed : ∀ ver k, slotBacked ver u p k = slotBacked ver s p k := fun ver k => by
    unfold slotBacked
    rw [sameRoot]
  refine Option.bind_eq_some_iff.2 ⟨a, ha, Option.bind_eq_some_iff.2 ⟨g', hg,
    Option.bind_eq_some_iff.2 ⟨ty', ht, Option.bind_eq_some_iff.2 ⟨p,
      selected_emptied after.store selected there, ?_⟩⟩⟩⟩
  by_cases plain : (tg.capture == .plain) = true
  · rw [ite_eq_left plain] at rest ⊢
    exact rest
  · rw [ite_eq_right plain] at rest ⊢
    obtain ⟨q, found, tail⟩ := Option.bind_eq_some_iff.1 rest
    obtain ⟨⟨a1, k⟩, address, slot⟩ := Option.bind_eq_some_iff.1 found
    dsimp only at slot
    split at slot
    · next held =>
      obtain rfl : a1 = q := Option.some.inj slot
      obtain ⟨_, same, _⟩ := Option.bind_eq_some_iff.1 tail
      have eq : p = a1 := by
        unfold guard at same
        split at same
        · next eq => exact eq
        · cases same
      subst eq
      refine Option.bind_eq_some_iff.2 ⟨p, Option.bind_eq_some_iff.2 ⟨(p, k), address, ?_⟩, tail⟩
      dsimp only
      rw [ite_eq_left (by rw [backed]; exact held)]
    · cases slot

/-- The read after the intervening acts witnesses use of the place
at the end of its own walk. The key evidence identifies the earlier
reference name even if a binding was consumed. -/
theorem exchange_in_use (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true)
    {before : List (Act σ)} (formed : st.actsFormed before = true) (rootless : Formed.Rootless before)
    {l : PlaceAt} {left : String} {i : Act σ} (read : l.reading left = some i)
    (fi : i.formedIn (st.applyAll before) = true) {v : SValuation} {ks : List Place} (keys : l.Keys st v ks)
    {later : List (Act σ)} : l.InUse st (before ++ i :: later) := by
  obtain ⟨path, goes, mem⟩ := reading_goes read
  refine ⟨fun _ root hr => ?_, .inr ⟨i, List.mem_append_right _ List.mem_cons_self, path, mem,
    [], by rw [goes, List.append_nil]⟩, fun root ref through => ?_⟩
  · simp only [PlaceAt.reading, hr, Option.some.injEq] at read
    subst i
    simp only [Act.formedIn, Bool.and_eq_true] at fi
    have capture := fi.1.2
    unfold State.capturePath at capture
    obtain ⟨_, type⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.mp capture).1
    obtain ⟨_, _, ver, ty, _⟩ := versionType_spec type
    obtain ⟨_, ver', _⟩ := rootTyOf_ver (rootTyOf_back laws (wellFormed_iff.1 wf) formed
      rootless (rootTyOf_some ver ty))
    rw [ver']
    rfl
  · have known := reading_known read fi root ref through
    unfold PlaceAt.Keys at keys
    rw [through] at keys
    obtain ⟨_, content, _⟩ := Option.map_eq_some_iff.1 keys
    obtain ⟨n, mem, eq⟩ := node_of_content content
    have type : st.tyOf (st.canon ref) = some n.ty := by
      rw [← eq]
      exact tyOf_of_mem (wf_parts wf).1 mem
    exact placesKnown_before laws wf formed type known

theorem exchange_writable (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {q : PlaceAt} {x ver ref : String} {act : Act σ} (writes : q.writing x ver = some act)
    {before : List (Act σ)} (formed : st.actsFormed before = true)
    (write : act.formedIn (st.applyAll before) = true) (through : q.through = some ref)
    {ty : σ.Ty} (type : st.tyOf (st.canon ref) = some ty) {v : SValuation} {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) :
    t.writable = true := by
  have has_ := has_of_tyOf type
  have kept := RootTypes.keeps_acts laws (wellFormed_iff.1 well) formed
  have names := kept.names.canon (RootTypes.known_of_ty type)
  have wf := FormsProof.acts_wellFormed laws well formed
  have sub : ∀ n ∈ st.nodes, n ∈ (st.applyAll before).nodes := fun n mem =>
    List.mem_of_find?_eq_some (kept.nodes _ _ (node?_of_mem (wf_parts well).1 mem))
  have same := ClauseReads.targets_in well wf sub has_
  have canon : (st.applyAll before).canon ((st.applyAll before).canon ref) =
      (st.applyAll before).canon ref := by
    rw [names]
    exact canon_of_has wf (has_of_sub sub has_)
  rw [FormsProof.targets_canon _ (canon_of_has well has_), ← names, FormsProof.targets_canon _ canon] at same
  simp only [PlaceAt.writing, through, Option.some.injEq] at writes
  subst act
  simp only [Act.formedIn, Bool.and_eq_true, List.all_eq_true] at write
  have mem : t ∈ (st.applyAll before).targetsOf (st.applyAll before).nodes.length ref := by
    rw [same]
    exact (List.mem_filter.1 (one.symm ▸ List.mem_singleton.2 rfl :
      t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)))).1
  exact (write.1.1.1.2 t mem).2.2

/-- The write may be separated from the walk by the other operand, the
two reads and a write. Its formation still checks every original target.
In particular the located operand cannot be the readonly number of entries. -/
theorem exchange_storage (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {a : ArrivalAt σ} {v : SValuation} {q : PlaceAt} {p : KeyedPlace} (reads : q.Reads st a v p)
    {x ver : String} {act : Act σ} (writes : q.writing x ver = some act)
    {before : List (Act σ)} (formed : st.actsFormed before = true)
    (write : act.formedIn (st.applyAll before) = true) : q.Is st a v p.place := by
  rcases reads with is | ⟨_, _, _, _, _, ref, through, t, _, number, found⟩
  · exact is
  obtain ⟨_, _, _, ty, _⟩ := found.number.physical
  obtain ⟨_, type, _⟩ := Option.bind_eq_some_iff.1 ty
  have writable := exchange_writable laws well writes formed write through type found.one
  rw [number] at writable
  cases writable

private theorem quiet_same {st : State σ} {xs : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st xs a b prior out)
    (still : ∀ act ∈ xs, steady act = true)
    (some_ : ∃ v, out v ∧ CoversUnder σ (st.applyAll xs) b v) : b = a := by
  induction xs generalizing st a prior with
  | nil => cases taken; rfl
  | cons one xs ih =>
    obtain ⟨a', mid, head, rest⟩ := taken_split [one] taken
    change ActsTaken σ (st.perform one) xs a' b mid out at rest
    obtain ⟨⟨w, from_, _⟩, _⟩ := acts_back rest some_
    obtain ⟨u, hu, cover, _⟩ := fromAct_keeps (from_one head w from_)
    obtain ⟨_, _, step⟩ := prepare_one head u hu cover
    exact (ih rest (fun act mem => still act (List.mem_cons_of_mem _ mem)) some_).trans
      (ReferentVersions.quiet_arrival (Bool.and_eq_true_iff.mp (still one List.mem_cons_self)).1 step)

/-- Without a consumption, both the arrival and the reference selection
survive the second walk. Check that the first write is formed before
excluding a read of the number of entries. -/
theorem exchange_quiet (laws : StateLaws σ) {st : State σ} {bs : List (Act σ)} {i j c : Act σ}
    {rest : List (Act σ)} (edge : st.WellFormed = true ∧ st.actsFormed (bs ++ i :: j :: c :: rest) = true)
    {rd : ActReads σ} {right left ver : String} {depth : Nat} {second : Tree} {l r : PlaceAt}
    (made : placeActs rd right depth second = some (bs, r)) (ri : l.reading left = some i)
    (wc : l.writing right ver = some c)
    {a b : ArrivalAt σ} {prior out : SValuation → Prop} {p : Place} {ks : List Place}
    (taken : ActsTaken σ st bs a b prior out)
    (found : ∀ u, prior u → CoversUnder σ st a u → Refers l (bs ++ i :: j :: c :: rest) st a u (.ref p ks))
    (noTake : ¬ ∃ root ver, Act.write root [] .consumed ver ∈ bs)
    (there : b.store.placeExists p = true) {v : SValuation} (hv : out v)
    (cover : CoversUnder σ (st.applyAll bs) b v) : l.Is (st.applyAll bs) b v p := by
  have still : ∀ act ∈ bs, steady act = true := by
    intro act mem
    obtain ⟨rootless, how⟩ := (operands_empty rd depth).place _ _ _ made act mem
    rcases how with leaves | ⟨_, root, ver, _, rfl⟩
    · exact Bool.and_eq_true_iff.mpr ⟨quiet_of rootless leaves, (steady_of rootless).2⟩
    · exact (noTake ⟨root, ver, mem⟩).elim
  obtain rfl := quiet_same taken still ⟨v, hv, cover⟩
  obtain ⟨formed, tail⟩ := formed_append edge.2
  obtain ⟨u, hu, before, later⟩ := later_of_acts laws taken edge.1 formed still v hv cover
  obtain ⟨says, keys⟩ := found u hu before p ks rfl
  have use := exchange_in_use (later := j :: c :: rest) laws edge.1 formed (Formed.place_rootless made)
    ri (Bool.and_eq_true_iff.mp tail).1 keys
  have all : st.actsFormed ((bs ++ [i, j]) ++ c :: rest) = true := by
    rw [List.append_assoc]
    exact edge.2
  obtain ⟨prefix_, write⟩ := formed_append all
  exact is_later later (exchange_storage laws edge.1 (says there use) wc prefix_ (Bool.and_eq_true_iff.mp write).1)

/-- Evidence at the two ends of the second walk. A temporary at
the first cut already has its source and inputs from TemporaryResolves.
At the last cut only the current validity, occupancy and typed paths
are needed, since the target and its inputs can be transported. -/
structure ExchangeCuts (l : PlaceAt) (S : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop)
    (T : State σ) (b : ArrivalAt σ) (out : SValuation → Prop) : Prop where
  source : ∀ v, prior v → CoversUnder σ S a v → ∀ ref, l.through = some ref →
    S.holdersOf ref ≠ [] → heldReferenceValid S a v ref = true → ∀ g tr ty,
    contentIn (evalAll σ v S) (S.canon ref) = some g → S.tyOf (S.canon ref) = some tr →
    σ.referent tr = some ty → SelectedSource σ S v a.store ref g ty ∧ TargetKept σ S v ref
  valid : ∀ w, out w → CoversUnder σ T b w → ∀ ref, l.through = some ref → referenceValid T b w ref = true
  paths : ∀ w, out w → CoversUnder σ T b w → ∀ ref, l.through = some ref → T.holdersOf ref = [] →
    ∀ g tr ty, contentIn (evalAll σ w T) (T.canon ref) = some g → T.tyOf (T.canon ref) = some tr →
    σ.referent tr = some ty → ∀ t,
    (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) = [t] →
    targetAt σ T w b.store t g ty = true → ∀ x ∈ g.typedPlaces ty, (ownedAt b.store x.1).isSome = true ∧
      ∃ u ∈ rootSpots σ T w b t, LedFrom σ b.store u.1 u.2 x.1 x.2

/-- The first selection survives even a whole-binding take in the
second operand. A root used by the read may coexist with the reference
used by the write. -/
theorem exchange_across {act : ActId} {S T : State σ} {a b : ArrivalAt σ} {v w : SValuation}
    {prior out : SValuation → Prop} {l : PlaceAt} {p : Place}
    (cuts : ExchangeCuts l S a prior T b out) (hv : prior v) (before : CoversUnder σ S a v)
    (hw : out w) (cover : CoversUnder σ T b w) (after : AfterTaken act S T a.store b.store v w)
    (found : l.Is S a v p) (there : (b.store.root? p.root).isSome = true)
    (writable : ∀ ref, l.through = some ref → ∀ tr, S.tyOf (S.canon ref) = some tr → ∀ t,
      (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t] →
      t.writable = true) : l.Is T b w p := by
  refine ⟨fun root hr => ⟨root_after_operand after (found.1 root hr).1 there, (found.1 root hr).2⟩, ?_⟩
  intro ref through
  obtain ⟨⟨t, one, place⟩, valid, temp⟩ := found.2 ref through
  obtain ⟨g, ty, content, type⟩ := through_held place
  obtain ⟨tr, typed, refers⟩ := Option.bind_eq_some_iff.1 type
  have src : SelectedSource σ S v a.store ref g ty ∧ TargetKept σ S v ref := by
    by_cases empty : S.holdersOf ref = []
    · obtain ⟨u, only, at_, kept, _⟩ := temp empty g tr ty content typed refers
      refine ⟨⟨u, only, at_⟩, fun other chosen => ?_⟩
      rw [only] at chosen
      cases chosen
      exact kept
    · refine cuts.source v hv before ref through empty ?_ g tr ty content typed refers
      rcases Bool.or_eq_true_iff.1 valid with held | tmp
      · exact held
      · exact absurd (temporary_unheld (Bool.and_eq_true_iff.1 tmp).1) empty
  have ordinary : ∀ u, (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [u] →
      u.capture ≠ .plain → u.entriesLength = false := by
    intro u only _
    simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.1 (writable ref through tr typed u only)).1
  obtain ⟨⟨u, only, at_⟩, kept⟩ := src
  have eq : u = t := List.singleton_inj.mp (only.symm.trans one)
  subst u
  refine ⟨⟨t, exchange_reference_after after one place content type at_ (ordinary t one) there⟩,
    cuts.valid w hw cover ref through, ?_⟩
  intro empty h r el value ht he
  have known := known_of_content content
  have has_ := has_of_tyOf typed
  rw [after.carried.names ref known, after.carried.content has_, content] at value
  rw [after.carried.names ref known, after.carried.type has_, typed] at ht
  have eq_ : h = g := Option.some.inj value.symm
  subst h
  have eq_ : r = tr := Option.some.inj ht.symm
  subst r
  have eq_ : el = ty := Option.some.inj (he.symm.trans refers)
  subst el
  obtain ⟨e, shape, over⟩ := selected_below (selected_through content type place)
  have mem : e ∈ heldPlaces g := by
    rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, rfl, inside⟩
    · exact List.mem_singleton_self _
    · exact inside
  obtain ⟨tg, selected, target⟩ := after.source_after known has_ (held := g) (ty := ty) ⟨t, one, at_⟩ ordinary mem
    (by rw [← covers_root over]; exact there)
  refine ⟨tg, selected, target, after.kept_after known has_ kept tg selected, ?_⟩
  exact cuts.paths w hw cover ref through empty g tr ty
    (by rw [after.carried.names ref known, after.carried.content has_]; exact content)
    (by rw [after.carried.names ref known, after.carried.type has_]; exact typed) refers tg selected target

/-- Connect both cuts to the very acts that found the second operand. -/
theorem exchange_first {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn}
    {rd : ActReads (R.setting src)} {pos : SPos} {written : Tree → Tree}
    {K : Walking (R.setting src) SourcePt f.readAct False}
    (given : OperandPremises env start received m prior s f K fn rd pos written)
    {depth : Nat} {second : Tree} {left right ver : String} {l r : PlaceAt}
    {as bs rest : List (Act (R.setting src))} {i j wc : Act (R.setting src)}
    (secondActs : placeActs rd right depth second = some (bs, r))
    (read : l.reading left = some i) (write : l.writing right ver = some wc)
    {st : State (R.setting src)} {a b c : ArrivalAt (R.setting src)} {held mid out : SValuation → Prop}
    {acc es es' : List RowEvent} {p q : Place} {ks ks' : List Place} {next : Row SourcePt}
    (loc : Located R src m prior s f strand l r as bs (i :: j :: wc :: rest) st a b c held mid out acc es es' p q ks ks' next)
    (cuts : ExchangeCuts l (st.applyAll as) b mid ((st.applyAll as).applyAll bs) c out)
    (placed : NamesPlaced rd.names f.readAct ((st.applyAll as).applyAll bs) c out)
    (exists_ : c.store.placeExists p = true) {x : Owned} (got : c.store.get? p = some (.owned x))
    {v : SValuation} (hv : out v) (cover : CoversUnder (R.setting src) ((st.applyAll as).applyAll bs) c v) :
    l.Is ((st.applyAll as).applyAll bs) c v p := by
  obtain ⟨_, _, h⟩ := given.premises
  obtain ⟨wf, formed, last, _, _, u, hu, before, _, after⟩ :=
    operands_after given loc.edge.on loc.second ((operands_empty rd depth).place _ _ _ secondActs) placed hv cover
  have fi := (Bool.and_eq_true_iff.mp last).1
  have there := owned_root (owned_of_get got)
  have used := exchange_in_use (later := j :: wc :: rest) h.laws wf formed (Formed.place_rootless secondActs) read fi
    (loc.refersFirst u hu before p ks rfl).2
  have found := (loc.refersFirst u hu before p ks rfl).1 (after.store.exists_before there exists_) used
  have all : (st.applyAll as).actsFormed ((bs ++ [i, j]) ++ wc :: rest) = true := by
    rw [List.append_assoc]
    exact (loc.edge.on.formed h.accepts h.reads h.laws).2
  obtain ⟨prefix_, tail⟩ := formed_append all
  have ready := (Bool.and_eq_true_iff.mp tail).1
  exact exchange_across cuts hu before hv cover after (exchange_storage h.laws wf found write prefix_ ready)
    there fun _ through _ type _ one => exchange_writable h.laws wf write prefix_ ready through type one

end Kernel.DescribeProof
