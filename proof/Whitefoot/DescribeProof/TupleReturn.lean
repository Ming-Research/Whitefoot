module

public import Whitefoot.DescribeProof.ResultTaken
public import Whitefoot.DescribeProof.TupleResult

/-!
# A body's results bound to a list of names (part L8, #2187)

The machine writes each result to its own name. The acts bind the packed list
to a name the machine never has, declare each field, and end that name first
(`CallerBack.lists`). Between the two the arrival holds what the machine does
at every other root of the caller, and no reference selects the packed list.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StrandLocal _root_.Kernel.DescribeProof.Formed

/-- Several results are packed in their order. -/
theorem packs_many : ∀ {rs : List Owned}, 2 ≤ rs.length → packResults rs = .agg false 0 (Parts.ofList (rs.map some))
  | [], many => by simp at many
  | [_], many => by simp at many
  | _ :: _ :: _, _ => rfl

/-- A reference a store holds was bound by the trace, so what no valid
reference of the activation selects, none it holds does. -/
theorem logged_off {u : Store} {t : History} (logged : ExitHistory.Logged u t) {act : ActId} {x : Root}
    (away : OwnUnselected t act x) (y : String) (h : Held) (there : u.get? (Place.binding act y) = some h)
    (valid : refValid t (.binding act y) = true) : ∀ q ∈ h.places, q.root ≠ x := by
  intro q mem
  cases targets : h.targets with
  | none =>
    cases h with
    | owned => cases mem
    | ref | range => cases targets
  | some ts =>
    obtain ⟨i, _, last, _⟩ := logged (.binding act y) h ts there targets
    have sel : q ∈ ts ∨ q ∈ h.support.places := by
      have := List.mem_append.1 mem
      rwa [targets] at this
    exact away y i ts h.support last valid q sel

variable {R : Reader} {src : SourceProgram} {m atEnd : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g k : Frame SourcePt} {holding : List ObjId} {start : History}
  {a : ArrivalAt (R.setting src)} {empty : List Place} {rs : List Owned}

/-- Several results bound to their names: the packed list stands at the name
`tmp` only while its fields are read. -/
theorem CallerBack.lists {st : State (R.setting src)} {info : CallInfo (R.setting src)} {tmp whole : String}
    {val new root : String → String} {l : List (String × String)}
    (back : CallerBack R src m atEnd s f g k holding start (callContinuation (R.setting src) st info) a empty
      (l.map fun z => Place.binding g.act (root z.2)) rs)
    (reads : ReadsTrace (R.setting src) (R.history src)) (laws : StateLaws (R.setting src))
    (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (acted : (callContinuation (R.setting src) st info).actsFormed
      (.declare tmp tmp info.result whole :: l.flatMap (TupleResult.fieldActs tmp val new root)) = true)
    (named : FormalsNamed (callContinuation (R.setting src) st info)) (plain : referentBinding tmp = none)
    (own : ∀ x, referentBinding (root x) = none) (many : 2 ≤ l.length)
    (fields : ∀ j r x, l[j]? = some (r, x) → ∃ el, (R.setting src).field info.resultTy r = some (j, el))
    {a1 : ArrivalAt (R.setting src)} {args : SValuation → Prop} {result : RootEntry (R.setting src).toRelSetting}
    (typed : ResultEntry (R.setting src) info result) (held : result.held = .owned (packResults rs))
    (temp : ∃ y pos, tmp = binderName y pos) (none_ : m.store.root? (.binding g.act tmp) = none)
    (away : OwnUnselected m.trace g.act (.binding g.act tmp))
    (awayEnd : OwnUnselected atEnd.trace g.act (.binding g.act tmp))
    {taken late gone : List (Act (R.setting src))} (ends_ : taken ++ late = .leave tmp :: gone)
    (each : ∀ act ∈ gone, ∃ y pos, act = .leave (binderName y pos) ∧
      Unselected start (.binding g.act (binderName y pos)))
    (follow : ∀ v, FromCall st info a1 a result.held args v →
      CoversUnder (R.setting src) (callContinuation (R.setting src) st info) a v →
        versionsFollow (R.setting src) (callContinuation (R.setting src) st info) v a = true)
    (slots : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = []) :
    let S := callContinuation (R.setting src) st info
    let first : List (Act (R.setting src)) :=
      .declare tmp tmp info.result whole :: l.flatMap (TupleResult.fieldActs tmp val new root)
    ∃ b out, ActsTaken (R.setting src) S (first ++ taken) a b (FromCall st info a1 a result.held args) out ∧
      a.sameBut b ∧ Arrivals.TakenResult R src m prior s f (S.applyAll (first ++ taken)).readMeasures late b out := by
  intro S first
  have size : rs.length = l.length := by
    have eq := back.size fun nil => by
      rw [List.map_eq_nil_iff.1 nil] at many
      simp at many
    rwa [List.length_map] at eq
  have w := Extend.wellFormed_iff.1 (Extend.callContinuation_wf laws (Extend.wellFormed_iff.1 wf) formed).2.wellFormed
  -- The names are new to the state after the call, and are not `tmp`.
  obtain ⟨decl, rest⟩ := RootTypes.formed_cons acted
  have tmpNew := OwnWriteTaken.declared_new decl
  obtain ⟨_, _, _, roots, _⟩ := declare_state decl
  have newOld : ∀ z ∈ l, ∀ r ∈ S.roots, r.1 ≠ root z.2 := fun z hz r hr =>
    TupleResult.fields_new laws l (Extend.perform_addsWF laws w _ decl).2 rest z hz r (by
      rw [show (S.perform (.declare tmp tmp info.result whole)).roots = _ from roots]
      exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hr, bne_iff_ne.2 (tmpNew r hr)⟩))
  have before : ∀ p : Place, KeptRoot s holding k.act p.root → (∀ z ∈ l, p.root ≠ .binding g.act (root z.2)) →
      a.store.get? p = atEnd.store.get? p := by
    intro p read off
    rw [← emptied_apart empty a.store (q := p) (fun q hq => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (back.sub q hq)
      exact ov_overlaps_of_root (Ne.symm (off z hz)))]
    exact back.kept.get? p.path read
  have placeOff : ∀ r ∈ S.roots, ∀ p, a.place r.1 = some p → ∀ z ∈ l, p.root ≠ .binding g.act (root z.2) := by
    intro r mem p loc z hz eq
    rw [back.whole r mem p loc (.inl ⟨_, eq⟩)] at eq
    exact newOld z hz r mem (Root.binding.inj eq).2
  have last : RefsLast S g.act atEnd.trace a := by
    intro r mem p loc h there refers
    have old := (before p (back.placed r mem p loc) (placeOff r mem p loc)).symm.trans there
    obtain rfl := back.whole r mem p loc (.inr ⟨h, old, refers⟩)
    refine ⟨rfl, fun _ => ?_⟩
    cases ts : h.targets with
    | none => rw [ts] at refers; cases refers
    | some xs =>
      obtain ⟨i, _, bound, _⟩ := back.loggedEnd (.binding g.act r.1) h xs old ts
      exact ⟨i, bound⟩
  have initial : TupleResult.Stands (R.history src) g.act S a atEnd.trace (FromCall st info a1 a result.held args) :=
    { wf := w.wellFormed
      rooted := ResultDeclaration.call_rooted laws wf formed
      named := named
      own := back.named
      mine := fun r mem p loc at_ => back.whole r mem p loc (.inl at_)
      history := back.history
      last := last
      follow := follow }
  -- The machine's trace ends the callee's scope, then writes each result.
  obtain ⟨M, o, o', trace⟩ := back.trace
  obtain ⟨ends, es, now, endsAway, kinds⟩ : ∃ ends es : List Event,
      m.trace = atEnd.trace ++ ends.toArray ++ es.toArray ∧ (∀ e ∈ ends, EvApart (KeptRoot s holding k.act) e) ∧
        es.map (·.kind) = l.map fun z => TupleResult.writes g.act (root z.2) := by
    refine ⟨(activationEnd M k.act).map fun x => ⟨s, x, o, false⟩,
      (((l.map fun z => Place.binding g.act (root z.2)).zip (rs.map Held.owned)).map fun x =>
        EvKind.access { kind := .write, place := x.1 }).map fun x => ⟨s, x, o', false⟩, ?_, ends_apart, ?_⟩
    · rw [trace]
      apply Array.ext'
      simp [Creation.appendEvents]
    · refine (write_kinds _ rs (by rw [List.length_map]; exact size)).trans ?_
      rw [List.map_map] <;> rfl
  obtain ⟨b, mid, took, stands, alike, stored, after⟩ := TupleResult.tuple_taken (Z := KeptRoot s holding k.act)
    (a1 := a1) laws reads wf formed typed (held.trans (congrArg Held.owned (packs_many (by omega)))) plain own size
    fields acted initial back.kept_own endsAway (fun r mem loc h there valid q hq => by
      have old := (before (Place.binding g.act r.1) (back.kept_own r.1) fun z hz eq =>
        newOld z hz r mem (Root.binding.inj eq).2).symm.trans there
      exact ⟨back.withinEnd r.1 h old valid q hq, logged_off back.loggedEnd awayEnd r.1 h old valid q hq⟩) kinds
  rw [← now] at stands
  -- At every root of the caller but `tmp` the arrival holds what the machine does.
  let Z : Root → Prop := fun r => KeptRoot s holding k.act r ∧ r ≠ .binding g.act tmp
  have written := bindings_written (ds := l.map fun z => Place.binding g.act (root z.2)) (rs := rs)
    (fun d mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      rfl) back.sub back.kept back.size back.puts
  have same : SameOn Z b.store m.store := by
    rw [stored]
    refine ⟨fun r hr => (written.root r hr.1).trans
      (putBindings_alike _ _ (Store.root?_setRoot_other _ _ hr.2).symm), fun x y hr => ?_⟩
    have acts := written.act x y hr.1
    rw [putBindings_acts] at acts ⊢
    exact acts
  have near : ∀ r ∈ (S.applyAll first).roots, r.1 ≠ tmp → ∀ p, a.place r.1 = some p → Z p.root ∧
      ∀ h, m.store.get? p = some h → h.targets.isNone = false → p = Place.binding g.act r.1 := by
    intro r mem ne p loc
    have stands_ : (∃ r' ∈ S.roots, r'.1 = r.1) ∨ a.place r.1 = some (Place.binding g.act r.1) := by
      rcases after r mem with old | is | ⟨x, is⟩
      · exact .inl old
      · exact absurd is ne
      · exact .inr (by rw [is]; exact back.named _ (own x))
    rcases stands_ with ⟨r', old, name⟩ | mine
    · rw [← name] at loc ne ⊢
      refine ⟨⟨back.placed r' old p loc, fun eq => ?_⟩, back.wholeNow r' old p loc⟩
      rw [back.whole r' old p loc (.inl ⟨_, eq⟩)] at eq
      exact ne (Root.binding.inj eq).2
    · obtain rfl := Option.some.inj (mine.symm.trans loc)
      exact ⟨⟨back.kept_own _, fun eq => ne (Root.binding.inj eq).2⟩, fun _ _ _ => rfl⟩
  have valid : ∀ r : String × String, (R.setting src).refValid b.history (.binding g.act r.1) =
      refValid m.trace (.binding g.act r.1) := fun r => by
    rw [stands.history]
    exact (reads _ _).1
  have holds : ∀ r ∈ (S.applyAll first).roots, ∀ p, b.place r.1 = some p → ∀ v, m.store.get? p = some v →
      b.store.get? p = some v ∧ ((R.setting src).refValid b.history p.root = true →
        ∀ q ∈ heldPlaces v, b.store.get? q = m.store.get? q) := by
    intro r mem p loc v there
    rw [alike.2.1] at loc
    by_cases is : r.1 = tmp
    · rw [is] at loc
      obtain rfl := Option.some.inj ((back.named tmp plain).symm.trans loc)
      cases (none_.symm.trans there : (none : Option Held) = some v)
    · obtain ⟨z, own_⟩ := near r mem is p loc
      refine ⟨(same.get? p.path z).symm.trans there, fun ok q hq => ?_⟩
      have refers : v.targets.isNone = false := by
        cases v with
        | owned _ => cases hq
        | ref | range => rfl
      obtain rfl := own_ v there refers
      have ok : refValid m.trace (.binding g.act r.1) = true := (valid r).symm.trans ok
      have hq : q ∈ v.places := List.mem_append_left _ (by cases v <;> exact hq)
      exact (same.get? q.path ⟨back.within r.1 v there ok q hq, logged_off back.logged away r.1 v there ok q hq⟩).symm
  have all : AllLeave gone := fun x mem => by
    obtain ⟨_, _, eq, _⟩ := each x mem
    exact ⟨_, eq⟩
  obtain ⟨out, took', landed⟩ := Arrivals.finish (prior := prior) (S := S.applyAll first) (b := b) (taken := taken)
    (late := late) reads laws stands.wf stands.named (by rw [back.own]; exact fun r _ => valid r)
    (by rw [back.own]; exact stands.last) holds same (fun c => ⟨kept_constant c, fun eq => nomatch eq⟩)
    (fun r mem p loc => by
      rw [alike.2.1] at loc
      rw [← State.applyAll_append, ends_] at mem
      have left := mem_leave.1 (Formed.leaves_roots all (S := (S.applyAll first).leave tmp) r mem)
      exact (near r left.1 left.2 p loc).1)
    (fun x mem => by
      rw [ends_] at mem
      rcases List.mem_cons.1 mem with rfl | mem
      · obtain ⟨y, pos, eq⟩ := temp
        refine ⟨y, pos, congrArg Act.leave eq, ?_, ?_⟩
        · rw [alike.2.1, back.own, ← eq]
          exact back.named tmp plain
        · rw [back.own, ← eq]
          exact away
      · obtain ⟨y, pos, eq, off⟩ := each x mem
        refine ⟨y, pos, eq, ?_, back.unselected (by rw [back.own]; exact off)⟩
        rw [alike.2.1, back.own]
        exact back.named _ (binder_own y pos))
    stands.follow (fun _ _ v _ => by
      rw [slots]
      rfl)
  rw [← State.applyAll_append] at landed
  exact ⟨b, out, took.append took', alike, landed⟩

end Kernel.DescribeProof
