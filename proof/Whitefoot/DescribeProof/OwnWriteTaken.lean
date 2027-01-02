module

public import Whitefoot.ExchangeDestination
public import Whitefoot.DescribeProof.OwnWriteApart
public import Whitefoot.DescribeProof.OwnWriteHistory
public import Whitefoot.DescribeProof.RootTypes.Proved
public import Whitefoot.OwnProofs.ConstantsKept
public import Whitefoot.SyntaxProof.ReferentOperand

/-!
# A row's own write is taken (part L8, #2010)

The act of a write of the function's own, or of a declaration, is taken into the store
with that write (`ActTaken`), at an arrival part of the way along the edge of the row
(`change_taken`). Its place and content are the hypotheses of `WritesTake.takes`, and
so is what the row's access and the walk before it say of the reference. The rest is
proved: that the write is attributed to the row and is apart from what the other roots
read (`OwnWriteApart.lean`), that a new binding's place is fresh (`declared_fresh`), that
no named constant changes (`makes_no_constant`), and which references the arrival after
it counts as valid (`OwnWriteHistory.lean`). That what the state then observes is typed
is a hypothesis here, which `OwnWriteTyped.lean` gives.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.OwnWriteTaken

open StateProof RootsMade FormalsApart OwnWriteApart OwnWriteHistory

/-! ## The access of the row -/

theorem advance_no_constant {P : Type} {r : StrandReach} {row next : Row P} {s t : Store} {x : Access}
    {added : List RowEvent} (move : RowAdvance r row s x added next t) (kind : x.kind ≠ .read) :
    x.place.root.isConstant = false := by
  cases move with
  | read ha _ _ => exact absurd (congrArg Access.kind ha) kind
  | consume _ hd _ _ => exact ConstantsKept.Access.defined_not_constant hd kind
  | write _ hd _ => exact ConstantsKept.Access.defined_not_constant hd kind
  | claim _ hd _ _ _ => exact ConstantsKept.Access.defined_not_constant hd kind

theorem change_access (p : Place) (h : Option Held) : ∃ x : Access,
    RowEvent.accesses (changeRecords p h) = [x] ∧ x.place = p ∧ x.kind ≠ .read := by
  cases h with
  | none => exact ⟨_, rfl, rfl, by simp⟩
  | some v =>
    refine ⟨{ kind := .write, place := p }, ?_, rfl, by simp⟩
    unfold changeRecords RowEvent.ofWrite
    dsimp only
    split <;> rfl

/-- A row leaves a value at no named constant. -/
theorem makes_no_constant {P : Type} {r : StrandReach} {start : Row P} {initial t : Store} {acc : List RowEvent}
    {p : Place} {h : Option Held} (makes : RowMakes r start initial acc p h t) (value : h.isSome = true) :
    p.root.isConstant = false := by
  rcases makes with ⟨_, _, x, _, _, move⟩ | ⟨_, none_, _⟩
  · obtain ⟨y, one, place, kind⟩ := change_access p h
    have eq := move.one_access.symm.trans one
    cases eq
    rw [← place]
    exact advance_no_constant move kind
  · rw [none_] at value
    cases value

section Act

variable {σ : StateSetting}

theorem kept_constants {s t : Store} {p : Place} {h : Option Held} (put : s.put p h = some t)
    (root : p.root.isConstant = false) : ConstantsKept σ.toRelSetting s t :=
  fun x _ _ _ => (ConstantsKept.Store.put_consts put root x).symm

/-- The event of a write is that of what it leaves. -/
theorem event_of {st : State σ} {memo : List (String × Option Held)} {h : Option Held} {w : WriteKind} {p : Place}
    (gives : WriteGives st memo h w) (known : w ≠ .effect) : w.event p = changeEvent p h := by
  cases w with
  | value x =>
    obtain ⟨y, eq⟩ := Option.isSome_iff_exists.mp gives.2
    rw [eq]
    rfl
  | effect => exact absurd rfl known
  | consumed =>
    have none_ : h = none := gives
    rw [none_]
    rfl

/-- What a write of the function's own leaves is of the type of its place. -/
def _root_.Kernel.Act.Leaves (st : State σ) (h : Option Held) : Act σ → Prop
  | .write root path _ _ => LeavesTyped σ (st.versionType root path) h
  | .through ref path _ _ => LeavesTyped σ (((st.tyOf (st.canon ref)).bind σ.referent).bind (pathTy σ · path)) h
  | _ => True

/-- An act that says of what type the value it writes is writes a known value. -/
theorem known_of_typed {st : State σ} {base ver : String} {path : SPath} {w : WriteKind}
    (typed : (Act.write base path w ver : Act σ).WritesTyped st ∨ (Act.through base path w ver : Act σ).WritesTyped st) :
    w ≠ .effect := by
  rintro rfl
  exact typed.elim id id

end Act

/-! ## The act is taken -/

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {i j : Nat}
  {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy} {n : Nat} {o : OverlapAt R.BodyTy}
  {rt : Root → Option R.BodyTy} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}

theorem unreferred (wf : st.WellFormed = true) (sep : Separate st a) {r : String} (own : referentBinding r = none) :
    st.formal? r = none := by
  rw [Iterations.formal?_known wf]
  cases known : st.known.lookup r with
  | none => rfl
  | some d =>
    rw [sep.named r d known, referentBinding_referentName] at own
    cases own

theorem declared_new {σ : StateSetting} {S : State σ} {y root x ver : String}
    (formed : (Act.declare y root x ver : Act σ).formedIn S = true) :
    ∀ r ∈ S.roots, r.1 ≠ root := by
  have fresh : (S.fresh ver && S.placementFresh root && S.readsVal x) = true := formed
  simp only [Bool.and_eq_true] at fresh
  have gone : S.roots.lookup root = none := (placementFresh_parts fresh.1.2).1
  intro r mem e
  have off := List.lookup_eq_none_iff.mp gone r mem
  simp [e] at off

/-- A new binding of the function's own has a place no root of the state overlaps. -/
theorem declared_fresh (reach : ParametersReach R w src m prior s f body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    (placed : RootsPlaced R src m prior s f a) {root : String} (own : referentBinding root = none)
    (new : ∀ r ∈ st.roots, r.1 ≠ root) {p : Place} (at_ : a.place root = some p) : FreshPlacement st a p := by
  intro r mem q hq
  refine FormalsApart.apart_of_root ?_
  cases ref : referentBinding r.1 with
  | some x => exact (value_state reach outside placed own ref at_ hq).symm
  | none =>
    rw [value_place placed ref] at hq
    rw [value_place placed own] at at_
    cases hq
    cases at_
    exact fun same => new r mem (Root.binding.inj same).2

theorem change_act (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {act : Act (R.setting src)} {held : SValuation → Prop} (on : OnEdge R src m prior s f [act] st a held)
    (placed : RootsPlaced R src m prior s f a) (known : act.WritesTyped st) {v : SValuation} (hv : held v)
    (cover : CoversUnder (R.setting src) st a v) {p : Place} {h : Option Held} (at_ : WrittenAt st v a p h act)
    (stands : WriteStands st v a act) {store : Store} (put : a.store.put p h = some store)
    (leaves : act.Leaves st h) (constant : act.writes = true → h.isSome = true → p.root.isConstant = false)
    {a1 : ArrivalAt (R.setting src)} (stored : a1.store = store) (entry : a1.entry = a.entry)
    (place : a1.place = a.place) (took : a1.took = a.took) (unmarked : a1.saved = none)
    (typed : StoreTyped (R.setting src) (st.perform act) a1)
    (after : historyAfter st a a1 p h (changeEvent p h) = true) : ActTaken (R.setting src) st v a a1 act := by
  have laws := K.premises.laws
  obtain ⟨wf, formed, sep, _⟩ := trail_on K outside on ⟨v, hv⟩
  simp only [State.actsFormed, Bool.and_true] at formed
  subst stored
  cases act with
  | write root path wk ver =>
    obtain ⟨own, _⟩ := stands
    have none_ := unreferred wf sep own
    obtain ⟨_, p0, _, _, hp0, root_⟩ := written_root laws wf cover formed at_ (r := root) rfl put
    have attributed : attributedWrite st a root p true = true := by simp only [attributedWrite, none_]
    refine ⟨p, h, by simp only [formalValid, none_, Option.all_none], at_.1, at_.2, put, ⟨entry, place, took,
      kept_constants put ?_⟩, attributed, write_apart K outside on placed hv cover rfl at_ rfl put attributed, typed, ?_,
      by simp only [leadsAlike, none_, Option.isNone_none, Bool.true_or], leaves,
      markKept_none unmarked, fun _ => unmarked⟩
    · rw [value_place placed own] at hp0
      cases hp0
      rw [root_]
      rfl
    · rw [event_of at_.2 (known_of_typed (.inl known))]
      exact after
  | through ref path wk ver =>
    obtain ⟨kind, valid, resolves, _⟩ := stands
    obtain ⟨⟨t, only, goes⟩, gives⟩ := at_
    have at_ : WrittenAt st v a p h (.through ref path wk ver) := ⟨⟨t, only, goes⟩, gives⟩
    have into : WritesInto st v t.root (Act.through ref path wk ver : Act (R.setting src)) := ⟨t, only, rfl⟩
    have among : t ∈ (st.targetsOf st.nodes.length ref).filter
        (RefTarget.selected v (evalAll (R.setting src) v st)) := by
      rw [only]
      exact List.mem_singleton.2 rfl
    obtain ⟨listed, selected⟩ := List.mem_filter.1 among
    have wrote := known_of_typed (.inr known)
    have value : h.isSome = true := by
      cases wk with
      | value x => exact gives.2
      | effect => exact absurd rfl wrote
      | consumed => exact absurd rfl kind
    have attributed := attributed_through K on hv cover wf formed at_ into put
    refine ⟨t, p, h, listed, selected, only, .inl valid, goes, gives, put,
      ⟨entry, place, took, kept_constants put (constant rfl value)⟩, attributed,
      write_apart K outside on placed hv cover rfl at_ into put attributed, typed, ?_, resolves.write, leaves,
      markKept_none unmarked, fun _ => unmarked⟩
    rw [event_of gives wrote]
    exact after
  | declare y root x ver =>
    obtain ⟨own, at_p, value, some_⟩ := at_
    have place_ := (value_place placed own).symm.trans at_p
    cases place_
    have new := declared_new formed
    refine ⟨Place.binding f.readAct root, by rw [place]; exact at_p, by rw [← value]; exact put, entry, took,
      fun r _ => by rw [place],
      kept_constants put rfl, declared_fresh K.reach outside placed own new at_p, typed, ?_, rfl,
      fun q at_q => Option.some.inj (at_p.symm.trans at_q), unmarked⟩
    obtain ⟨z, eq⟩ := Option.isSome_iff_exists.mp some_
    rw [← value]
    rw [eq] at after ⊢
    exact after
  | _ => exact at_.elim

/-- The roots of the state after the act were there before it, but for the one it
declares. -/
theorem change_older (laws : StateLaws (R.setting src)) (wf : st.WellFormed = true)
    {act : Act (R.setting src)} (formed : act.formedIn st = true) (placed : RootsPlaced R src m prior s f a)
    {v : SValuation} (cover : CoversUnder (R.setting src) st a v) {p : Place} {h : Option Held}
    (at_ : WrittenAt st v a p h act) {store : Store} (put : a.store.put p h = some store) :
    ∀ r ∈ (st.perform act).roots, p ≠ ⟨.binding f.readAct r.1, []⟩ → ∃ u, (r.1, u) ∈ st.roots := by
  have writing : ∀ r0, WritesInto st v r0 act → ∀ r ∈ (st.perform act).roots, ∃ u, (r.1, u) ∈ st.roots := by
    intro r0 into r mem
    obtain ⟨_, old, _, _, _, _, _, _, W⟩ := written_wrote laws wf cover formed at_ into put
    by_cases same : r.1 = r0
    · exact ⟨old, by rw [same]; exact mem_of_lookup _ W.rootVer⟩
    · obtain ⟨u, mem, _⟩ := W.others r mem same
      exact ⟨u, mem⟩
  cases act with
  | write root path wk ver => exact fun r mem _ => writing root rfl r mem
  | through ref path wk ver =>
    obtain ⟨⟨t, only, _⟩, _⟩ := at_
    exact fun r mem _ => writing t.root ⟨t, only, rfl⟩ r mem
  | declare y root x ver =>
    obtain ⟨own, at_p, _⟩ := at_
    intro r mem ne
    obtain ⟨_, _, _, roots, _⟩ := declare_state formed
    rw [roots] at mem
    rcases List.mem_cons.1 mem with eq | mem
    · refine absurd ?_ ne
      rw [value_place placed own] at at_p
      cases at_p
      rw [eq]
      rfl
    · exact ⟨r.2, (List.mem_filter.1 mem).1⟩
  | _ => exact at_.elim

/-- The state places no root at a saved parameter of this activation, and the
bindings whose validity the next state reads have other names too. -/
theorem saved_apart (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {act : Act (R.setting src)} {held : SValuation → Prop} (on : OnEdge R src m prior s f [act] st a held)
    (placed : RootsPlaced R src m prior s f a) :
    (∀ r ∈ (st.perform act).roots, ∀ x, r.1 ≠ entryName x) ∧
      ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q → ∀ x, Root.binding f.readAct (entryName x) ≠ q.root := by
  obtain ⟨st0, _, before, after, _, edge, rfl, _, _⟩ := on
  have free := RootTypes.transfer_off_entry R src K.premises.accepts K.premises.reads K.premises.laws
    (before ++ [act]) after edge
  rw [State.applyAll_append] at free
  refine ⟨free, ?_⟩
  rw [List.append_assoc] at edge
  have old := RootTypes.transfer_off_entry R src K.premises.accepts K.premises.reads K.premises.laws
    before ([act] ++ after) edge
  intro r mem q hq x
  have apart : Root.binding f.readAct (entryName x) ≠ (Place.binding f.readAct r.1).root :=
    fun eq => old r mem x (Root.binding.inj eq).2.symm
  cases ref : referentBinding r.1 with
  | none =>
    rw [value_place placed ref] at hq
    cases hq
    exact apart
  | some y =>
    rcases state_place K.reach outside placed ref hq with ⟨_, eq⟩ | eq | out
    · rw [eq]
      exact nofun
    · rw [eq]
      exact apart
    · exact FormalsApart.own_apart (r := entryName x) out

/-- Choose the new history from the actual arrival and the row records.
This part does not use the validity of the reference authorizing the edit. -/
theorem change_arrival (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    (ready : Ready m s f) {strand : Strand SourcePt} (found : m.strand? s = some strand)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {act : Act (R.setting src)} {held : SValuation → Prop} {acc : List RowEvent}
    (row : InRow R src m prior s f acc [act] st a held)
    {p : Place} {h : Option Held} {store : Store}
    (written : ∀ v, held v → CoversUnder (R.setting src) st a v → WrittenAt st v a p h act)
    (put : a.store.put p h = some store) :
    ∃ a1 : ArrivalAt (R.setting src), a1.store = store ∧ a1.entry = a.entry ∧ a1.place = a.place ∧
      a1.took = a.took ∧ a1.saved = none ∧
      (∀ v, held v → CoversUnder (R.setting src) st a v → historyAfter st a a1 p h (changeEvent p h) = true) ∧
      ∀ t, RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p h t →
        KeepsReferences (st.perform act) f.readAct t store →
        ValidOn m s f.readAct acc (changeRecords p h) st a (st.perform act) a1 := by
  obtain ⟨on, valid, placed⟩ := row
  have reads := K.premises.validity
  let now : Root → Bool :=
    Kernel.refValid (m.emit s ((acc ++ changeRecords p h).map RowEvent.toEvKind)).trace
  let roots : List Root := (st.perform act).roots.map fun r => .binding f.readAct r.1
  let saved : List Root := (st.perform act).roots.map fun r => .binding f.readAct (entryName r.1)
  have saved_mem : ∀ r ∈ (st.perform act).roots, Root.binding f.readAct (entryName r.1) ∈ saved :=
    fun r mem => List.mem_map.2 ⟨r, mem, rfl⟩
  have among : ∀ r ∈ (st.perform act).roots, Root.binding f.readAct r.1 ∈ roots :=
    fun r mem => List.mem_map.2 ⟨r, mem, rfl⟩
  by_cases some_ : ∃ v, held v ∧ CoversUnder (R.setting src) st a v
  · obtain ⟨v0, hv0, cover0⟩ := some_
    have placed := placed v0 hv0 cover0
    obtain ⟨wf, formed, _, _⟩ := trail_on K outside on ⟨v0, hv0⟩
    simp only [State.actsFormed, Bool.and_true] at formed
    have record := recording K.premises ready found
    obtain ⟨names, places⟩ := saved_apart K outside on placed
    have off : ∀ r ∈ roots, r ∉ saved := by
      intro r mem inSaved
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mem
      obtain ⟨x, _, eq⟩ := List.mem_map.1 inSaved
      exact names y hy x.1 (Root.binding.inj eq).2.symm
    have apart : ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q → q.root ∉ saved := by
      intro r mem q hq inSaved
      obtain ⟨x, _, eq⟩ := List.mem_map.1 inSaved
      exact places r mem q hq x.1 eq
    obtain ⟨H, after, chosen, entries⟩ := history_chosen reads st a p h now roots saved off apart
      (fun x value refers whole => by
        unfold now
        rw [emit_more record]
        exact change_here value refers whole)
    refine ⟨{ a with store := store, history := H, saved := none }, rfl, rfl, rfl, rfl, rfl,
      fun _ _ _ => after _ rfl, fun t row keeps => ?_⟩
    · exact validOn_of_change record (t := t) put keeps
        (makes_recorded K.premises K.attempts ready found row)
        (change_older K.premises.laws wf formed placed cover0 (written v0 hv0 cover0) put) valid
        (fun r mem => entries _ (saved_mem r mem)) fun r mem => chosen _ (among r mem)
  · obtain ⟨T, holds⟩ := FormsProof.trace_of_valid now (roots ++ saved)
    have same : ∀ r ∈ (st.perform act).roots,
        (R.setting src).refValid (R.history src T) (.binding f.readAct r.1) = now (.binding f.readAct r.1) :=
      fun r mem => (reads T _).1.trans (holds _ (List.mem_append_left _ (among r mem)))
    refine ⟨{ a with store := store, history := R.history src T, saved := none }, rfl, rfl, rfl, rfl, rfl,
      fun v hv cover => (some_ ⟨v, hv, cover⟩).elim,
      fun t _ _ => ⟨?_, (fun _ => same), fun _ r mem =>
        (reads T _).1.trans (holds _ (List.mem_append_right _ (saved_mem r mem)))⟩⟩
    unfold ValidWith keepsValid
    refine List.all_eq_true.mpr fun r mem => ?_
    have same := same r mem
    show (!now (.binding f.readAct r.1) || (R.setting src).refValid (R.history src T) (.binding f.readAct r.1)) = true
    rw [same, Bool.not_or_self]

/-- The act is taken into the store with the change, and the arrival after it has the
validity the row's records leave, once what the state then observes is typed. -/
theorem change_taken (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    (ready : Ready m s f) {strand : Strand SourcePt} (found : m.strand? s = some strand)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {act : Act (R.setting src)} {held : SValuation → Prop} {acc : List RowEvent}
    (row : InRow R src m prior s f acc [act] st a held) (known : act.WritesTyped st) {p : Place} {h : Option Held}
    {store : Store} (written : ∀ v, held v → CoversUnder (R.setting src) st a v →
      WrittenAt st v a p h act ∧ WriteStands st v a act ∧ act.Leaves st h)
    (makes : act.writes = true →
      ∃ t, RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p h t)
    (put : a.store.put p h = some store)
    (typed : ∀ v, held v → CoversUnder (R.setting src) st a v → ∀ a1 : ArrivalAt (R.setting src), a1.store = store →
      a1.entry = a.entry → a1.place = a.place → StoreTyped (R.setting src) (st.perform act) a1) :
    ∃ a1 out, ActsTaken (R.setting src) st [act] a a1 held out ∧ a1.store = store ∧ a1.place = a.place ∧
      ∀ t, RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p h t →
        KeepsReferences (st.perform act) f.readAct t store →
        ValidOn m s f.readAct acc (changeRecords p h) st a (st.perform act) a1 := by
  obtain ⟨a1, stored, entry, place, took, unmarked, after, valid⟩ :=
    change_arrival K ready found outside row (fun v hv cv => (written v hv cv).1) put
  have permit : ExchangeOrigin.Permit st act a a1 held := by
    refine .ordinary ?_
    cases act with
    | through => exact fun v hv cover => ⟨(written v hv cover).2.1.2.1, (written v hv cover).2.1.2.2.1⟩
    | _ => trivial
  refine ⟨a1, _, FormsProof.taken_here (fun v hv cover => ?_) permit, stored, place, valid⟩
  obtain ⟨at_, stands, leaves⟩ := written v hv cover
  exact change_act K outside row.1 (row.2.2 v hv cover) known hv cover at_ stands put leaves
    (fun own value => by
      obtain ⟨t, made⟩ := makes own
      exact makes_no_constant made value) stored entry place took unmarked (typed v hv cover a1 stored entry place)
      (after v hv cover)

open ExchangeOrigin

/-- The second write shares the row history, attribution and separation
proof with a normal write. Its input cut retains both actual reads and
the first write. The remaining store typing obligation concerns this
edit at the intermediate store. -/
theorem exchange_taken (K : RowFacts R w permits src env start received m prior s f i j body fn b n o rt)
    (ready : Ready m s f) {strand : Strand SourcePt} (found : m.strand? s = some strand)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {site : Site (R.setting src)} {held : SValuation → Prop} (pending : ExchangeOrigin.Pending site a held)
    {acc : List RowEvent}
    (row : InRow R src m prior s f acc [site.last] site.written a held)
    (known : site.last.WritesTyped site.written)
    (target : ∀ v, held v → CoversUnder (R.setting src) site.written a v →
      ((site.written.tyOf (site.written.canon site.ref)).bind (R.setting src).referent).bind
      (pathTy (R.setting src) · site.right.path) = some site.ty)
    (resolved : ∀ v, held v → CoversUnder (R.setting src) site.written a v →
      ExchangeOrigin.Resolved site.written a v site.ref site.right.path site.q)
    (saved : ∀ v, held v → CoversUnder (R.setting src) site.written a v →
      contentIn (evalAll (R.setting src) v site.written) (site.written.canon (site.name ++ " operand 0")) =
        some (.owned site.x) ∧ ValueTyped site.written v (site.name ++ " operand 0"))
    {t store : Store}
    (made : RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc site.q (some (.owned site.x)) t)
    (kept : KeepsReferences (site.written.perform site.last) f.readAct t store)
    (put : a.store.put site.q (some (.owned site.x)) = some store)
    (typed : ∀ v, held v → CoversUnder (R.setting src) site.written a v →
      ∀ a1 : ArrivalAt (R.setting src), a1.store = store → a1.entry = a.entry → a1.place = a.place →
        StoreTyped (R.setting src) (site.written.perform site.last) a1) :
    ∃ a1 out, ActsTaken (R.setting src) site.written [site.last] a a1 held out ∧
      a1.store = store ∧ a1.place = a.place ∧
      ValidOn m s f.readAct acc (changeRecords site.q (some (.owned site.x))) site.written a
        (site.written.perform site.last) a1 := by
  have written : ∀ v, held v → CoversUnder (R.setting src) site.written a v →
      WrittenAt site.written v a site.q (some (.owned site.x)) site.last ∧
      WriteResolves (R.setting src) site.written v a site.ref ∧
      ValueTyped site.written v (site.name ++ " operand 0") := by
    intro v hv cv
    obtain ⟨content, value⟩ := saved v hv cv
    obtain ⟨at_, resolves, _⟩ := pending.destination hv
      (fun _ _ _ _ _ _ _ _ => (resolved v hv cv).destination) content
    exact ⟨at_, resolves, value⟩
  obtain ⟨a1, stored, entry, place, took, unmarked, after, valid⟩ :=
    change_arrival K ready found outside row (fun v hv cv => (written v hv cv).1) put
  refine ⟨a1, _, pending.finish (last := a1) ?_, stored, place, valid t made kept⟩
  intro v hv cover
  obtain ⟨at_, resolves, value⟩ := written v hv cover
  have edit := put.trans (congrArg some stored.symm)
  refine SecondWrite.of_written at_ known (target v hv cover) value resolves ?_ edit
    ⟨entry, place, took, kept_constants edit (makes_no_constant made rfl)⟩
    (typed v hv cover a1 stored entry place) (after v hv cover) unmarked
  intro tg only
  have into : WritesInto site.written v tg.root site.last := ⟨tg, only, rfl⟩
  obtain ⟨wf, formed, _⟩ := trail_on K outside row.1 ⟨v, hv⟩
  simp only [State.actsFormed, Bool.and_true] at formed
  have attr := attributed_through K row.1 hv cover wf formed at_ into put
  exact ⟨attr, write_apart K outside row.1 (row.2.2 v hv cover) hv cover rfl at_ into put attr,
    (resolved v hv cover).stands⟩

end DescribeProof.OwnWriteTaken
end Kernel
