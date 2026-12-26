import Whitefoot.DescribeProof.Forms.Moving

/-!
# The owners a row moved parts out of end (part L8, #2122)

A row that moved parts out of owners ends, and its strand releases what is left
of each. The acts end the same owners, one after another, and with the last the
arrival holds what the store holds then (`Lagging.releases`). The arrival counts
as valid what the trace after the releases does: a reference the acts left valid
until then was into a part the row took, and the end of the part's owner ends
it.
-/

namespace Kernel

namespace FormsProof

open DescribeProof StateProof DescribeProof.Formed

section Closing

variable {R : Reader} {src : SourceProgram} {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn}
  {pt : SourcePt} {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
  {taken : List Place} {acc : List RowEvent} {s0 final : Store}

/-- The consumption by which a binding ends. -/
abbrev endOf (act : ActId) (c : String) : RowEvent := .access { kind := .consume, place := Place.binding act c } none

/-- Each reference the store `s` holds in a binding of the activation the store
`t` holds there. -/
def KeepsBound (act : ActId) (s t : Store) : Prop :=
  ∀ x held, s.root? (.binding act x) = some held → held.targets.isNone = false → t.root? (.binding act x) = some held

/-- One owner ends. -/
theorem Lagging.release (row : AtRow R src env m prior s f st0 strand fn pt pi rd fuel written)
    (recording : m.record = true) {c ver : String}
    (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ [.write c [] .consumed ver]))
    (lag : Lagging R src m s f st0 acc done a taken s0) (plain : (st0.applyAll done).formal? c = none)
    (at_ : a.place c = some (Place.binding f.readAct c)) (under : ∃ q ∈ taken, q.root = .binding f.readAct c)
    (releases : RowReleases strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc
      (Place.binding f.readAct c))
    (ends : ∃ events ctl, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok final events ctl)
    (keeps : KeepsBound f.readAct final a.store) :
    ∃ b out, ActsTaken (R.setting src) (st0.applyAll done) [.write c [] .consumed ver] a b held out ∧
      Lagging R src m s f st0 (acc ++ [endOf f.readAct c]) (done ++ [.write c [] .consumed ver]) b
        (taken.filter fun q => !decide (q.root = .binding f.readAct c))
        (s0.setRoot (.binding f.readAct c) none) ∧
      b.place = a.place ∧ b.store = a.store.setRoot (.binding f.readAct c) none ∧ KeepsBound f.readAct final b.store := by
  obtain ⟨u, whole⟩ : ∃ u, a.store.root? (.binding f.readAct c) = some (.owned u) := by
    obtain ⟨q, mem, same⟩ := under
    obtain ⟨v, got⟩ := lag.owned q mem
    obtain ⟨u, whole, _⟩ := rel_get?_owned (r := q.root) (path := q.path) got
    exact ⟨u, by rw [← same]; exact whole⟩
  obtain ⟨after, listed⟩ := id edge
  have formed := row.formed _ after listed
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have well := acts_wellFormed row.laws row.wellFormed formed.1
  have known : ((st0.applyAll done).rootVer c).isSome = true := by
    have one := formed.2
    simp only [State.actsFormed, Bool.and_eq_true] at one
    have one := one.1
    simp only [Act.formedIn, Bool.and_eq_true] at one
    have capture := one.1.1.1.1.2
    unfold State.capturePath State.versionType at capture
    rw [Bool.and_eq_true] at capture
    cases here : (st0.applyAll done).rootVer c with
    | none => rw [here] at capture; simp at capture
    | some _ => rfl
  have put : a.store.put (Place.binding f.readAct c) none = some (a.store.setRoot (.binding f.readAct c) none) := rfl
  obtain ⟨b, out, more, store, placed, left⟩ := row.writes.takes s f strand row.ready row.at_ _ (st0.applyAll done) a
    held acc (along.inRow lag.valid edge) (Place.binding f.readAct c) none _
    (fun v _ covers => ⟨whole_place covers plain known at_, rfl⟩) (fun _ => .inr releases) put
  have gone : b.store.root? (.binding f.readAct c) = none := by rw [store, Store.root?_setRoot_self]
  have off : ∀ (q : Place) held, b.store.get? q = some held → held.targets.isNone = false →
      q.root ≠ .binding f.readAct c := by
    intro q held got refers same
    have root := root_of_reference got refers
    rw [same, gone] at root
    cases root
  have keeps' : KeepsBound f.readAct final b.store := by
    intro x held at_ refers
    have before := keeps x held at_ refers
    have ne : (Root.binding f.readAct x) ≠ .binding f.readAct c := by
      intro same
      rw [same, whole] at before
      cases before
      cases refers
    rw [store, Store.root?_setRoot_other _ _ ne]
    exact before
  have valid := (left _ final (.inr ⟨releases, rfl, ends⟩) fun r _ held at_ refers => by
    rw [← store]
    exact keeps' r.1 held at_ refers).1
  have eating : Eating ([.write c [] .consumed ver] : List (Act (R.setting src))) := eating_one rfl
  have comes := row.toAtPoint.comes along edge eating more
  have quiet : OtherSteps.Unbinding
      (⟨s, .access { kind := .consume, place := Place.binding f.readAct c }, m.originOf s, false⟩ : Event) :=
    fun _ _ _ no => nomatch no
  refine ⟨b, out, more, {
    holed := by rw [store]; exact lag.holed.close _ none
    owned := fun q mem => ?owned
    rooted := fun q mem => ?rooted
    placed := fun r mem q at_ held got refers => ?placed
    valid := by rw [State.applyAll_append]; exact valid
    logged := by
      rw [rowTrace_push recording]
      exact (lag.logged.plain (p := Place.binding f.readAct c) (w := none) rfl fun _ no => nomatch no).push _ quiet
    exact := fun r mem q at_ held got refers now => ?exactly }, placed, store, keeps'⟩
  case owned =>
    obtain ⟨mem, away⟩ := List.mem_filter.1 mem
    have away : q.root ≠ .binding f.readAct c := by simpa using away
    rw [store, Store.get?_setRoot_other _ _ away]
    exact lag.owned q mem
  case rooted =>
    obtain ⟨r, inside, p, at_, same⟩ := lag.rooted q (List.mem_filter.1 mem).1
    obtain ⟨r', inside', eq⟩ := acts_roots row.laws well formed.2 eating inside
    exact ⟨r', by rw [State.applyAll_append]; exact inside', p, by rw [placed, eq]; exact at_, same⟩
  case placed =>
    rw [State.applyAll_append] at mem
    obtain ⟨⟨r', mem', eq⟩, at', got', _⟩ := comes r mem q at_ held got refers
    rw [← eq]
    exact lag.placed r' mem' q (by rw [eq]; exact at') held got' refers
  case exactly =>
    rw [State.applyAll_append] at mem
    obtain ⟨⟨r', mem', eq⟩, at', got', kept⟩ := comes r mem q at_ held got refers
    obtain ⟨before, spared⟩ := kept now
    rcases lag.exact r' mem' q (by rw [eq]; exact at') held got' refers before with old | ⟨x, inside, ended⟩
    · obtain ⟨i, last⟩ := lag.last got' refers
      refine .inl (valid_over recording [endOf f.readAct c] acc old last fun e mem => ?_).1
      refine ⟨_, _, List.mem_singleton.1 mem, .inr ⟨rfl, spared _ ?_ ?_⟩⟩
      · show (a.store.root? (.binding f.readAct c)).isSome = true
        rw [whole]
        rfl
      · exact gone
    · by_cases under : x.root = .binding f.readAct c
      · exfalso
        obtain ⟨v, there⟩ := lag.owned x inside
        have none_ : b.store.get? x = none := by
          have root : b.store.root? x.root = none := by rw [under]; exact gone
          exact get?_below (p := ⟨x.root, []⟩) root x.path
        rw [spared x (by rw [there]; rfl) none_] at ended
        cases ended
      · exact .inr ⟨x, List.mem_filter.2 ⟨inside, by simp [under]⟩, ended⟩

/-- The arrival after the end of an owner may count as valid what the trace
does, once no place is taken any more. -/
theorem Lagging.settle {hist : Array Event → (R.setting src).History} (reads : ReadsTrace (R.setting src) hist)
    {c ver : String} {b : ArrivalAt (R.setting src)} {out : SValuation → Prop} {acc' : List RowEvent} {s1 : Store}
    (lag : Lagging R src m s f st0 acc' (done ++ [.write c [] .consumed ver]) b [] s1)
    (plain : (st0.applyAll done).formal? c = none) (known : ((st0.applyAll done).rootVer c).isSome = true)
    (at_ : a.place c = some (Place.binding f.readAct c)) {u : Owned}
    (whole : a.store.root? (.binding f.readAct c) = some (.owned u))
    (roots : ∀ r ∈ (st0.applyAll done).roots, ∃ r' ∈ (st0.applyAll (done ++ [.write c [] .consumed ver])).roots,
      r'.1 = r.1)
    (placed : b.place = a.place) (store : b.store = a.store.setRoot (.binding f.readAct c) none)
    (more : ActsTaken (R.setting src) (st0.applyAll done) [.write c [] .consumed ver] a b held out) :
    ∃ out', ActsTaken (R.setting src) (st0.applyAll done) [.write c [] .consumed ver] a
      { b with history := hist (rowTrace m s acc') } held out' := by
  cases more with
  | cons _ _ _ _ _ _ _ _ here rest =>
    cases rest
    refine ⟨_, taken_one fun v holds covers => ?_⟩
    obtain ⟨batch, fresh, p, h, formal, place, gives, put, same, attributed, apart, typed, after⟩ := here v holds covers
    have is : p = Place.binding f.readAct c := by
      rw [whole_place (coversUnder_supply batch fresh covers) plain known at_] at place
      exact (Option.some.inj place).symm
    subst is
    refine ⟨batch, fresh, _, h, formal, place, gives, put, same, attributed, apart, typed, ?_⟩
    simp only [historyAfter, validAfter, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true,
      beq_iff_eq] at after ⊢
    have gives : h = none := gives
    subst gives
    refine ⟨fun r mem q at' => ?_, .inr fun _ no => nomatch no⟩
    rcases after.1 r mem q at' with same | after
    · exact .inl same
    refine .inr fun held got => ?_
    rcases after held got with owned | after
    · exact .inl owned
    cases refers : held.targets.isNone with
    | true => exact .inl rfl
    | false =>
      refine .inr (Eq.trans ?_ after)
      have ne : q.root ≠ .binding f.readAct c := by
        intro same
        have root := root_of_reference got refers
        rw [same, whole] at root
        cases root
        cases refers
      have got' : b.store.get? q = some held := by rw [store, Store.get?_setRoot_other _ _ ne]; exact got
      obtain ⟨r', mem', eq⟩ := roots r mem
      have at' : b.place r'.1 = some q := by rw [placed, eq]; exact at'
      have root := lag.placed r' mem' q at' held got' refers
      show (R.setting src).refValid (hist (rowTrace m s acc')) q.root = (R.setting src).refValid b.history q.root
      rw [(reads _ _).1, Bool.eq_iff_iff]
      constructor
      · intro valid
        have kept := List.all_eq_true.1 lag.valid r' mem'
        have kept : (!Kernel.refValid (rowTrace m s acc') (.binding f.readAct r'.1) ||
          (R.setting src).refValid b.history (.binding f.readAct r'.1)) = true := kept
        rw [← root, valid] at kept
        exact kept
      · intro valid
        rcases lag.exact r' mem' q at' held got' refers valid with valid | ⟨_, no, _⟩
        · exact valid
        · cases no

theorem write_formal? {st : State (R.setting src)} {root r ver : String} {path : SPath} {wk : WriteKind} :
    (st.write root path wk ver).formal? r = st.formal? r := by
  unfold State.write
  split
  · split
    · have nodes : ∀ (T : State (R.setting src)) name k ty, (T.addNode name k ty).known = T.known ∧
          (T.addNode name k ty).names = T.names := by
        intro T name k ty
        unfold State.addNode
        split <;> exact ⟨rfl, rfl⟩
      unfold State.formal? State.setRoot
      dsimp only
      rw [(nodes _ _ _ _).1, (nodes _ _ _ _).2]
    · rfl
  · rfl

/-- The owners end, one after another, and the arrival has caught up with the
store and the trace. -/
theorem Lagging.releases (row : AtRow R src env m prior s f st0 strand fn pt pi rd fuel written)
    (recording : m.record = true) {hist : Array Event → (R.setting src).History}
    (reads : ReadsTrace (R.setting src) hist) (ver : String → String) (ended : List String) (some_ : ended ≠ [])
    (distinct : ended.Nodup) {held : SValuation → Prop} {done : List (Act (R.setting src))}
    {a : ArrivalAt (R.setting src)} {taken : List Place} {acc : List RowEvent} {s0 : Store}
    (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ ended.map fun c => .write c [] .consumed (ver c)))
    (lag : Lagging R src m s f st0 acc done a taken s0) (plain : ∀ c ∈ ended, (st0.applyAll done).formal? c = none)
    (at_ : ∀ c ∈ ended, a.place c = some (Place.binding f.readAct c))
    (under : ∀ c ∈ ended, ∃ q ∈ taken, q.root = .binding f.readAct c)
    (only : ∀ q ∈ taken, ∃ c ∈ ended, q.root = .binding f.readAct c)
    (releases : ∀ before c after, ended = before ++ c :: after →
      RowReleases strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (acc ++ before.map (endOf f.readAct))
        (Place.binding f.readAct c))
    (ends : ∃ events ctl, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok final events ctl)
    (keeps : KeepsBound f.readAct final a.store) :
    ∃ b out, Along R src m prior s f st0 inputs (done ++ ended.map fun c => .write c [] .consumed (ver c)) b out ∧
      ValidAs m s f.readAct (acc ++ ended.map (endOf f.readAct))
        (st0.applyAll (done ++ ended.map fun c => .write c [] .consumed (ver c))) b ∧
      Holed [] (ended.foldl (fun t c => t.setRoot (.binding f.readAct c) none) s0) b.store ∧ b.place = a.place := by
  induction ended generalizing held done a taken acc s0 with
  | nil => exact (some_ rfl).elim
  | cons c rest ih =>
    have split_ : done ++ (c :: rest).map (fun c => Act.write c [] .consumed (ver c)) =
        done ++ [.write c [] .consumed (ver c)] ++ rest.map fun c => .write c [] .consumed (ver c) := by simp
    have records : acc ++ (c :: rest).map (endOf f.readAct) = acc ++ [endOf f.readAct c] ++ rest.map (endOf f.readAct) := by
      simp
    have first : OnEdge R src f st0 (done ++ [.write c [] .consumed (ver c)]) := by
      rw [split_] at edge
      exact edge.before
    have here := List.mem_cons_self (a := c) (l := rest)
    have released := releases [] c rest rfl
    rw [List.map_nil, List.append_nil] at released
    obtain ⟨b, out, more, lag', placed, store, keeps'⟩ :=
      lag.release row recording along first (plain c here) (at_ c here) (under c here) released ends keeps
    cases rest with
    | nil =>
      have empty : (taken.filter fun q => !decide (q.root = .binding f.readAct c)) = [] := by
        refine List.filter_eq_nil_iff.2 fun q mem => ?_
        obtain ⟨c', inside, root⟩ := only q mem
        rw [List.mem_singleton.1 inside] at root
        simp [root]
      rw [empty] at lag'
      obtain ⟨q, mem, root⟩ := under c here
      obtain ⟨v, got⟩ := lag.owned q mem
      obtain ⟨u, whole, _⟩ := rel_get?_owned (r := q.root) (path := q.path) got
      rw [root] at whole
      obtain ⟨after, listed⟩ := id first
      have formed := row.formed _ after listed
      rw [actsFormed_append, Bool.and_eq_true] at formed
      have well := acts_wellFormed row.laws row.wellFormed formed.1
      have known : ((st0.applyAll done).rootVer c).isSome = true := by
        have one := formed.2
        simp only [State.actsFormed, Bool.and_eq_true] at one
        have one := one.1
        simp only [Act.formedIn, Bool.and_eq_true] at one
        have capture := one.1.1.1.1.2
        unfold State.capturePath State.versionType at capture
        rw [Bool.and_eq_true] at capture
        cases here : (st0.applyAll done).rootVer c with
        | none => rw [here] at capture; simp at capture
        | some _ => rfl
      obtain ⟨out', settled⟩ := lag'.settle reads (plain c here) known (at_ c here) whole (fun r mem => by
        rw [State.applyAll_append]
        exact acts_roots row.laws well formed.2 (eating_one rfl) mem) placed store more
      exact ⟨_, out', along.step settled, fun r _ => (reads _ _).1, lag'.holed, placed⟩
    | cons c' rest =>
      obtain ⟨fresh, distinct'⟩ := List.nodup_cons.1 distinct
      have apart : ∀ x ∈ c' :: rest, Root.binding f.readAct x ≠ .binding f.readAct c := fun x mem same =>
        fresh ((Root.binding.inj same).2 ▸ mem)
      obtain ⟨b', out', along', valid, holed, placed'⟩ := ih (List.cons_ne_nil _ _) distinct' (along.step more)
        (by rw [← split_]; exact edge) lag' (fun x mem => by
          rw [State.applyAll_append]
          exact write_formal?.trans (plain x (List.mem_cons_of_mem _ mem)))
        (fun x mem => by rw [placed]; exact at_ x (List.mem_cons_of_mem _ mem))
        (fun x mem => by
          obtain ⟨q, inside, root⟩ := under x (List.mem_cons_of_mem _ mem)
          exact ⟨q, List.mem_filter.2 ⟨inside, by simp [root, apart x mem]⟩, root⟩)
        (fun q mem => by
          obtain ⟨inside, away⟩ := List.mem_filter.1 mem
          obtain ⟨x, mem, root⟩ := only q inside
          rcases List.mem_cons.1 mem with rfl | mem
          · simp [root] at away
          · exact ⟨x, mem, root⟩)
        (fun before x after eq => by
          have more := releases (c :: before) x after (by rw [eq]; rfl)
          rw [List.map_cons] at more
          rw [List.append_assoc]
          exact more) keeps'
      rw [split_, records]
      exact ⟨b', out', along', valid, holed, placed'.trans placed⟩

end Closing

end FormsProof

end Kernel
