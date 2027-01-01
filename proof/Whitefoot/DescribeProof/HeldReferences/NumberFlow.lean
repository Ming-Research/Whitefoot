module

public import Whitefoot.DescribeProof.WaysKept.HostEvents
public import Whitefoot.DescribeProof.HeldReferences.Join
public import Whitefoot.DescribeProof.HeldReferences.Numbers

/-! # A selected number through binding changes and store changes -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ClauseReads Kernel.WaysKept

variable {σ : StateSetting} {st : State σ} {v : SValuation} {s t : Store}
  {x y : String} {q : Place} {ks : List Place} {ty : σ.Ty}

theorem SelectsLength.extend {T : State σ} {w : SValuation} (sel : SelectsLength st v s x q ks ty)
    (wf : st.WellFormed = true) (well : T.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ T.nodes) (formal : ∀ r, T.formal? r = st.formal? r)
    (keeps : KeepsInputs st v w) (took : w.took = v.took)
    (place : ∀ r, (st.rootVer r).isSome = true → w.place r = v.place r) (has : st.has x = true)
    (roots : ∀ tg, (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)) = [tg] →
      ∀ k b, st.rootVer tg.root = some k → st.tyOf k = some b → ∃ k', T.rootVer tg.root = some k' ∧ T.tyOf k' = some b) :
    SelectsLength T w s x q ks ty := by
  obtain ⟨tg, one, length, other, hit⟩ := sel
  obtain ⟨next, alike⟩ := target_move wf wf well (fun _ h => h) sub (fun _ => rfl) formal keeps took
    (place tg.root) has (roots tg one) one hit
  exact ⟨tg, next, length, other, (alike.at_ _ _ _).trans hit⟩

theorem SelectsLength.atJoin {J : State σ} {a : ArrivalAt σ} (sel : SelectsLength st v a.store x q ks ty)
    (wf : st.WellFormed = true) (well : J.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ J.nodes) (formal : ∀ r, J.formal? r = st.formal? r)
    {j : String} (fresh : st.namesJoin j = false) (i : Nat) (has : st.has x = true)
    (roots : ∀ tg, (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)) = [tg] →
      ∀ k b, st.rootVer tg.root = some k → st.tyOf k = some b → ∃ k', J.rootVer tg.root = some k' ∧ J.tyOf k' = some b) :
    SelectsLength J (v.atJoin st a j i) a.store x q ks ty := by
  obtain ⟨tg, one, length, other, hit⟩ := sel
  have mem := (List.mem_filter.mp (show tg ∈ (st.targetsOf st.nodes.length x).filter
    (RefTarget.selected v (evalAll σ v st)) by rw [one]; exact List.mem_cons_self)).1
  have alike := target_alike wf wf well (fun _ h => h) sub (fun _ => rfl) formal
    (Identities.keeps_atJoin fresh v a i) (targetsOf_ok (wellFormed_iff.mp wf) _ _ _ mem)
    (fun _ => rfl) (roots tg one) hit
  exact ⟨tg, (selected_atJoin wf well sub fresh i v a has).trans one, length, other, (alike.at_ _ _ _).trans hit⟩

theorem SelectsLength.copy (sel : SelectsLength st v s y q ks ty)
    (wf : st.WellFormed = true) {kind : NodeKind} {u : σ.Ty}
    (node : (⟨x, kind, u⟩ : SNode σ) ∈ st.nodes)
    (copy : kind = .val (.read y []) ∨ kind = .ver (.value y) ∨ ∃ old, kind = .ver (.write old [] (.value y))) :
    SelectsLength st v s x q ks ty := by
  unfold SelectsLength
  rw [(passes_on wf node copy).1]
  exact sel

theorem SelectsLength.join (sel : SelectsLength st v s y q ks ty)
    (wf : st.WellFormed = true) {j : String} {ins : List String} {i : Nat} {u : σ.Ty}
    (node : (⟨x, .ver (.joined j ins), u⟩ : SNode σ) ∈ st.nodes)
    (input : ins[i]? = some y) (took : v.took j = some i) (known : st.placesKnown x = true) :
    SelectsLength st v s x q ks ty := by
  obtain ⟨tg, one, length, other, hit⟩ := sel
  refine ⟨{ tg with cond := ⟨j, i⟩ :: tg.cond }, ?_, length, other, hit⟩
  rw [(joined_selected wf node input took _ known).2, one]
  rfl

theorem SelectsLength.wait (sel : SelectsLength st v s x q ks ty)
    (laws : StateLaws σ) {a : ArrivalAt σ} (cover : CoversUnder σ st a v)
    (same : Shared (coverPlaces σ st v a) s t)
    (tables : ∀ tg, (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)) = [tg] →
      ((st.projectionOf tg.root).isSome && tg.path.isEmpty) = true → TablesKept s t (.ref q ks)) :
    SelectsLength st v t x q ks ty := by
  obtain ⟨tg, one, length, other, hit⟩ := sel
  exact ⟨tg, one, length, other, (length_shared laws cover same (tables tg one) length other hit).1⟩

/-- A summary checks the target in the current store at each arrival.
Use the mark on the selected alternative alone. -/
theorem summary_length (laws : StateLaws σ) {E : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (wf : (headerSummaries E h).WellFormed = true) (formed : h.formedIn E nexts = true)
    {a : ArrivalAt σ} (holds : SummaryHolds σ E h v a) {r : String}
    (ver : (headerSummaries E h).rootVer r = some x) (listed : h.summaries.any (·.1 == r) = true)
    {u : σ.Ty} (typed : (headerSummaries E h).tyOf x = some u) (ref : σ.referent u = some ty)
    {p : Place} (place : a.place r = some p) (held : a.store.get? p = some (.ref q ks))
    (valid : σ.refValid a.history p.root = true)
    (marked : ∀ tg, ((headerSummaries E h).targetsOf (headerSummaries E h).nodes.length x).filter
        (RefTarget.selected v (evalAll σ v (headerSummaries E h))) = [tg] →
      tg.entriesLength = true ∧ tg.capture ≠ .plain) :
    SelectsLength (headerSummaries E h) v a.store x q ks ty ∧ ReferentThere σ a.store ty (.ref q ks) := by
  obtain ⟨tg, one, hit⟩ := summary_selected wf formed holds ver listed typed ref place held valid
  obtain ⟨length, other⟩ := marked tg one
  exact ⟨⟨tg, one, length, other, hit⟩, length_typed laws length other hit⟩

/-- The address supplied by the fixed table is present after a store
change, even if the store no longer contains the old entries. -/
theorem length_present (laws : StateLaws σ) (tables : TablesKept s t (.ref q ks))
    {tg : RefTarget} (length : tg.entriesLength = true) (other : tg.capture ≠ .plain)
    (hit : targetAt σ st v s tg (.ref q ks) ty = true) :
    (ownedAt t q).isSome = true := by
  obtain ⟨_, word, eq, _, table⟩ := length_word laws length other hit
  obtain ⟨a, here, inside⟩ := (Option.any_eq_true _ _).mp table
  have fixed := tables word eq a here inside
  unfold Place.below at fixed
  rw [ownedAt_suffix] at fixed
  obtain ⟨b, there, good⟩ := Option.bind_eq_some_iff.mp fixed
  have now := FormsProof.number_stored (s := t) (w := word)
    ((Option.any_eq_true _ _).mpr ⟨b, there, MapPaths.inMap_iff.mpr good⟩)
  have addr : word.place = q := (Held.ref.inj eq).1
  rw [← addr, now]
  rfl

theorem SelectsLength.move (sel : SelectsLength st v s x q ks ty)
    (laws : StateLaws σ) (heads : HeadsKept s t (.ref q ks)) (tables : TablesKept s t (.ref q ks))
    (slots : ∀ tg, (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)) = [tg] →
      ∀ (p : Place) (a b : Owned) (el tp : σ.Ty) (path : SPath) (r : Path),
        WalkOrigin st v tg p el path → path ≠ [] → (p.below r).covers q = true →
        ownedAt s p = some a → ownedAt t p = some b →
        walkPath σ (contentIndex (evalAll σ v st)) a el path = some (r, tp) → SlotsAbove σ el a b r) :
    SelectsLength st v t x q ks ty := by
  obtain ⟨tg, one, length, other, hit⟩ := sel
  refine ⟨tg, one, length, other, heads.target_with_tables laws ?_ ?_ (fun _ => tables) hit⟩
  · intro p mem _
    obtain rfl : p = q := List.mem_singleton.mp mem
    exact length_present laws tables length other hit
  · intro p a b el tp path r origin ne anchor here there _ walk
    obtain ⟨z, hz, over⟩ := anchor
    obtain rfl : z = q := List.mem_singleton.mp hz
    exact slots tg one p a b el tp path r origin ne over here there walk

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

/-- The head comparison comes from the execution up to this return.
For a length of the projected root there is no slot walk left to compare. -/
theorem returned_length (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop} (ended : R.CallEnded src s act ms p q a a1 args a2)
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 { a2 with history := view } params result)
    {root ver : String} {addr : Place} {keys : List Place} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some (.ref addr keys))
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    (tables : TablesKept a1.store a2.store (.ref addr keys)) {u : (R.setting src).Ty}
    (sel : SelectsLength (st.applyAll before) v a1.store ver addr keys u)
    (empty : ∀ tg, ((st.applyAll before).targetsOf (st.applyAll before).nodes.length ver).filter
      (RefTarget.selected v (evalAll (R.setting src) v (st.applyAll before))) = [tg] → tg.path = []) :
    SelectsLength (st.applyAll before) v a2.store ver addr keys u ∧
      ReferentThere (R.setting src) a2.store u (.ref addr keys) := by
  have heads := return_heads h covered formed free ex ended into state taken admits covers returned mem place holds
    valid1 valid2
  obtain ⟨tg, one, length, other, hit⟩ := sel
  have now := length_kept h.laws heads tables (tg := tg) (by
    intro _ _ _ parent _ _ _ _ _ _ path _
    rw [empty tg one] at path ⊢
    cases parent <;> exact path) length other hit
  exact ⟨⟨tg, one, length, other, now.1⟩, now.2⟩

end Kernel.DescribeProof.HeldReferences
