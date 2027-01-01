module

public import Whitefoot.DescribeProof.Forms.Counted
public import Whitefoot.StateProof.Header.Binder
public import Whitefoot.StateProof.ValuesFor

/-!
# The test of a counted loop (part L8, #2122)

A counted loop's header compares its binder with the upper endpoint, enters the
body where the binder is below it and leaves the loop where it is not
[GRAM-13]. Each edge has one act, which reads both values and adds the relation
the comparison decided [STATE-5] (`taken_binder`). It changes neither the store
nor a root, so the row and the edge go to one point (`for_header_takes`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend DescribeProof
open DescribeProof.Formed (own_stays within_one)

section Acts

variable {σ : StateSetting}

/-- The act of a counted loop's test is taken where the store's two integers
compare as its edge says, and it leaves the roots as they were. -/
theorem taken_binder (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (covers : CoversUnder σ st a v) {x upper rx ru vx vu site : String} {inside : Bool}
    (nx : st.names.lookup x = some rx) (nu : st.names.lookup upper = some ru)
    (atx : st.rootVer rx = some vx) (atu : st.rootVer ru = some vu)
    (fx : st.formal? rx = none) (fu : st.formal? ru = none)
    {px pu : Place} (hx : a.place rx = some px) (hu : a.place ru = some pu) {iv uv : Int}
    (gx : a.store.get? px = some (.owned (.int 64 false iv)))
    (gu : a.store.get? pu = some (.owned (.int 64 false uv))) (side : decide (iv < uv) = inside) :
    ActTaken σ st v a a (.binder x upper inside site) ∧
      (st.perform (.binder x upper inside site)).roots = st.roots := by
  have w : WF st := wellFormed_iff.1 wf
  have reads : ∀ {r ver : String} {p : Place} {z : Owned}, st.rootVer r = some ver → st.formal? r = none →
      a.place r = some p → a.store.get? p = some (.owned z) → ∃ ty, st.tyOf ver = some ty ∧
        contentIn (evalAll σ v st) ver = some (.owned z) ∧ inTypeRange σ (.owned z) ty = true := by
    intro r ver p z at_ plain place got
    obtain ⟨q, place', content, typed⟩ := HeaderBinder.plain_agrees covers plain at_
    rw [place] at place'
    cases place'
    obtain ⟨n, mem, called⟩ := node_of_has (has_of_isVer (wf_rootVer wf _ (StateProof.mem_of_lookup _ at_)))
    have ofType : st.tyOf ver = some n.ty := by
      have called : n.name = ver := called
      rw [← called]
      exact tyOf_of_mem (wf_parts wf).1 mem
    exact ⟨n.ty, ofType, by rw [← content]; exact got, inTypeRange_of_typedHeld (typed _ _ got ofType)⟩
  have both : ∀ y ∈ [x, upper], ∀ rt ver, st.names.lookup y = some rt → st.rootVer rt = some ver → ∃ ty hd,
      st.tyOf ver = some ty ∧ contentIn (evalAll σ v st) ver = some hd ∧ inTypeRange σ hd ty = true := by
    intro y mem rt ver named at_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · rw [nx] at named
      cases named
      rw [atx] at at_
      cases at_
      obtain ⟨ty, h⟩ := reads atx fx hx gx
      exact ⟨ty, _, h⟩
    · rw [nu] at named
      cases named
      rw [atu] at at_
      cases at_
      obtain ⟨ty, h⟩ := reads atu fu hu gu
      exact ⟨ty, _, h⟩
  have inv := HeaderBinder.valuesFor_reads laws w covers [x, upper] both
  have sx := HeaderBinder.valuesFor_named laws w (ev := fun _ => none) (us := some []) (xs := [x, upper])
    List.mem_cons_self nx atx
  have su := HeaderBinder.valuesFor_named laws w (ev := fun _ => none) (us := some []) (xs := [x, upper])
    (List.mem_cons_of_mem _ List.mem_cons_self) nu atu
  have quiet := (valuesFor_unasked st [x, upper] fun _ => none).2
  have frame := PointReads.frameOf_of_covers covers
  have present : ∀ y ∈ [x, upper], ∀ r ver, st.names.lookup y = some r → st.rootVer r = some ver →
      ∃ e, (PointReads.overRoots a (pointFrame σ st v a).roots).lookup y = some e := by
    intro y mem r ver named at_
    obtain ⟨_, hd, _, content, _⟩ := both y mem r ver named at_
    exact frame.present y r ver hd named at_ content
  have facts := PointValues.values_of (t := (st.valuesFor [x, upper] (fun _ => none) (some [])).1)
    (m := (st.valuesFor [x, upper] (fun _ => none) (some [])).2) laws wf (ev := fun _ => none) (us := [])
    (fun _ _ h => by cases h) frame present
    (frameSources_of_covers (us := []) covers fun _ h => by cases h).counted (fun no => absurd rfl no) rfl (fun y h found => by
      unfold ReadMap.batch at found
      rw [quiet.inputs] at found
      cases found)
  obtain ⟨⟨_, wt, facts⟩, _⟩ := facts
  have held : HeldAt σ st a [x, upper] := by
    unfold HeldAt heldAt
    simp [nx, nu, atx, atu, hx, hu, gx, gu]
  have made : ∀ t m, st.valuesFor [x, upper] (fun _ => none) (some []) = (t, m) → ∀ b u, m.name x = some b →
      m.name upper = some u → st.perform (.binder x upper inside site) =
        t.addFact site [] (.rel (if inside then .cmp .lt (t.termOf b) (t.termOf u)
          else .cmp .ge (t.termOf b) (t.termOf u))) .header := by
    intro t m eq b u hb hu
    show st.binderEdge x upper inside site = _
    simp only [State.binderEdge, eq, hb, hu]
  generalize hr : st.valuesFor [x, upper] (fun _ => none) (some []) = r at inv sx su wt facts
  obtain ⟨t, m⟩ := r
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 sx
  obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.1 su
  have made := made t m hr b u hb hu'
  have value : ∀ {y z rt ver : String} {p : Place} {i : Int}, st.names.lookup y = some rt → st.rootVer rt = some ver →
      st.formal? rt = none → a.place rt = some p → a.store.get? p = some (.owned (.int 64 false i)) →
      m.name y = some z → evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) a.entry a.store a.history) (t.termOf z) =
        some (.int i) := by
    intro y z rt ver p i named at_ plain place got mapped
    obtain ⟨rt', ver', ty, sv, hd, named', at_', _, content, mem, same⟩ := inv.value y z mapped
    rw [named] at named'
    cases named'
    rw [at_] at at_'
    cases at_'
    obtain ⟨_, _, content', _⟩ := reads at_ plain place got
    rw [content'] at content
    cases content
    exact evalVal_termOf wt mem rfl same a.entry a.store a.history
  have ex := value nx atx fx hx gx hb
  have eu := value nu atu fu hu gu hu'
  refine ⟨⟨rfl, held, fun f mem new => ?_⟩, ?_⟩
  · rw [made] at mem ⊢
    rw [frameOf_of_nodes v (addFact_nodes t site [] _ .header)]
    rcases addFact_mem _ _ _ _ _ _ mem with mem | rfl
    · rcases facts f mem with old | ⟨n, inside_, ⟨sv, kind⟩, _, stated⟩
      · have := List.all_eq_true.1 new f old
        simp at this
      · exact typeFacts_hold laws wt v _ _ _ inside_ kind _ stated
    · show evalRel _ _ _ = some true
      cases inside with
      | true =>
        have lt : iv < uv := of_decide_eq_true side
        simp only [↓reduceIte, evalRel, ex, eu, Cmp.eval]
        exact congrArg some (decide_eq_true lt)
      | false =>
        have ge : ¬ iv < uv := of_decide_eq_false side
        simp only [Bool.false_eq_true, ↓reduceIte, evalRel, ex, eu, Cmp.eval]
        exact congrArg some (decide_eq_true (Int.not_lt.1 ge))
  · rw [made, addFact_roots]
    exact inv.kept.roots

end Acts

/-! ## The row -/

/-- The bindings of a counted loop's header are those in scope on each of its
edges, so none leaves on the way to an edge's own phase. -/
theorem leaving_test {fn : SourceFn} {pos : SPos} {s0 : Tree} (stands : stmtAt fn.body pos = some s0)
    (kind : s0.stmt.prod = "for_stmt") {k : Nat} (edge_ : k = 0 ∨ k = 1) :
    leavingRootsBy posInfo fn pos 2 pos (leavePhase k) [] = [] := by
  have form : valueForm? s0.stmt = none := by simp [valueForm?, kind]
  unfold leavingRootsBy pointScopeBy posInfo
  rcases edge_ with rfl | rfl <;>
  · simp only [stands, Option.map_some, form, kind]
    simp [leavePhase]

/-- What the header's row does with its binder and the upper endpoint
(`stmtRow`): it goes on by the edge their comparison chooses. -/
def counterRow (P : SourcePt) (go : Nat → Option Arrival) (i u : Held) : Row SourcePt :=
  match i, u with
  | .owned (.int 64 false iv), .owned (.int 64 false uv) => goOn P (go (if iv < uv then 0 else 1))
  | _, _ => .outside "a counted loop binder that is no u64"

section Test

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {acc : List RowEvent}

/-- Where edge `k` of the test of a counted loop goes. -/
def counterGo (fn : SourceFn) (pos : SPos) (stmt : Tree) (k : Nat) : Option Arrival :=
  testTarget posInfo fn pos 2 [] stmt k (testEdge fn.body pos stmt (followingWith fn.body pos) k)

variable (R src) in
/-- The two edges of the test of a counted loop whose binder is `x`. -/
def counterEdges (fn : SourceFn) (name : String) (pos : SPos) (stmt : Tree) (x : String) :
    List (SymEdge (R.setting src)) :=
  mkEdge fn ⟨name, pos, 2, none⟩ [] 0 (counterGo fn pos stmt 0) [.binder x "#upper" true s!"{pos}.{2} {"inside"}"]
      none [] ++
    mkEdge fn ⟨name, pos, 2, none⟩ [] 1 (counterGo fn pos stmt 1) [.binder x "#upper" false s!"{pos}.{2} {"outside"}"]
      none []

/-- The code has these edges at the loop's header. -/
theorem counter_edges {stmt : Tree} (kind : stmt.prod = "for_stmt") {x : String} (binds : bindsIn stmt 0 = [x]) :
    stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 2, none⟩ stmt rd fuel =
      counterEdges R src fn name pos stmt x := by
  have early2 : (leavePhase 0 ≤ 2) = False := eq_false (by decide)
  have test : testKind? stmt = none := by simp [testKind?, valueForm?, kind]
  simp only [stmtEdges, early2, test, kind, binds, Option.getD_none, ↓reduceIte]
  rfl

/-- **What reads a counted loop's binder and its upper endpoint goes on by an
edge of the test**, where each end of it does so once both are read. -/
theorem counter_test (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 2, none⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "for_stmt") {s0 : Tree} (stands : stmtAt fn.body pos = some s0) (is : s0.stmt = pi.stmt)
    {x : String} (binder : st0.names.lookup x = some (binderName x (pos ++ [0])))
    (upper : st0.names.lookup "#upper" = some (hiddenName "upper" pos))
    {vx vu : String} (atx : st0.rootVer (binderName x (pos ++ [0])) = some vx)
    (atu : st0.rootVer (hiddenName "upper" pos) = some vu)
    (plainx : st0.formal? (binderName x (pos ++ [0])) = none)
    (plainu : st0.formal? (hiddenName "upper" pos) = none)
    (begun : Along R src m prior s f st0 inputs [] a held) {ends : Held → Held → Row SourcePt}
    (stood : Stood R src m s f st0 strand
      (.read (Place.binding f.readAct (binderName x (pos ++ [0]))) fun i =>
        .read (Place.binding f.readAct (hiddenName "upper" pos)) fun u => ends i u) acc [] a)
    {Post : Store → List RowEvent → Control SourcePt → Prop}
    (last : ∀ i u acc, Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach (counterEdges R src fn name pos pi.stmt x)) (R.SiteReached src)
      (counterRow ⟨name, pos, 2, none⟩ (counterGo fn pos pi.stmt) i u) a.store acc →
        Does strand.reach Post (R.SiteReached src) (ends i u) a.store acc) :
    Does strand.reach Post (R.SiteReached src)
      (.read (Place.binding f.readAct (binderName x (pos ++ [0]))) fun i =>
        .read (Place.binding f.readAct (hiddenName "upper" pos)) fun u => ends i u) a.store acc := by
  have header : s0.stmt.prod = "for_stmt" := by rw [is]; exact kind
  have placex : a.place (binderName x (pos ++ [0])) = some (Place.binding f.readAct (binderName x (pos ++ [0]))) := by
    rw [begun.begins]
    exact reading_place (binder_own _ _)
  have placeu : a.place (hiddenName "upper" pos) = some (Place.binding f.readAct (hiddenName "upper" pos)) := by
    rw [begun.begins]
    exact reading_place (binder_own _ _)
  refine does_read row.plain stood fun i acc1 gotx first => does_read row.plain first fun u acc2 gotu stood =>
    last i u acc2 ?_
  have on : ∀ (es : List (SymEdge (R.setting src))) k inside site, (k = 0 ∨ k = 1) → ∀ iv uv,
      i = .owned (.int 64 false iv) → u = .owned (.int 64 false uv) → decide (iv < uv) = inside →
      (∀ e ∈ mkEdge fn ⟨name, pos, 2, none⟩ [] k (counterGo fn pos pi.stmt k) [.binder x "#upper" inside site] none [],
        e ∈ es) →
      Does strand.reach (Went R src m prior s f st0 inputs strand.reach es) (R.SiteReached src)
        (goOn ⟨name, pos, 2, none⟩ (counterGo fn pos pi.stmt k)) a.store acc2 := by
    intro es k inside site one iv uv isI isU side made
    subst isI
    subst isU
    have taken : ∀ v, CoversUnder (R.setting src) st0 a v → ActTaken (R.setting src) st0 v a a
        (.binder x "#upper" inside site) ∧ (st0.perform (.binder x "#upper" inside site)).roots = st0.roots :=
      fun v covers => taken_binder row.laws row.wellFormed covers binder upper atx atu plainx plainu placex placeu
        gotx gotu side
    have along : Along R src m prior s f st0 inputs [.binder x "#upper" inside site] a _ :=
      begun.step (taken_here (act := .binder x "#upper" inside site) fun v _ covers => (taken v covers).1)
        fun _ => rfl
    have roots : (st0.perform (.binder x "#upper" inside site)).roots = st0.roots := by
      obtain ⟨v, _, covers⟩ := begun.admits
      rw [← begun.begins] at covers
      exact (taken v covers).2
    refine does_goOn (P := ⟨name, pos, 2, none⟩) (done := [.binder x "#upper" inside site])
      (fun r mem => stood.valid r ?_) (own_stays stands (leavePhase k)) (leaving_test stands header one)
      (within_one rfl) (fun r => by rw [begun.begins]) along made
    have mem : r ∈ (st0.perform (.binder x "#upper" inside site)).roots := mem
    rw [roots] at mem
    exact mem
  unfold counterRow
  split
  · rename_i iv uv
    by_cases lt : iv < uv
    · rw [ite_eq_left lt]
      exact on _ 0 true _ (.inl rfl) iv uv rfl rfl (decide_eq_true lt) fun e mem => List.mem_append_left _ mem
    · rw [ite_eq_right lt]
      exact on _ 1 false _ (.inr rfl) iv uv rfl rfl (decide_eq_false lt) fun e mem => List.mem_append_right _ mem
  · exact does_outside fun owner => absurd owner (by decide +kernel)

/-- **The test of a counted loop.** Phase 2 of a `for` statement. -/
theorem for_header_takes (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 2, none⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "for_stmt") {s0 : Tree} (stands : stmtAt fn.body pos = some s0) (is : s0.stmt = pi.stmt)
    {x : String} (binds : bindsIn pi.stmt 0 = [x])
    (binder : st0.names.lookup x = some (binderName x (pos ++ [0])))
    (upper : st0.names.lookup "#upper" = some (hiddenName "upper" pos))
    {vx vu : String} (atx : st0.rootVer (binderName x (pos ++ [0])) = some vx)
    (atu : st0.rootVer (hiddenName "upper" pos) = some vu)
    (plainx : st0.formal? (binderName x (pos ++ [0])) = none)
    (plainu : st0.formal? (hiddenName "upper" pos) = none)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 2, none⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 2, none⟩ pi rd fuel a.store acc := by
  have early2 : (leavePhase 0 ≤ 2) = False := eq_false (by decide)
  have next : pi.next = followingWith fn.body pos := row.next
  have steps : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 2, none⟩ f.readAct fn pi =
      .read (Place.binding f.readAct (binderName x (pos ++ [0]))) fun i =>
        .read (Place.binding f.readAct (hiddenName "upper" pos)) fun u =>
          counterRow ⟨name, pos, 2, none⟩ (counterGo fn pos pi.stmt) i u := by
    simp only [stmtRow, early2, kind, binds, next, List.headD_cons, Nat.reduceBEq, Bool.false_eq_true, List.append_nil,
      ↓reduceIte]
    rfl
  unfold Takes
  have stood := begun.stood
  rw [steps] at stood
  rw [counter_edges kind binds, steps]
  exact counter_test row kind stands is binder upper atx atu plainx plainu begun.along stood fun _ _ _ does => does

end Test

end FormsProof

end Kernel
