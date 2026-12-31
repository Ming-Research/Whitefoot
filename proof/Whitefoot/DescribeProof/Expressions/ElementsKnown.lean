module

public import Whitefoot.DescribeProof.Expressions.RunKnown

/-!
# The run a place starts in (part L8, #2200)

`elements_known`: from where a reference to a run was given, each place the acts reach
through it starts in a run of the same elements at every cut of the acts after, which are
acts of operands and keep each name's value. A walk that stops at a subscript past the run
is judged at such a cut, before the act that uses the place (`offset_past`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

section Starting

variable {σ : StateSetting} {S T : State σ} {v w : SValuation}

/-- A place that starts in a run still does where names keep their values. -/
theorem _root_.Kernel.FormsProof.Carried.starts (h : Carried S T v w) {base : PathBase} {es : List Place}
    (known : ∀ ref, base = .through ref → Known S ref ∧ S.has (S.canon ref) = true)
    (starts : S.startsInRun base = true) (elements : runElements S (evalAll σ v S) base = some es) :
    T.startsInRun base = true ∧ runElements T (evalAll σ w T) base = some es := by
  cases base with
  | through ref =>
    obtain ⟨known, has_⟩ := known ref rfl
    constructor
    · show (T.targetsOf T.nodes.length ref).any _ = true
      rw [targets_carried h known has_]
      exact starts
    · unfold runElements at elements ⊢
      dsimp only at elements ⊢
      rw [h.names ref known, h.content has_]
      exact elements
  | root r =>
    have starts : (S.projectionOf r).any (fun ref => (S.targetsOf S.nodes.length ref).any (·.capture.isRun)) = true :=
      starts
    obtain ⟨ref, project, run⟩ : ∃ ref, S.projectionOf r = some ref ∧
        (S.targetsOf S.nodes.length ref).any (·.capture.isRun) = true := by
      cases project : S.projectionOf r with
      | none =>
        rw [project] at starts
        cases starts
      | some ref =>
        rw [project] at starts
        exact ⟨ref, rfl, starts⟩
    obtain ⟨d, formal, _, rfl⟩ := projection_formal project
    have has_ := h.capture project
    have self := canon_of_has h.before has_
    have formal' : T.formal? r = some d := by
      rw [Iterations.formal?_known h.after, h.known, ← Iterations.formal?_known h.before]
      exact formal
    constructor
    · show (T.projectionOf r).any (fun ref => (T.targetsOf T.nodes.length ref).any (·.capture.isRun)) = true
      rw [h.projectionOf, project]
      show (T.targetsOf T.nodes.length d.capture).any _ = true
      rw [targets_carried h (.inl has_) (by rw [self]; exact has_)]
      exact run
    · unfold runElements at elements ⊢
      simp only [formal, formal', Option.bind_some] at elements ⊢
      rw [h.content has_]
      exact elements

end Starting

section Elements

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The places a reference to a run leads to start in it at each cut of a place's later
acts, and a place the code knows it to be, with every subscript, is of a run. -/
theorem elements_known (given : OperandPremises env start received m prior s f K fn rd q written)
    (H : RunTargets R src m prior s f fn rd q written) {p : Tree} {name : String} {fuel : Nat}
    {before as later : List (Act (R.setting src))} {at_ : PlaceAt} {st : State (R.setting src)}
    {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop} {ref : String} {rb : RunBase} {es ks : List Place}
    (is : p.prod = "place") (walked : WalkedOn R src f fn rd q written p)
    (found : placeActs rd name fuel p = some (before ++ as, at_)) (through : at_.through = some ref)
    (makes : ActsMake before ref) (edge : OnEdge R src m prior s f (before ++ (as ++ later)) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held) (taken : ActsTaken (R.setting src) st before b c held out)
    (content : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll before) c v →
      contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon ref) =
        some (.range rb es ks)) :
    (∀ t ∈ at_.paths, RunsAt (st.applyAll before) as c out es t.base) ∧
      ((∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll before) c v) → at_.root = none →
        ∀ rp, at_.referent = some rp → rp.path.contains (.index "*") = false → rp.run = true) := by
  have cut : MadeCut R src m prior s f fn rd q written p at_ ref as later (st.applyAll before) c out :=
    ⟨is, walked, through, name, fuel, before, st, b, held, found, makes, edge, placed, taken, rfl⟩
  have rootless : Formed.Rootless (before ++ as) := (Formed.walks_rootless rd fuel).place _ _ _ found
  have empties := (operands_empty rd fuel).place _ _ _ found
  refine ⟨fun t mem pre rest c1 mid split_ taken1 v holds covers => ?_, fun ⟨v, holds, covers⟩ none_ rp known named =>
    known_place given H cut none_ known named v holds covers rb es ks (content v holds covers)⟩
  subst split_
  have edge1 : OnEdge R src m prior s f (pre ++ (rest ++ later)) (st.applyAll before) c out := by
    rw [← List.append_assoc]
    exact onEdge_after edge taken
  have rootless1 : Formed.Rootless pre := fun x inside =>
    rootless x (List.mem_append_right _ (List.mem_append_left _ inside))
  have placed1 : NamesPlaced rd.names f.readAct ((st.applyAll before).applyAll pre) c1 mid :=
    (placed.after taken fun x inside => rootless x (List.mem_append_left _ inside)).after taken1 rootless1
  obtain ⟨_, _, _, _, _, v1, holds1, covers1, _, A⟩ := operands_after given edge1 taken1
    (fun x inside => empties x (List.mem_append_right _ (List.mem_append_left _ inside))) placed1 holds covers
  have content1 := content v1 holds1 covers1
  obtain ⟨n, node, called⟩ := node_of_content content1
  have has_ : (st.applyAll before).has ((st.applyAll before).canon ref) = true := by
    rw [← called]
    exact has_of_mem node
  refine A.carried.starts ?_ ?_ ?_
  · intro ref' same
    have goes := (paths_path mem).2.2 ref' same
    rw [through] at goes
    cases goes
    exact ⟨known_of_content content1, has_⟩
  all_goals
    cases base : t.base with
    | root r =>
      have root := (paths_path mem).2.1 r base
      first
        | exact (known_run given cut root v1 holds1 covers1 rb es ks content1).1
        | exact (known_run given cut root v1 holds1 covers1 rb es ks content1).2
    | through ref' =>
      have goes := (paths_path mem).2.2 ref' base
      rw [through] at goes
      cases goes
      first
        | (show ((st.applyAll before).targetsOf (st.applyAll before).nodes.length ref).any (·.capture.isRun) = true
           exact List.any_eq_true.2 (H.run cut v1 holds1 covers1 rb es ks content1))
        | (unfold runElements
           dsimp only
           rw [content1])

end Elements

end DescribeProof
end Kernel
