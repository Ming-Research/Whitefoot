import Fixtures.PendingRealizes
import Fixtures.PendingRun
import Fixtures.ArgumentsApplied
import Whitefoot.CallProof.MixedArguments

/-! # The paths and references of the pending case

What each call passed, and what no step up to the last takes away from it. The
facts are of the calls, their nodes and the machines between, and not of any
access `put` makes: it makes none before the last machine. -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites CallProof

attribute [local instance] SourceNaming.naming
attribute [local instance] PointReading.own
attribute [-instance] instPointReadingSourcePt

/-! ## The nodes -/

theorem site_layout {pt : SourcePt} {fn : String} {i : Nat} (h : real.site pt = some (fn, i)) :
    ∃ e ∈ layout, e.1 = key pt ∧ e.2 = (fn, i) := of_lookup h

theorem body_known {pt : SourcePt} {fn : String} {i : Nat} {f : Fn String Unit} {b : BodyView String}
    (h : AtNode prog real pt fn i f b) : b = bodyOf fn := (known h.fn h.body).body

theorem fn_mem {pt : SourcePt} {fn : String} {i : Nat} {f : Fn String Unit} {b : BodyView String}
    (h : AtNode prog real pt fn i f b) : f ∈ prog := List.mem_of_find?_eq_some h.fn

theorem put_boundary : boundaryOf prog putSite.callee = some putF.boundary := by kernel_rfl
theorem work_boundary : boundaryOf prog workSite.callee = some workF.boundary := by kernel_rfl

theorem argument_put {x : String} {paths : List CodePath}
    (h : putF.boundary.argument putSite.args x = some (.ref paths)) : x = "s" ∧ paths = [at_ "a"] := by
  by_cases e : x = "s"
  · subst e
    cases (show some (CallArg.ref [at_ "a"]) = some (.ref paths) from h)
    exact ⟨rfl, rfl⟩
  · by_cases e' : x = "v"
    · subst e'
      cases (show some (CallArg.byValue false (some (named binder)) [] binder) = some (.ref paths) from h)
    · have none_ : putF.boundary.argument putSite.args x = none := by
        simp [Boundary.argument, putF, List.findIdx?_cons, Ne.symm e, Ne.symm e']
      cases none_.symm.trans h

theorem argument_work {x : String} {paths : List CodePath}
    (h : workF.boundary.argument workSite.args x = some (.ref paths)) :
    (x = "a" ∧ paths = [named arrayA]) ∨ (x = "b" ∧ paths = [named arrayB]) := by
  by_cases e : x = "a"
  · subst e
    cases (show some (CallArg.ref [named arrayA]) = some (.ref paths) from h)
    exact .inl ⟨rfl, rfl⟩
  · by_cases e' : x = "b"
    · subst e'
      cases (show some (CallArg.ref [named arrayB]) = some (.ref paths) from h)
      exact .inr ⟨rfl, rfl⟩
    · have none_ : workF.boundary.argument workSite.args x = none := by
        simp [Boundary.argument, workF, List.findIdx?_cons, Ne.symm e, Ne.symm e']
      cases none_.symm.trans h

/-! ## What a step that begins an activation passes -/

/-- Path `a` selects place `p` where the step that begins `act` runs, the
parameter `x` refers to it after the step, and the path selects it there. The
caller's side is read under the names of its frame. -/
def formed (m : Machine SourcePt) (g : Frame SourcePt) (m' : Machine SourcePt) (act : ActId) (gn : String) (k : Nat)
    (a : CodePath) (x : String) (p : Place) : Bool :=
  let q := p.renamed g.rooted
  let st := g.recalled m.store m'.store
  let tg := g.seenTargets (real.targets m g)
  ArgumentPathCases.Entry.isOne (real.selectedSeen m g gn k a) q &&
    ArgumentPathCases.Entry.isOne (rootSel m'.store act (.refParam x)) p &&
    match (real.states gn k).resolve a with
    | none => false
    | some l =>
      l.heldAt (real.states gn k).tc (real.val m g) st g.act tg &&
        l.targetHeld (real.states gn k).tc (real.val m g) st g.act tg &&
        ArgumentPathCases.Entry.isOne (l.select (real.states gn k).tc (real.val m g) st g.act tg) q

theorem seen_one (g : Frame SourcePt) (p : Place) : g.seen (.one p) = .one (p.renamed g.rooted) := by
  rw [g.seen_eq]
  rfl

theorem formed_spec {m m' : Machine SourcePt} {g : Frame SourcePt} {act : ActId} {gn : String} {k : Nat} {a : CodePath}
    {x : String} {p : Place} (h : formed m g m' act gn k a x p = true) :
    real.selectedSeen m g gn k a = some (g.seen (.one p)) ∧ rootSel m'.store act (.refParam x) = some (.one p) ∧
      real.StillSelects m g gn k m'.store a (.one p) := by
  unfold formed at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨sel, root⟩, still⟩ := h
  rw [seen_one]
  refine ⟨ArgumentPathCases.Entry.one_of sel, ArgumentPathCases.Entry.one_of root, ?_⟩
  cases res : (real.states gn k).resolve a with
  | none =>
    rw [res] at still
    cases still
  | some l =>
    rw [res] at still
    simp only [Bool.and_eq_true] at still
    exact ⟨l, _, res, still.1.1, still.1.2, ArgumentPathCases.Entry.one_of still.2, by rw [seen_one]; exact Sel.IsPrefix.refl _⟩

/-- Whether the step from `m` to `m'` begins `act` as the node of its frame
`g` says. -/
def passes (m : Machine SourcePt) (g : Frame SourcePt) (m' : Machine SourcePt) (act : ActId) : Bool :=
  if real.site g.point = some ("work", 7) then
    act == ([2, 0], 1) && keptIn m'.store act && formed m g m' act "work" 7 (at_ "a") "s" slotAt
  else if real.site g.point = some ("main", 3) then
    act == ([], 1) && keptIn m'.store act && formed m g m' act "main" 3 (named arrayA) "a" (arrayAt "a@[0]") &&
      formed m g m' act "main" 3 (named arrayB) "b" (arrayAt "b@[1]")
  else match real.site g.point with
    | none => false
    | some (fn, i) => ((bodyOf fn).node i).callSite?.isNone

/-- What holds of a machine on the way to the last. -/
def passNode (m : Machine SourcePt) : Bool :=
  m.strands.all fun y => match stepBy termCode env m y.id, head m y.id with
    | some m', some g => (acts m').all fun a => (acts m).contains a || passes m g m' a
    | _, _ => true

theorem led_passes : FiniteRun.leads termCode env (ms 16).trace.toList passNode 40 (Machine.start termCode) = true := by
  decide +kernel

theorem begins_passes {m₀ m₁ : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {g : Frame SourcePt} {act : ActId}
    (h : BeginsAt termCode env m₀ s st g m₁ act) (rest : Reaches termCode env m₁ (ms 16)) : passes m₀ g m₁ act = true := by
  obtain ⟨reach, _, look, _⟩ := h.running
  have ok := FiniteRun.node_at led_passes reach (.step _ _ _ (.strand s) h.step rest)
  have id : st.id = s := eq_of_beq (List.find?_some (p := fun x : Strand SourcePt => x.id == s) look)
  have one : (match stepBy termCode env m₀ st.id, head m₀ st.id with
    | some m', some g => (acts m').all fun a => (acts m₀).contains a || passes m₀ g m' a
    | _, _ => true) = true := List.all_eq_true.mp ok st (List.mem_of_find?_eq_some look)
  rw [id, h.step, head_of h.running] at one
  have two : ((acts m₀).contains act || passes m₀ g m₁ act) = true := List.all_eq_true.mp one act (has_act.mp h.begun)
  rcases Bool.or_eq_true_iff.mp two with old | yes
  · obtain ⟨y, hy, f, hf, e⟩ := has_act.mpr (List.contains_iff_mem.mp old)
    exact (h.fresh y hy f hf e).elim
  · exact yes

/-- A step that begins an activation runs a launch, the call of `work` or the
call of `put`. -/
inductive Passes (m₀ : Machine SourcePt) (g : Frame SourcePt) (m₁ : Machine SourcePt) (act : ActId) : Prop
  | launch {fn : String} {i : Nat} (site : real.site g.point = some (fn, i))
      (none_ : ((bodyOf fn).node i).callSite? = none)
  | put (site : real.site g.point = some ("work", 7)) (is : act = ([2, 0], 1)) (kept : keptIn m₁.store act = true)
      (one : formed m₀ g m₁ act "work" 7 (at_ "a") "s" slotAt = true)
  | work (site : real.site g.point = some ("main", 3)) (is : act = ([], 1)) (kept : keptIn m₁.store act = true)
      (one : formed m₀ g m₁ act "main" 3 (named arrayA) "a" (arrayAt "a@[0]") = true)
      (two : formed m₀ g m₁ act "main" 3 (named arrayB) "b" (arrayAt "b@[1]") = true)

theorem passes_spec {m₀ m₁ : Machine SourcePt} {g : Frame SourcePt} {act : ActId} (h : passes m₀ g m₁ act = true) :
    Passes m₀ g m₁ act := by
  unfold passes at h
  split at h
  · rename_i site
    simp only [Bool.and_eq_true] at h
    exact .put site (eq_of_beq h.1.1) h.1.2 h.2
  · split at h
    · rename_i site
      simp only [Bool.and_eq_true] at h
      exact .work site (eq_of_beq h.1.1.1) h.1.1.2 h.1.2 h.2
    · split at h
      · cases h
      · rename_i site
        exact .launch site (Option.isNone_iff_eq_none.mp h)

theorem at_put {pt : SourcePt} {fn : String} {i : Nat} {f : Fn String Unit} {b : BodyView String}
    (h : AtNode prog real pt fn i f b) (site : real.site pt = some ("work", 7)) :
    fn = "work" ∧ i = 7 ∧ f = workF ∧ b = workBody := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.site.symm.trans site))
  have fn_ : prog.fn? "work" = some workF := by kernel_rfl
  obtain rfl := Option.some.inj (h.fn.symm.trans fn_)
  exact ⟨rfl, rfl, rfl, (Option.some.inj (show some workBody = some b from h.body)).symm⟩

theorem at_work {pt : SourcePt} {fn : String} {i : Nat} {f : Fn String Unit} {b : BodyView String}
    (h : AtNode prog real pt fn i f b) (site : real.site pt = some ("main", 3)) :
    fn = "main" ∧ i = 3 ∧ f = mainF ∧ b = mainBody := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.site.symm.trans site))
  have fn_ : prog.fn? "main" = some mainF := by kernel_rfl
  obtain rfl := Option.some.inj (h.fn.symm.trans fn_)
  exact ⟨rfl, rfl, rfl, (Option.some.inj (show some mainBody = some b from h.body)).symm⟩

theorem at_launch {pt : SourcePt} {fn fn' : String} {i i' : Nat} {f : Fn String Unit} {b : BodyView String}
    (h : AtNode prog real pt fn i f b) (site : real.site pt = some (fn', i'))
    (none_ : ((bodyOf fn').node i').callSite? = none) : (b.node i).callSite? = none := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.site.symm.trans site))
  rw [body_known h]
  exact none_

theorem entry_name {x y : String} (h : entryName x = entryName y) : x = y :=
  ArgumentPathCases.Applied.entry_injective h

/-- What a parameter refers to, by its own name. -/
theorem refers_name {s : Store} {a : ActId} (h : keptIn s a = true) {x : String} {u : Sel}
    (hu : rootSel s a (.refParam x) = some u) :
    (a = ([], 1) ∧ x = "a" ∧ u = .one (arrayAt "a@[0]")) ∨ (a = ([], 1) ∧ x = "b" ∧ u = .one (arrayAt "b@[1]")) ∨
      (a = ([2, 0], 1) ∧ x = "s" ∧ u = .one slotAt) := by
  have same : "$ina" = entryName "a" ∧ "$inb" = entryName "b" ∧ "$ins" = entryName "s" := by decide +kernel
  rcases refers h hu with ⟨a, e, u⟩ | ⟨a, e, u⟩ | ⟨a, e, u⟩
  · exact .inl ⟨a, entry_name (e.trans same.1), u⟩
  · exact .inr (.inl ⟨a, entry_name (e.trans same.2.1), u⟩)
  · exact .inr (.inr ⟨a, entry_name (e.trans same.2.2), u⟩)

theorem passed_stand : PassedPathsStandAt termCode env prog real (ms 16) := by
  intro m₀ s st g m₁ act gn k gf gb site callee begins rest at₀ node bound
  cases passes_spec (begins_passes begins rest) with
  | launch at_ none_ =>
    rw [at_launch at₀ at_ none_] at node
    cases node
  | put at_ is kept one =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := at_put at₀ at_
    cases (show some putSite = some site from node)
    cases put_boundary.symm.trans bound
    obtain ⟨sel, root, still⟩ := formed_spec one
    refine ⟨⟨fun _ => Pending.at_ "a", fun x paths arg => ?_, fun x paths arg => ?_⟩, fun x u hu => ?_⟩
    · obtain ⟨rfl, rfl⟩ := argument_put arg
      exact ⟨List.mem_singleton.mpr rfl, _, _, sel, root, Sel.IsPrefix.refl _⟩
    · obtain ⟨rfl, rfl⟩ := argument_put arg
      exact ⟨_, root, fun _ => still⟩
    · rcases refers_name kept hu with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, rfl, _⟩
      · exact absurd (is.symm.trans e) (by decide)
      · exact absurd (is.symm.trans e) (by decide)
      · exact ⟨[Pending.at_ "a"], rfl⟩
  | work at_ is kept one two =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := at_work at₀ at_
    cases (show some workSite = some site from node)
    cases work_boundary.symm.trans bound
    obtain ⟨sel, root, still⟩ := formed_spec one
    obtain ⟨sel', root', still'⟩ := formed_spec two
    refine ⟨⟨fun x => if x = "a" then named arrayA else named arrayB, fun x paths arg => ?_, fun x paths arg => ?_⟩,
      fun x u hu => ?_⟩
    · rcases argument_work arg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨List.mem_singleton.mpr rfl, _, _, sel, root, Sel.IsPrefix.refl _⟩
      · exact ⟨List.mem_singleton.mpr rfl, _, _, sel', root', Sel.IsPrefix.refl _⟩
    · rcases argument_work arg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, root, fun _ => still⟩
      · exact ⟨_, root', fun _ => still'⟩
    · rcases refers_name kept hu with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨e, _⟩
      · exact ⟨[named arrayA], rfl⟩
      · exact ⟨[named arrayB], rfl⟩
      · exact absurd (is.symm.trans e) (by decide)

/-! ## The references of the activations -/

theorem saved_kept {t : Nat} (le : t ≤ 16) {act : ActId} (h : (ms t).hasSaved act) : keptIn (ms t).store act = true := by
  obtain ⟨y, hy, f, hf, e⟩ := h
  rw [← e]
  exact (frame le hy hf).kept

theorem own_kept {t : Nat} (le : t ≤ 16) {act : ActId} (h : (ms t).hasFrame act) : keptIn (ms t).store act = true := by
  obtain ⟨y, hy, f, hf, e⟩ := h
  rw [← e]
  exact (frame le hy hf).own

theorem same_sel {s s' : Store} {a : ActId} (h : keptIn s a = true) (h' : keptIn s' a = true) (x : String) :
    rootSel s' a (.refParam x) = rootSel s a (.refParam x) := by
  simp only [rootSel, kept_root h, kept_root h']

theorem one_roots {p : Place} {ok : Root → Prop} (h : ok p.root) : (Sel.one p).RootsIn ok :=
  ⟨fun q hq => by rw [List.mem_singleton.mp hq]; exact h, fun b hb => by cases hb⟩

theorem refers_roots {s : Store} {a : ActId} (h : keptIn s a = true) {x : String} {u : Sel}
    (hu : rootSel s a (.refParam x) = some u) :
    u.RootsIn fun R => R = .binding ([], 0) "a@[0]" ∨ R = .binding ([], 0) "b@[1]" := by
  rcases refers_name h hu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact one_roots (.inl rfl)
  · exact one_roots (.inr rfl)
  · exact one_roots (.inl rfl)

theorem saved_launches : ∀ e ∈ news, (e.1 = 0 ∨ e.1 = 9 ∨ e.1 = 11) → savedOf e.2.2 = savedOf e.2.1 := by decide +kernel
theorem news_calls : ∀ e ∈ news, (e.1 = 0 ∨ e.1 = 9 ∨ e.1 = 11) ∨ e.2.2 = ([], 1) ∨ e.2.2 = ([2, 0], 1) := by decide +kernel
theorem launched_apart : ∀ e ∈ news, (e.1 = 0 ∨ e.1 = 9 ∨ e.1 = 11) → e.2.2 ≠ ([], 1) ∧ e.2.2 ≠ ([2, 0], 1) := by
  decide +kernel

theorem launch_turn {j : Nat} {s : StrandId} {st : Strand SourcePt} {g : Frame SourcePt} {act : ActId}
    (begins : BeginsAt termCode env (ms j) s st g (ms (j + 1)) act) (lt : j < 16) {fn : String} {i : Nat}
    {f : Fn String Unit} {b : BodyView String} (at₀ : AtNode prog real g.point fn i f b)
    (none_ : (b.node i).callSite? = none) : j = 0 ∨ j = 9 ∨ j = 11 := by
  rcases news_calls _ (begins_at begins lt).2.1 with yes | e
  · exact yes
  cases passes_spec (begins_passes begins (FiniteRun.onward run_to (Nat.succ_le_of_lt lt) (Nat.le_refl _))) with
  | launch at_ none' =>
    -- No launch begins an activation a call begins: read the calls' turns.
    have calls : ∀ e ∈ news, (e.2.2 = ([], 1) ∨ e.2.2 = ([2, 0], 1)) → ((head (ms e.1) (who e.1)).any fun g =>
        real.site g.point == some ("main", 3) || real.site g.point == some ("work", 7)) = true := by decide +kernel
    have one : ((head (ms j) (who j)).any fun g =>
      real.site g.point == some ("main", 3) || real.site g.point == some ("work", 7)) = true :=
        calls _ (begins_at begins lt).2.1 e
    rw [(begins_at begins lt).2.2] at one
    have one : (real.site g.point == some ("main", 3) || real.site g.point == some ("work", 7)) = true := one
    rcases Bool.or_eq_true_iff.mp one with e | e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans (eq_of_beq e)))
      cases (show some workSite = none from none')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans (eq_of_beq e)))
      cases (show some putSite = none from none')
  | put at_ _ _ _ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := at_put at₀ at_
    cases (show some putSite = none from none_)
  | work at_ _ _ _ _ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := at_work at₀ at_
    cases (show some workSite = none from none_)

theorem references : ReferencesKept termCode env prog real ms 16 where
  entries q q' act x le upto has has' := by
    rw [kept_root (saved_kept upto has') x, kept_root (saved_kept (Nat.le_trans le upto) has) x]
  referents q q' act x u hq hq' has hu :=
    roots_imp (refers_roots (saved_kept hq has) hu) fun R e => by
      rcases e with rfl | rfl
      · exact bare hq' (.inl rfl)
      · exact bare hq' (.inr rfl)
  members j s st g act gn k gf gb a x u begins lt at₀ none_ owns hu := by
    obtain ⟨y, hy, h, hh, rfl, rfl⟩ := owns
    have turn := launch_turn begins lt at₀ none_
    have H := frame (Nat.succ_le_of_lt lt) hy hh
    obtain ⟨hy', hg⟩ := running_mem begins.running
    have G := frame (Nat.le_of_lt lt) hy' hg
    have same : g.savedAct = h.savedAct := by
      rw [G.saved, H.saved]
      exact (saved_launches _ (begins_at begins lt).2.1 turn).symm
    have kept := G.kept
    rw [same] at kept ⊢
    rw [← same_sel kept H.kept x]
    exact hu

theorem states_held : ∀ q, q ≤ 16 → PassedStatesHeldAt termCode env real ms q := by
  intro p le q act x u upto has hu y _ h _ _
  refine ⟨fun _ => roots_imp (refers_roots (own_kept (Nat.le_trans upto le) has) hu) fun R e o e' => ?_,
    fun s fn i a v _ _ opened _ => ?_⟩
  · rw [e'] at e
    rcases e with e | e <;> cases e
  · cases (show false = true from opened)

theorem frames_held : ∀ q, q ≤ 16 → FramesHoldReferencesAt (ms q) := fun _ le _ hy _ hh => (frame le hy hh).formed

/-! ## The nodes -/

theorem states_missed (n : Machine SourcePt) : ParametersMissOpenedStatesAt termCode env prog real n := by
  intro s st fr fn i f x a u v _ _ _ _ opened
  cases (show false = true from opened)

theorem states_apart (n : Machine SourcePt) : OpenedStatesApartAt termCode env real n := by
  intro s st fr fn i a a' t t' u v _ _ opened
  exact (List.not_mem_nil (show (a, t) ∈ ([] : List (String × String)) from opened)).elim

theorem answers_hold (n : Machine SourcePt) : AnswersHoldAt termCode env real n := by
  intro s st fr fn i q _ _ yes
  cases (show false = true from yes)

theorem plain_covers : ∀ f ∈ prog, (comparedCovers f.boundary).all (fun c => c.2.steps.isEmpty) = true := by
  decide +kernel
theorem plain_rows : ∀ f ∈ prog, f.boundary.row.all (fun e => e.steps.isEmpty) = true := by decide +kernel
theorem no_contract : ∀ f ∈ prog, f.boundary.contractReads.isEmpty = true := by decide +kernel

theorem cover_steps {fn : String} {i : Nat} {f : Fn String Unit} (mem : f ∈ prog) {w : Bool} {cv : CodePath} {x : String}
    {ts : List (StepR String)} (hc : (w, cv) ∈ comparedCovers f.boundary)
    (res : (real.states fn i).resolve cv = some (.path ⟨.refParam x, ts⟩)) : ts = [] := by
  have empty : cv.steps = [] := List.isEmpty_iff.mp (List.all_eq_true.mp (plain_covers f mem) _ hc)
  have whole := (StepwisePaths.exactly_some (show StepwisePaths.exactly placed cv = _ from res)).2
  have steps : ts = cv.steps.map placed := congrArg RPlace.steps (Loc.path.inj whole)
  rw [steps, empty]
  rfl

theorem positions_kept (n : Machine SourcePt) : CoverPositionsKeptAt termCode env prog real n := by
  intro s st fr fn i f b _ at₁
  have mem := fn_mem at₁
  refine ⟨?_, ?_, ?_⟩
  · intro m₀ s₀ st₀ g m₁ gn k gf gb site ch w cv q x ts l us _ _ _ _ _ _ compared root res resl resq
    cases compared with
    | row e he =>
      obtain rfl := SRoot.refParam.inj (show SRoot.refParam e.root = .refParam x from root)
      have empty : e.steps = [] := List.isEmpty_iff.mp (List.all_eq_true.mp (plain_rows f mem) e he)
      have whole := (StepwisePaths.exactly_some (show StepwisePaths.exactly placed _ = _ from res)).2
      have steps : ts = e.steps.map placed := congrArg RPlace.steps (Loc.path.inj whole)
      have both := (StepwisePaths.exactly_some (show StepwisePaths.exactly placed _ = _ from resq)).2
      obtain rfl := (StepwisePaths.exactly_some (show StepwisePaths.exactly placed _ = _ from resl)).2
      have tail : (ch e.root).steps.map placed ++ us =
          ((ch e.root).steps ++ e.steps.map (substStep f.boundary site.args)).map placed :=
        congrArg (fun l : Loc String => l.known.steps) both
      rw [empty] at tail steps
      simp only [List.map_nil, List.append_nil] at tail steps
      have none_ : us = [] := List.append_cancel_left (tail.trans (List.append_nil _).symm)
      rw [steps, none_]
      rfl
    | read rd own hr _ _ =>
      rw [List.isEmpty_iff.mp (no_contract f mem)] at hr
      cases hr
  · intro m₀ s₀ st₀ g m₁ k w cv x ts us _ _ _ _ hc res res'
    rw [cover_steps mem hc res, cover_steps mem hc res']
    rfl
  · intro _ j _ w cv x ts us hc res res'
    rw [cover_steps mem hc res, cover_steps mem hc res']
    rfl

/-- No node of the program contributes a path that starts at an opened state. -/
theorem no_state : ∀ e ∈ layout, (nodeContributes prog (bodyOf e.2.1) e.2.2).all (fun x => match x.path.root with
    | .state _ => false
    | _ => true) = true := by decide +kernel

theorem members_pass (n : Nat) : MembersPassNoStateAt termCode env prog real ms n := by
  intro j t s₀ s st₀ st g fr y k fn i f b x a _ _ _ _ at₁ mem root
  obtain ⟨e, he, _, same⟩ := site_layout at₁.site
  rw [body_known at₁] at mem
  have one := no_state e he
  rw [same] at one
  have one := List.all_eq_true.mp one x mem
  simp [root] at one

theorem states_shut (n : Nat) : DescendantStatesAt termCode env prog real ms n := by
  intro j t s₀ s st₀ st g₀ g y key fn i f b x o
  intros
  rfl

theorem lawful : LawfulCells cellsOf := by
  obtain ⟨a, b, c, d, _, f, g, h, i⟩ := siteCells_lawful
  exact ⟨a, b, c, d, fun _ h => False.elim (Bool.false_ne_true h), f, g, h, i⟩

/-! ## The call that starts the execution -/

/-- `main` takes no argument, so the call that starts it passes none. -/
def entryCall : EntryCall String where
  site := { callee := "main", args := [] }
  state := real.states "main" 0
  val := fun _ => 0
  act := ([], 0)
  passed := fun _ => named arrayA

theorem made : EntryCallMade termCode prog real entryCall := by
  intro fn f b j at₁
  have site : real.site (Code.entry termCode : SourcePt) = some ("main", 0) := by kernel_rfl
  obtain ⟨name, node⟩ := Prod.mk.inj (Option.some.inj (at₁.site.symm.trans site))
  subst name
  subst node
  have fn_ : prog.fn? "main" = some mainF := by kernel_rfl
  obtain rfl := Option.some.inj (at₁.fn.symm.trans fn_)
  obtain rfl := Option.some.inj (show some mainBody = some b from at₁.body)
  have none_ : ∀ {w : Bool} {cv : CodePath}, (w, cv) ∈ comparedCovers mainF.boundary → False :=
    fun {w cv} mem => by cases (show (w, cv) ∈ ([] : List (Bool × CodePath)) from mem)
  exact {
    judged := Option.isNone_iff_eq_none.mp (by decide +kernel)
    answers := fun q yes => by cases (show false = true from yes)
    chosen := fun y paths passed => by cases (show (none : Option CallArg) = some (.ref paths) from passed)
    selects := ⟨by decide +kernel, fun _ _ _ _ mem => (none_ mem).elim⟩
    owned := fun _ => .inl ⟨arrayA, rfl⟩
    unopened := rfl
    plain := fun y l h => by
      rw [(StepwisePaths.exactly_some (show StepwisePaths.exactly placed (named arrayA) = some l from h)).2]
      exact fun t mem => by cases (show t ∈ ([] : List (StepR String)) from mem)
    cells := rfl
    rooted := fun a l h => by
      rw [(StepwisePaths.exactly_some (show StepwisePaths.exactly placed a = some l from h)).2]
      rfl
    steps := fun _ _ _ _ _ _ _ mem => (none_ mem).elim }

/-! ## The storage the passed paths step through -/

theorem keeps_of {st st' : Store} {w : Place} (h : ArgumentPathCases.Applied.keepsStorage st st' w = true) :
    Store.KeepsStorage cellsOf st st' w := by
  unfold ArgumentPathCases.Applied.keepsStorage at h
  rw [Bool.and_eq_true] at h
  obtain ⟨both, parts⟩ := h
  obtain ⟨handle, words⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨fun n hd c at_ => ?_, fun k t ps at_ => ?_, fun _ _ _ _ _ _ => rfl, fun o here =>
    Store.keepsHandle_of handle here⟩
  · rw [at_] at words
    cases e : descriptor st' w with
    | none =>
      rw [e] at words
      cases words
    | some d =>
      obtain ⟨n', h', c'⟩ := d
      rw [e] at words
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at words
      obtain ⟨⟨⟨rfl, rfl⟩, le⟩, cap⟩ := words
      exact ⟨n', rfl, le, fun _ => by omega⟩
  · rw [at_] at parts
    cases e : st'.get? w with
    | none =>
      rw [e] at parts
      cases parts
    | some x =>
      rw [e] at parts
      cases x with
      | owned o =>
        cases o with
        | agg k' t' ps' => exact ⟨_, _, _, rfl⟩
        | _ => cases parts
      | _ => cases parts

theorem first_step {l : Loc String} {step : StepR String} {ts ss : List (StepR String)} {root : SRoot}
    (h : (l.extend [step]).extend ts = .path ⟨root, ss⟩) (short : ss.length ≤ 1) :
    l = .path ⟨root, []⟩ ∧ ss.length = 1 := by
  cases l with
  | cover a t suffix f => cases h
  | path p =>
    obtain ⟨R, qs⟩ := p
    have e : (⟨R, (qs ++ [step]) ++ ts⟩ : RPlace String) = ⟨root, ss⟩ :=
      Loc.path.inj (show Loc.path ⟨R, (qs ++ [step]) ++ ts⟩ = .path ⟨root, ss⟩ from h)
    have roots : R = root := congrArg RPlace.root e
    have len : ((qs ++ [step]) ++ ts).length = ss.length := congrArg (fun p : RPlace String => p.steps.length) e
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    cases qs with
    | nil => exact ⟨by rw [roots], by omega⟩
    | cons _ _ =>
      simp only [List.length_cons] at len
      omega

theorem renamed_back (g : Frame SourcePt) {p q : Place} (h : p.renamed g.rooted = q.renamed g.rooted) : p = q := by
  have roots := congrArg Place.root h
  have path := congrArg Place.path h
  obtain ⟨R, ps⟩ := p
  obtain ⟨R', qs⟩ := q
  obtain rfl : ps = qs := path
  obtain rfl : R = R' := g.naming.inj _ _ roots
  rfl

/-- The one storage a path passed steps through is the first array, from the
turn that enters `put`. -/
theorem storage_at {q : Nat} (lt : q < 16) {act : ActId} {w : Place}
    (h : real.ArgumentStorage termCode env prog entryCall ms q act w) : w = arrayAt "a@[0]" ∧ 12 < q := by
  rcases h with h | ⟨_, paths, _, arg, _⟩
  rotate_left
  · cases (show CallArg.ref paths ∈ ([] : List CallArg) from arg)
  obtain ⟨j, s, st, g, gn, k, gf, gb, site, paths, a, less, begins, at₀, node, arg, mem, l, l', step, ts, res, _, _,
    through, _, sel⟩ := h
  have ltj : j < 16 := Nat.lt_trans less lt
  have known_ := (StepwisePaths.exactly_some (show StepwisePaths.exactly placed a = some l from res)).2
  cases passes_spec (begins_passes begins (FiniteRun.onward run_to (Nat.succ_le_of_lt ltj) (Nat.le_refl _))) with
  | launch at_ none_ =>
    rw [at_launch at₀ at_ none_] at node
    cases node
  | put at_ is _ _ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := at_put at₀ at_
    cases (show some putSite = some site from node)
    have arg : CallArg.ref paths ∈ [CallArg.ref [Pending.at_ "a"], .byValue false (some (named binder)) [] binder] := arg
    rcases List.mem_cons.mp arg with e | arg
    rotate_left
    · cases List.mem_singleton.mp arg
    cases e
    obtain rfl := List.mem_singleton.mp mem
    subst known_
    have start : l' = .path ⟨.refParam "a", []⟩ := by
      rcases through with h | h <;> exact (first_step h (Nat.le_refl _)).1
    subst start
    have turn : ∀ e ∈ news, e.2.2 = ([2, 0], 1) → e.1 = 12 := by decide +kernel
    have at12 := turn _ (begins_at begins ltj).2.1 is
    have at12 : j = 12 := at12
    refine ⟨?_, by omega⟩
    have sel : rootSel (g.recalled (ms j).store (ms q).store) g.act (.refParam "a") = some (.one (w.renamed g.rooted)) := sel
    have sel := (rootSel_recall _ _ _ _).symm.trans sel
    rw [g.view_param] at sel
    obtain ⟨u, hu, eq⟩ := Option.map_eq_some_iff.mp sel
    obtain ⟨hy, hg⟩ := running_mem begins.running
    rcases refers_name (frame (Nat.le_of_lt ltj) hy hg).kept hu with ⟨_, _, rfl⟩ | ⟨_, e, _⟩ | ⟨_, e, _⟩
    · rw [seen_one] at eq
      exact (renamed_back g (Sel.one.inj eq)).symm
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  | work at_ _ _ _ _ =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := at_work at₀ at_
    cases (show some workSite = some site from node)
    have arg : CallArg.ref paths ∈ [CallArg.ref [named arrayA], .ref [named arrayB]] := arg
    have short : ∃ x, a = named x := by
      rcases List.mem_cons.mp arg with e | arg
      · cases e
        exact ⟨_, List.mem_singleton.mp mem⟩
      · cases List.mem_singleton.mp arg
        exact ⟨_, List.mem_singleton.mp mem⟩
    obtain ⟨x, rfl⟩ := short
    subst known_
    exfalso
    rcases through with h | h <;> exact absurd (first_step h (Nat.zero_le _)).2 Nat.zero_ne_one

theorem array_kept : ∀ q < 16, 12 < q →
    ArgumentPathCases.Applied.keepsStorage (ms q).store (ms (q + 1)).store (arrayAt "a@[0]") = true := by decide +kernel

theorem changes : ∀ q, q < 16 → StorageChangesNamedAt termCode env prog real entryCall ms q := by
  intro q lt
  refine ⟨fun act w _ storage => ?_, fun act _ j s st g gn k gf gb site paths a less begins at₀ node arg mem l u res _
    _ sel frozen => ?_, fun _ paths a arg => ?_⟩
  · obtain ⟨rfl, late⟩ := storage_at lt storage
    exact .inl fun _ _ => keeps_of (array_kept q lt late)
  · -- Both arrays lie in bindings, and the one element passed lies in the first.
    have outside : u.inFrozen = false := by
      have ltj : j < 16 := Nat.lt_trans less lt
      have known_ := (StepwisePaths.exactly_some (show StepwisePaths.exactly placed a = some l from res)).2
      cases passes_spec (begins_passes begins (FiniteRun.onward run_to (Nat.succ_le_of_lt ltj) (Nat.le_refl _))) with
      | launch at_ none_ =>
        rw [at_launch at₀ at_ none_] at node
        cases node
      | put at_ is _ _ =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := at_put at₀ at_
        cases (show some putSite = some site from node)
        have arg : CallArg.ref paths ∈ [CallArg.ref [Pending.at_ "a"], .byValue false (some (named binder)) [] binder] := arg
        rcases List.mem_cons.mp arg with e | arg
        rotate_left
        · cases List.mem_singleton.mp arg
        cases e
        obtain rfl := List.mem_singleton.mp mem
        subst known_
        have sel : ovStep (real.states _ _).tc (real.val (ms j) g) (g.recalled (ms j).store (ms q).store)
            (rootSel (g.recalled (ms j).store (ms q).store) g.act (.refParam "a")) (placed (.index binder)) =
              some u := sel
        cases root : rootSel (g.recalled (ms j).store (ms q).store) g.act (.refParam "a") with
        | none =>
          rw [root] at sel
          cases sel
        | some y =>
          rw [root] at sel
          have root := (rootSel_recall _ _ _ _).symm.trans root
          rw [g.view_param] at root
          obtain ⟨v, hv, eq⟩ := Option.map_eq_some_iff.mp root
          obtain ⟨hy, hg⟩ := running_mem begins.running
          rcases refers_name (frame (Nat.le_of_lt ltj) hy hg).kept hv with ⟨_, _, rfl⟩ | ⟨_, e, _⟩ | ⟨_, e, _⟩
          · rw [seen_one] at eq
            subst eq
            exact (ov_step_side (sel := .one ((arrayAt "a@[0]").renamed g.rooted)) trivial (fun e => by cases e)
              (fun e => by cases e) sel).trans (g.rooted_isFrozen (arrayAt "a@[0]").root)
          · exact absurd e (by decide)
          · exact absurd e (by decide)
      | work at_ _ _ _ _ =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := at_work at₀ at_
        cases (show some workSite = some site from node)
        have arg : CallArg.ref paths ∈ [CallArg.ref [named arrayA], .ref [named arrayB]] := arg
        have short : ∃ x, a = named x := by
          rcases List.mem_cons.mp arg with e | arg
          · cases e
            exact ⟨_, List.mem_singleton.mp mem⟩
          · cases List.mem_singleton.mp arg
            exact ⟨_, List.mem_singleton.mp mem⟩
        obtain ⟨x, rfl⟩ := short
        subst known_
        have sel : some (Sel.one (Place.binding g.act x)) = some u := sel
        cases sel
        rfl
    rw [outside] at frozen
    cases frozen
  · cases (show CallArg.ref paths ∈ ([] : List CallArg) from arg)

end MemberProbe.CopyCases.Pending
