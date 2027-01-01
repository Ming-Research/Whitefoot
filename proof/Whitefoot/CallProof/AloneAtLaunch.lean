module

public import Whitefoot.CallProof.LocalHistory
public import Whitefoot.ConcurrencyProof.SoloNames
public import Whitefoot.LaunchHistory

/-!
# A member's run alone from the launch that a reading takes (PAR-1, PAR-2)

`denotesAt` reads a site at one launch it chooses, which need not be the one
the execution at hand made. The member that the execution launched starts from
the chosen launch too, and its run alone from there takes the same steps with
the same events (`Twins.next`). So what a step of the member makes can be read
where the reading is: at the launch it takes, on the member's run from there.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.CallProof.AloneAtLaunch

open SoloAgreement AccessComparison

variable {c : Started SiteCode} {env : Env} {m before start m₀ q n d : Machine SourcePt} {f : Frame SourcePt}
  {s : StrandId} {y : StrandId} {k : MemberKey}

/-- Member `y` starts at `start`, and the step of frame `f` from `m₀` starts it
at `q`. The two machines agree for it, and go on agreeing while it runs alone. -/
structure Twins (c : Started SiteCode) (env : Env) (m₀ : Machine SourcePt) (f : Frame SourcePt) (y : StrandId)
    (k : MemberKey) (start q : Machine SourcePt) : Prop where
  begins : MemberStarts c env m₀ f k.index y q
  agree : Agree (fun act => ¬ Same act start q) y start q
  far : ∀ act, ¬ Same act start q → ¬ y <+: act.1
  left : Reaches c env (Machine.start c) start
  right : Reaches c env (Machine.start c) q
  along : ∀ b, StepsAlone c env.solo y (fun _ => True) start b → SoloNames.Kept start y b ∧
    ∀ d, stepBy c env.solo b y = some d → Local (fun act => ¬ Same act start q) y b d

/-- Each machine of the member's run alone has its twin on the run from the
chosen launch. -/
theorem Twins.run (T : Twins c env m₀ f y k start q) (path : StepsAlone c env.solo y (fun _ => True) start n) :
    ∃ n', StepsAlone c env.solo y (fun _ => True) q n' ∧ Agree (fun act => ¬ Same act start q) y n n' :=
  T.agree.path (.reached T.left) (.reached T.right) T.far path fun b d pre step _ => (T.along b pre).2 d step

/-- So has each step, with the same events. -/
theorem Twins.next (T : Twins c env m₀ f y k start q) (path : StepsAlone c env.solo y (fun _ => True) start n)
    (step : stepBy c env.solo n y = some d) :
    ∃ n' d', StepsAlone c env.solo y (fun _ => True) q n' ∧ stepBy c env.solo n' y = some d' ∧
      Agree (fun act => ¬ Same act start q) y n n' ∧ Agree (fun act => ¬ Same act start q) y d d' ∧
      EventsAlike (stepEvents n' d') (stepEvents n d) := by
  obtain ⟨n', path', A⟩ := T.run path
  obtain ⟨d', step', events, B⟩ := A.solo ((Sound.reached T.left).alone path) ((Sound.reached T.right).alone path')
    T.far ((T.along n path).2 d step) step
  exact ⟨n', d', path', step', A, B, events⟩

/-- The launch a reading takes starts the member that the execution started.
Only the two launches are from race-free machines. -/
theorem twins (I : AccessComparison.Inputs c env) (reach : Reaches c env (Machine.start c) before)
    (step : stepBy c env before s = some start) (onward : Reaches c env start m) (free : ¬ Race before.trace)
    (new : (y, k) ∉ before.members) (listed : (y, k) ∈ start.members) (taken : k.taken = true)
    (chosen : Launched c env m k.origin k.site m₀ f)
    (rows : ∀ u, StepsAlone c env.solo y (fun _ => True) start u → SoloRow c env u y) :
    ∃ q, Twins c env m₀ f y k start q := by
  have edge : stepAt c env before (.strand s) = some start := step
  obtain ⟨xs, p, l, run, done, lt, first, second⟩ := path_through reach edge onward
  have present : (y, k) ∈ (xs p).members := by
    rw [done]
    exact members_of_reaches (reach.tail edge) onward listed
  obtain ⟨j, st, g, es, cs, r, L⟩ := member_launched run present taken
  have same : j = l := by
    rcases Nat.lt_trichotomy j l with low | eq | high
    · have old := members_of_reaches (run.started L.begins.lt) (run.reaches low (Nat.le_of_lt lt)) L.begins.listed
      rw [first] at old
      exact absurd old new
    · exact eq
    · have old : (y, k) ∈ (xs (l + 1)).members := by rw [second]; exact listed
      exact absurd (members_of_reaches (run.started lt) (run.reaches high (Nat.le_of_lt L.begins.lt)) old)
        (LocalHistory.launch_new L)
  subst same
  have here : Launched c env (xs p) k.origin k.site m₀ f := by rw [done]; exact chosen
  obtain ⟨look, rfl, _, meet, absent, q, begun, there, vis⟩ := LocalHistory.matchBirth I run present L here
  obtain ⟨_, _, turn⟩ := launch_event L
  have launch : stepAt c env (xs j) (.strand st.id) = some (xs (j + 1)) := L.begins.begins.step
  have seen : stepEvents (xs j) (xs (j + 1)) ≠ [] :=
    List.ne_nil_of_mem (StrandTrace.mem_events turn.fresh turn.seen)
  obtain ⟨fs, frames⟩ := L.site.2.2.2.1
  have origin : (xs j).originOf st.id = g.origin := FrameSample.originOf_top L.site.1 frames
  have left := run.started (Nat.le_of_lt L.begins.lt)
  have t := meet.twins I (reaches_unordered left) (reaches_unordered chosen.reached) (by rw [first]; exact free)
    chosen.raceFree (openOrdersAllowEveryStep _ _ c env _ _ _ launch)
    (openOrdersAllowEveryStep _ _ c env _ _ _ begun) (by simp) seen vis (Ledger.launchLive L.site launch)
    (j := ((xs j).counts g.origin).started + k.index) (y := y) (k := k)
    (by show ((xs j).counts ((xs j).originOf st.id)).started ≤ _; rw [origin]; exact Nat.le_add_right _ _)
    (by show y = (xs j).originOf st.id ++ _; rw [origin]; exact L.id)
    L.child L.begins.listed (by rw [second]; exact rows)
  rw [second] at t
  exact ⟨q, ⟨⟨st, look, by rw [frames]; rfl, begun⟩, ⟨k, there, absent, taken, rfl⟩⟩, t.1, t.2.1,
    reach.tail edge, chosen.reached.tail begun, fun b path => ⟨(t.2.2 b path).1, (t.2.2 b path).2.2⟩⟩

/-! ## What the strand alone says of its statement -/

/-- The frames of a strand that run under member `y`. -/
def own (y : StrandId) (x : Strand SourcePt) : List (Frame SourcePt) := x.frames.filter fun g => y.isPrefixOf g.origin

private theorem line_own {fuel : Nat} {z : StrandId} {x : Strand SourcePt} (every : StrandOrigins.Everyone n)
    (only : ∀ t, y <+: t → Lineage.Present n t → t = y) (look : n.strand? y = some x) :
    ∀ g ∈ (n.frameLine fuel z).filter (fun g => y.isPrefixOf g.origin), g ∈ own y x := by
  intro g both
  obtain ⟨mem, under⟩ := List.mem_filter.mp both
  clear both
  refine List.mem_filter.mpr ⟨?_, under⟩
  induction fuel generalizing z with
  | zero => simp [Machine.frameLine] at mem
  | succ fuel ih =>
    cases at_ : n.strand? z with
    | none => simp [Machine.frameLine, at_] at mem
    | some w =>
      simp only [Machine.frameLine, at_] at mem
      rcases List.mem_append.mp mem with here | above
      · have pre := ((every z w at_).ran g here).longest y ⟨x, look⟩ (List.isPrefixOf_iff_prefix.mp under)
        obtain rfl := only z pre ⟨w, at_⟩
        obtain rfl := Option.some.inj (look.symm.trans at_)
        exact here
      · cases flag : w.member with
        | false => simp [flag] at above
        | true =>
          simp only [flag, ↓reduceIte] at above
          exact ih above

private theorem takeWhile_append {A : Type} {p : A → Bool} {xs ys : List A} (stop : ∃ a ∈ xs, p a = false) :
    (xs ++ ys).takeWhile p = xs.takeWhile p := by
  induction xs with
  | nil => obtain ⟨_, mem, _⟩ := stop; cases mem
  | cons b bs ih =>
    rw [List.cons_append, List.takeWhile_cons, List.takeWhile_cons]
    cases at_ : p b with
    | false => rfl
    | true =>
      obtain ⟨a, mem, no⟩ := stop
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [at_] at no
        cases no
      · simp only [ih ⟨a, mem, no⟩]

/-- Where no other strand is under the member, its strand's own frames say
which row is a statement's of its activation `a`. -/
theorem rowOf_own {x : Strand SourcePt} {a : ActId} {g : Frame SourcePt} (every : StrandOrigins.Everyone n)
    (only : ∀ t, y <+: t → Lineage.Present n t → t = y) (look : n.strand? y = some x) :
    n.rowOf y y a g = (y.isPrefixOf g.origin && (own y x).any (·.act == a) &&
      ((own y x).takeWhile (·.act != a)).all (·.point.memberRole)) := by
  have line : n.memberLine y y = own y x ++
      (if x.member then n.frameLine n.strands.length x.starter else []).filter (fun g => y.isPrefixOf g.origin) := by
    unfold Machine.memberLine own
    simp only [Machine.frameLine, look]
    exact List.filter_append ..
  have rest : ∀ h ∈ (if x.member then n.frameLine n.strands.length x.starter else []).filter
      (fun g => y.isPrefixOf g.origin), h ∈ own y x := by
    cases x.member with
    | false =>
      intro h mem
      simp at mem
    | true =>
      intro h mem
      simp only [↓reduceIte] at mem
      exact line_own every only look h mem
  unfold Machine.rowOf
  simp only [line, List.any_append]
  cases here : (own y x).any (·.act == a) with
  | true =>
    obtain ⟨h, mem, eq⟩ := List.any_eq_true.mp here
    have stop : ∃ g ∈ own y x, (fun g : Frame SourcePt => g.act != a) g = false := by
      refine ⟨h, mem, ?_⟩
      show (!(h.act == a)) = false
      rw [show (h.act == a) = true from eq]
      rfl
    rw [takeWhile_append stop, Bool.true_or]
  | false =>
    have none_ : List.any ((if x.member then n.frameLine n.strands.length x.starter else []).filter
        (fun g => y.isPrefixOf g.origin)) (·.act == a) = false := by
      apply List.any_eq_false.mpr
      intro h mem
      exact List.any_eq_false.mp here h (rest h mem)
    rw [none_]
    simp

/-- The frame that runs the member is on its strand, if any. -/
theorem baseFrame_own {x : Strand SourcePt} (every : StrandOrigins.Everyone n)
    (index : ∀ z ∈ n.strands, n.strand? z.id = some z) (look : n.strand? y = some x) :
    n.baseFrame? y = x.frames.find? (·.act == (y, 0)) := by
  have mine : ∀ z ∈ n.strands, (z.frames.find? (·.act == (y, 0))).isSome = true → z = x := by
    intro z mem some_
    obtain ⟨g, found⟩ := Option.isSome_iff_exists.mp some_
    have at_ := index z mem
    have act : g.act = (y, 0) := by simpa using List.find?_some found
    have own := (every z.id z at_).owner g.act
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some found)))
    rw [act] at own
    have pre : y <+: z.id := own.longest y ⟨x, look⟩ (List.prefix_refl _)
    have eq : z.id = y := Lineage.equal own.under (Lineage.lengthLe pre)
    rw [eq, look] at at_
    exact (Option.some.inj at_).symm
  have mem := List.mem_of_find?_eq_some look
  unfold Machine.baseFrame?
  cases found : n.strands.findSome? fun z => z.frames.find? (·.act == (y, 0)) with
  | none => exact (List.findSome?_eq_none_iff.mp found x mem).symm
  | some g =>
    obtain ⟨z, hz, at_⟩ := List.exists_of_findSome?_eq_some found
    obtain rfl := mine z hz (by rw [at_]; rfl)
    exact at_.symm

#print axioms twins
#print axioms Twins.next
#print axioms rowOf_own
#print axioms baseFrame_own

end Kernel.CallProof.AloneAtLaunch
