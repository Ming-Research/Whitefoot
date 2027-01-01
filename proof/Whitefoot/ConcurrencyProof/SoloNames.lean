module

public import Whitefoot.ConcurrencyProof.BirthAgreement
public import Whitefoot.ConcurrencyProof.JoinChildLocal

/-!
# What a member's run alone names (PAR-1, PAR-2)

A member that runs alone from its launch starts and joins no strand and waits
for nothing (`SoloRow`), so each binding its steps name is of an activation
under the member, or of one at or above the origin it runs in on its side of
each context (`Kept.step`). A step from another launch of the member that
agrees for it names the same, so the two launches' runs alone take the same
steps (`AccessComparison.Meet.alone`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.SoloNames

open Lineage PlacesAbove
open StrandOrigins (kidsOf joined)

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n r w v : Machine P} {y o : StrandId}
  {st x : Strand P} {N : StrandId → Prop}

/-! ## One step -/

/-- A step of a member that runs alone leaves its record naming bindings above
the origin that holds them, and starts no strand. -/
theorem soloLeft (inv : FrameStep.Inv m) (old : Places m) (get : m.strand? y = some x) (mode : x.mode = .run)
    (rows : SoloRow c env m y) (step : stepBy c env.solo m y = some n) :
    x.completed = false ∧
    Left (fun z => ¬ Present m z) (m.originOf y) m n { x with steps := x.steps + 1 } ∧
      ∀ z ∈ n.strands, ∃ z' ∈ m.strands, z'.id = z.id := by
  have id := foundId get
  have mem : x ∈ m.strands := List.mem_of_find?_eq_some get
  obtain ⟨u, eff, raw⟩ := stepBy_next step
  have eq : n = commit u eff := by
    have h := scheduled step
    rw [raw] at h
    exact h
  obtain ⟨running, ⟨a, found, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = a := Option.some.inj (get.symm.trans found)
  have origin : m.originOf y = ({ x with steps := x.steps + 1 } : Strand P).origin := by
    unfold Machine.originOf
    rw [get]
    rfl
  have ok : Above { x with steps := x.steps + 1 } := by
    have ok := old.strands _ _ get
    exact ⟨ok.result, ok.redirects, ok.frames, ok.pending, ok.mode⟩
  have here : Present m ({ x with steps := x.steps + 1 } : Strand P).id := ⟨x, by
    show m.strand? x.id = some x
    rw [id]
    exact get⟩
  refine ⟨active, ?_⟩
  rw [origin]
  have split : (∃ p rest, x.pending = p :: rest) ∨ x.pending = [] := by
    cases x.pending with
    | cons p rest => exact .inl ⟨p, rest, rfl⟩
    | nil => exact .inr rfl
  rcases split with ⟨p, rest, pending⟩ | pending
  · have move : pendingStep m { x with steps := x.steps + 1, pending := rest } p = .next u eff := by
      simpa only [stepStrand, running, found, active, room, Bool.false_eq_true, ↓reduceIte, pending] using raw
    refine ⟨owed here old.roots active ok pending ((congrArg (Yields n) move).mpr eq), fun z hz => ?_⟩
    have plain := ChildLocal.pendingQuiet (o := y) move
    have hz : z ∈ u.strands := by
      rw [eq] at hz
      exact hz
    rcases plain.strands z hz with before | ⟨same, _⟩
    · exact ⟨z, before, rfl⟩
    · exact ⟨x, mem, same.symm⟩
  · have row : rowStep c env.solo m { x with steps := x.steps + 1 } = .next u eff := by
      simpa only [stepStrand, running, found, active, room, Bool.false_eq_true, ↓reduceIte, pending, mode] using raw
    simp only [rowStep] at row
    split at row
    · cases row
    rename_i f fs frames
    split at row
    · cases row
    rename_i store evs ctl exec
    have frames : x.frames = f :: fs := frames
    have exec : execRow x.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl := exec
    obtain ⟨nw, src, _, ne⟩ := rows x f fs store evs ctl get mode pending frames exec
    have fit := ok.head frames
    have org : ({ x with steps := x.steps + 1 } : Strand P).origin = f.origin := by rw [Strand.origin, frames]
    have safe : Redirects f.origin x.reach.redirect := by
      rw [← org]
      exact ok.safe
    obtain ⟨ops, q⟩ := rowQuiet (N := fun z => ¬ Present m z) old.roots fit.home safe exec
      (ChildLocal.RowSources.solo src)
    have plain := ChildLocal.ctlQuiet (env := env.solo) (fun _ _ => rfl) nw ne row
    refine ⟨?_, fun z hz => ?_⟩
    · rw [org]
      exact Row.control ⟨here, old.roots, q, ok, frames, pending, mode, active, ops, fun len z fresh there => by
        obtain ⟨s, hs⟩ := there
        exact (inv.ids s (List.mem_of_find?_eq_some hs)).excludes fresh (by rw [foundId hs]; exact self _)⟩
        ((congrArg (Yields n) row).mpr eq)
    · have hz : z ∈ u.strands := by
        rw [eq] at hz
        exact hz
      rcases plain.strands z hz with before | ⟨same, _⟩
      · exact ⟨z, Eq.mp (congrArg (z ∈ ·) q.strands) before, rfl⟩
      · exact ⟨x, mem, same.symm⟩

omit [Code C P] in
/-- What a step of a strand that joins none names: a binding under the strand,
or one that an access of the step is at. -/
theorem names (left : Left N o m n st) (mode : st.mode = .run) (under : y <+: o)
    (places : ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → Ordinary.Local r y a.place) :
    ∀ e ∈ stepEvents m n, ∀ (act : ActId) name, e.names (.binding act name) →
      y <+: act.1 ∨ (act.1 <+: o ∧ Ordinary.Same r y act.1) := by
  obtain ⟨ids, made, edges⟩ := left.trace
  have none_ : ∀ i ∈ ids, False := by
    intro i hi
    have joins := (edges i hi).1
    rw [mode] at joins
    cases joins
  have core : ∀ d ∈ stepEvents m n, ∀ a, d.kind = .access a → ∀ (act : ActId) name,
      a.place.root = .binding act name → act.1 <+: o ∧ Ordinary.Same r y act.1 := by
    intro d hd a kind act name root
    have k := made.kind hd fun _ _ _ h => by rw [kind] at h; cases h
    rw [kind] at k
    rcases k with here | ⟨i, hi, _⟩
    · exact ⟨here act name root, places d hd a kind act name root⟩
    · exact (none_ i hi).elim
  intro e he act name h
  rcases made.events he with fine | ⟨a', n', _, _, kind, _, _, d, hd, acc, access, root⟩
  · unfold Event.names at h
    split at h
    · rename_i acc kind
      exact .inr (core e he acc kind act name h)
    · rename_i kind
      rw [kind] at fine
      rcases (fine act name h).1 with eq | ⟨⟨i, eq⟩, _⟩
      · exact .inl (eq ▸ under)
      · exact .inl (eq ▸ chain under ⟨[i], rfl⟩)
    · rename_i kind
      rw [kind] at fine
      obtain ⟨act', name', eq, home⟩ := fine _ h
      cases eq
      rcases home with eq | hi
      · exact .inl (eq ▸ under)
      · exact (none_ _ hi).elim
    · exact h.elim
  · unfold Event.names at h
    rw [kind] at h
    cases h
    exact .inr (core d hd acc access act name root)

/-! ## The run -/

/-- What member `y`'s run alone keeps, its contexts taken at `r`. -/
structure Kept (r : Machine P) (y : StrandId) (w : Machine P) : Prop where
  state : Ordinary.State r w
  compat : Ordinary.Compatible r w
  mode : ∀ x ∈ w.strands, x.id = y → x.mode = .run
  places : Places w
  tended : Tended w
  sound : SoloAgreement.Sound w
  valid : Launch.Valid w
  running : w.ended = none
  only : ∀ x, y <+: x → Present w x → x = y

omit [Code C P] in
theorem appended {l : List Event} (h : n.trace.toList = m.trace.toList ++ l) : stepEvents m n = l := by
  unfold stepEvents
  rw [h, ← Array.length_toList (xs := m.trace), List.drop_left]

/-- One step of the run: it keeps what the run keeps, and it names bindings of
activations under the member, or at or above the origin it runs in on its side
of each context. -/
theorem Kept.step (h : Kept r y w) (values : StartArgsAreValues c) (nonroot : y ≠ [])
    (apart : ∀ x, IsContext r x → ¬ y <+: x) (rows : SoloRow c env w y) (step : stepBy c env.solo w y = some v) :
    Kept r y v ∧ ∀ e ∈ stepEvents w v, ∀ (act : ActId) name, e.names (.binding act name) →
      y <+: act.1 ∨ (act.1 <+: w.originOf y ∧ Ordinary.Same r y act.1) := by
  have facts := Launch.progress h.valid step
  have running : v.ended = none := (facts.live nonroot env rows).trans h.running
  have local_ : ChildLocal.Inv r y w v := ChildLocal.soloStep values ⟨apart, h.compat⟩
    ⟨h.state, fun _ hx => .inl hx, h.mode, [], (List.append_nil _).symm, fun _ he => by cases he⟩ rows step running
  obtain ⟨tail, trace, near⟩ := local_.trace
  obtain ⟨x, _, get, _⟩ := (StrandOrigins.moved h.sound.inv h.sound.everyone
    (show stepAt c env.solo w (.strand y) = some v from step)).resolve_left (by simp)
  have get : w.strand? y = some x := get
  have mode := h.mode x (List.mem_of_find?_eq_some get) (foundId get)
  obtain ⟨active, left, strands⟩ := soloLeft h.sound.inv h.places get mode rows step
  have own := ((h.sound.everyone y x get).origin h.sound.inv get).under
  obtain ⟨places, tended⟩ := left.places h.places get (show x.id = y from foundId get) rfl active h.tended
  refine ⟨⟨local_.state, ?_, local_.mode, places, tended, h.sound.step (src := .strand y) step, facts.valid,
    running, ?_⟩, names left mode own fun e he a kind => ?_⟩
  · intro z k listed context
    rcases local_.members (z, k) listed with old | below
    · exact h.compat z k old context
    · exact apart z context below
  · rintro z pre ⟨s, hs⟩
    obtain ⟨s', mem, same⟩ := strands s (List.mem_of_find?_eq_some hs)
    refine h.only z pre ?_
    cases there : w.strand? z with
    | some t => exact ⟨t, there⟩
    | none =>
      have no := List.find?_eq_none.mp there s' mem
      exact absurd (by simpa using same.trans (foundId hs)) no
  · rw [appended trace] at he
    exact near e he a kind

/-- Such a member has no strand to join and tests no guard. -/
theorem Kept.idle (h : Kept r y w) :
    (∀ x, w.strand? y = some x → kidsOf x.frames x.mode = []) ∧ w.guardReads y = none := by
  constructor
  · intro x get
    have mode := h.mode x (List.mem_of_find?_eq_some get) (foundId get)
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    have there := (h.sound.everyone y x get).kids i hi
    rw [mode] at hi
    rcases List.mem_append.mp hi with child | joins
    · obtain ⟨f, hf, hi⟩ := List.mem_flatMap.mp child
      have fit := (h.places.strands y x get).frames f hf
      obtain ⟨q, rfl⟩ := fit.kids i hi
      have under : y <+: f.origin := foundId get ▸ fit.under
      have eq := h.only _ (chain under ⟨[q], rfl⟩) there
      have len := lengthLe under
      rw [← eq, List.length_append, List.length_singleton] at len
      omega
    · cases joins
  · unfold Machine.guardReads
    cases get : w.strand? y with
    | none => rfl
    | some x =>
      dsimp only
      rw [h.mode x (List.mem_of_find?_eq_some get) (foundId get)]
      cases x.pending <;> rfl

/-- What the run keeps holds at every machine of it. -/
theorem Kept.along (h : Kept r y w) (values : StartArgsAreValues c) (nonroot : y ≠ [])
    (apart : ∀ x, IsContext r x → ¬ y <+: x) (path : StepsAlone c env.solo y (fun _ => True) w v)
    (rows : ∀ u, StepsAlone c env.solo y (fun _ => True) w u → SoloRow c env u y) : Kept r y v := by
  induction path with
  | refl => exact h
  | step a b d _ first rest ih =>
    exact ih (h.step values nonroot apart (rows a (.refl a)) first).1
      fun u pre => rows u (.step a b u trivial first pre)

/-! ## The birth -/

/-- The machine at which a launch leaves a member it starts. -/
theorem born {a : StepSource} {j : Nat} {k : MemberKey} (values : StartArgsAreValues c)
    (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m a = some n) (live : a ≠ .terminate) (rows : RowsStayLocalIn c env n)
    (running : n.ended = none) (new : (m.counts (m.originOf a.concerns)).started ≤ j)
    (id : y = m.originOf a.concerns ++ [j]) (there : Present n y) (listed : (y, k) ∈ n.members) :
    Kept n y n ∧ ∀ x, IsContext n x → ¬ y <+: x := by
  have after := reach.tail step
  have adv := Ordinary.advancesLocal values rows running
  have state := Ordinary.stateAlong adv ⟨after, .refl _⟩
  have compat := Ordinary.compatibleAlong adv n ⟨after, .refl _⟩
  obtain ⟨places, tended⟩ := (PlacesAbove.along rows after (.refl _)).1
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have absent : ∀ x, y <+: x → ¬ Present m x := by
    rintro x pre ⟨s, hs⟩
    have used := inv.ids s (List.mem_of_find?_eq_some hs)
    rw [foundId hs] at used
    have pre : m.originOf a.concerns ++ [j] <+: x := by rwa [id] at pre
    have := used _ _ pre
    omega
  have only : ∀ x, y <+: x → Present n x → x = y := by
    rintro x pre ⟨s, hs⟩
    have no := absent x pre
    have ne : x ≠ a.concerns := by
      rintro rfl
      obtain ⟨z, _, hz, _⟩ := (StrandOrigins.moved inv (StrandOrigins.everyone reach) step).resolve_left live
      exact no ⟨z, hz⟩
    have none_ : m.strand? x = none := by
      cases h : m.strand? x with
      | none => rfl
      | some z => exact absurd ⟨z, h⟩ no
    obtain ⟨j', eq⟩ := StrandOrigins.started reach step live ne none_ hs
    rw [eq, id] at pre
    rw [eq, id]
    rcases lastChild pre with above | same
    · have len := lengthLe above
      rw [List.length_append, List.length_singleton] at len
      omega
    · exact same.symm
  refine ⟨⟨state, compat, ?_, places, tended, .reached after, Launch.reachedValid after, running, only⟩, ?_⟩
  · intro x hx own
    obtain ⟨z, hz⟩ := there
    have same : x = z := state.index.unique hx (List.mem_of_find?_eq_some hz) (own.trans (foundId hz).symm)
    subst same
    obtain ⟨_, _, _, moves⟩ := (StrandOrigins.moved inv (StrandOrigins.everyone reach) step).resolve_left live
    have ne : y ≠ a.concerns := by
      intro e
      obtain ⟨z, _, hz, _⟩ := (StrandOrigins.moved inv (StrandOrigins.everyone reach) step).resolve_left live
      exact absent y (self y) ⟨z, e ▸ hz⟩
    rcases moves.others y x ne hz with old | ⟨began, _⟩
    · exact absurd ⟨x, old⟩ (absent y (self y))
    · exact began.mode
  · intro x context pre
    have eq := only x pre (by
      obtain ⟨z, hz, _⟩ := context
      exact ⟨z, hz⟩)
    subst eq
    exact compat x k listed context

end Kernel.SoloNames

namespace Kernel.AccessComparison

open SoloAgreement SoloNames Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n p q e : Machine P} {a : StepSource}
  {j : Nat} {y : StrandId} {k : MemberKey}

/-- The two machines in which launches brought together by steps recording no
events leave a member agree for it but in activations it does not reach. Along
its run alone from the first, no step names a binding of those, and none is of
an origin at or above the one the member runs in, on its side of each context.
What is asked of the rows is asked along that run only. -/
theorem Meet.twins (h : Meet c env m n) (I : Inputs c env) (left : Reached c env m) (right : Reached c env n)
    (free : ¬ Race m.trace) (free' : ¬ Race n.trace) (first : stepAt c env.unordered m a = some p)
    (second : stepAt c env.unordered n a = some q) (live : a ≠ .terminate) (vx : stepEvents m p ≠ [])
    (vy : stepEvents n q ≠ []) (running : p.ended = none) (new : (m.counts (m.originOf a.concerns)).started ≤ j)
    (id : y = m.originOf a.concerns ++ [j]) (there : Present p y) (listed : (y, k) ∈ p.members)
    (rows : ∀ u, StepsAlone c env.solo y (fun _ => True) p u → SoloRow c env u y) :
    Agree (fun act => ¬ Same act p q) y p q ∧ (∀ act, ¬ Same act p q → ¬ y <+: act.1) ∧
    ∀ b, StepsAlone c env.solo y (fun _ => True) p b → Kept p y b ∧
      (∀ act : ActId, y <+: act.1 ∨ (act.1 <+: b.originOf y ∧ Ordinary.Same p y act.1) → Same act p q) ∧
      ∀ d, stepBy c env.solo b y = some d → Local (fun act => ¬ Same act p q) y b d := by
  obtain ⟨clear, near⟩ := h.births I left right free free' first second live vx vy running new
  rw [← id] at clear
  obtain ⟨kept, apart⟩ := born I.values left first live (I.rows m p a left free first) running new id there listed
  have nonroot : y ≠ [] := by
    rw [id]
    simp
  have inv := FrameStep.inv_reaches left (FrameStep.inv_start c)
  obtain ⟨z, _, hz, _⟩ := (StrandOrigins.moved inv (StrandOrigins.everyone left) first).resolve_left live
  have own := MemberBeside.ownerOf left hz
  have keeps := MemberBeside.keepsStep left first live
  have close : ∀ act : ActId, ¬ y <+: act.1 → act.1 <+: y → Ordinary.Same p y act.1 →
      Near m a.concerns act.1 := by
    intro act far pre side
    have above : act.1 <+: m.originOf a.concerns := by
      rw [id] at pre
      rcases lastChild pre with above | eq
      · exact above
      · exact absurd ⟨[], (List.append_nil _).trans (id.trans eq.symm)⟩ far
    refine ⟨above, fun d _ context => ?_⟩
    obtain ⟨s, hs, plain⟩ := context
    obtain ⟨s', hs', same, _⟩ := keeps.records d s hs
    refine Iff.trans ⟨fun sub => ?_, fun sub => ?_⟩ (side d ⟨s', hs', same.member.trans plain⟩)
    · rw [id]
      exact chain (chain sub own.under) ⟨[j], rfl⟩
    · rw [id] at sub
      rcases lastChild sub with above | eq
      · exact own.longest d ⟨s, hs⟩ above
      · have used := inv.ids s (List.mem_of_find?_eq_some hs)
        rw [foundId hs] at used
        have := used (m.originOf a.concerns) j ⟨[], (List.append_nil _).trans eq.symm⟩
        omega
  have reached : ∀ b, Kept p y b → ∀ act : ActId,
      y <+: act.1 ∨ (act.1 <+: b.originOf y ∧ Ordinary.Same p y act.1) → Same act p q := by
    intro b at_ act own
    by_cases under : y <+: act.1
    · exact clear.under act under
    obtain ⟨pre', side⟩ := own.resolve_left under
    refine near act (close act under ?_ side)
    cases look : b.strand? y with
    | none =>
      unfold Machine.originOf at pre'
      rw [look] at pre'
      exact pre'
    | some x =>
      have own' := ((at_.sound.everyone y x look).origin at_.sound.inv look).under
      rcases Nat.le_total act.1.length y.length with le | ge
      · exact shorter pre' own' le
      · exact absurd (shorter own' pre' ge) under
  refine ⟨clear.agree.1, clear.agree.2, fun b pre => ?_⟩
  have at_ := kept.along I.values nonroot apart pre rows
  refine ⟨at_, reached b at_, fun d step => ?_⟩
  obtain ⟨_, named⟩ := at_.step I.values nonroot apart (rows b pre) step
  exact ⟨fun ev hev act name hit differ => differ (reached b at_ act (named ev hev act name hit)),
    at_.idle.1, at_.idle.2⟩

/-- A member's run alone from one launch is its run alone from any other that
steps recording no events bring together with it, and the two machines agree
for the member at the end. -/
theorem Meet.alone (h : Meet c env m n) (I : Inputs c env) (left : Reached c env m) (right : Reached c env n)
    (free : ¬ Race m.trace) (free' : ¬ Race n.trace) (first : stepAt c env.unordered m a = some p)
    (second : stepAt c env.unordered n a = some q) (live : a ≠ .terminate) (vx : stepEvents m p ≠ [])
    (vy : stepEvents n q ≠ []) (running : p.ended = none) (new : (m.counts (m.originOf a.concerns)).started ≤ j)
    (id : y = m.originOf a.concerns ++ [j]) (there : Present p y) (listed : (y, k) ∈ p.members)
    (path : StepsAlone c env.solo y (fun _ => True) p e)
    (rows : ∀ u, StepsAlone c env.solo y (fun _ => True) p u → SoloRow c env u y) :
    ∃ e', StepsAlone c env.solo y (fun _ => True) q e' ∧ Agree (fun act => ¬ Same act p q) y e e' := by
  obtain ⟨agree, far, along⟩ := h.twins I left right free free' first second live vx vy running new id there
    listed rows
  exact agree.path (.reached (left.tail first)) (.reached (right.tail second)) far path
    fun b d pre step _ => (along b pre).2.2 d step

#print axioms Meet.twins
#print axioms Meet.alone

end Kernel.AccessComparison
