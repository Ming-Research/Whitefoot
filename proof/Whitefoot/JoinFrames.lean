module

public import Whitefoot.CalleeDescendants
public import Whitefoot.ConcurrencyProof.StepKeeps
public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.StatementCover

/-! # From a member's launch point up to the member it lies in (#2409)

A site launched in a member of another stands in a frame that the launches between
them made. Going from each frame to the one that launched it reaches the first
frame of the enclosing member (`Aligned.climb`), whose region the launch point lies
in. A name read at the launch point stands for a binding the enclosing member owns,
or for what the enclosing member itself reads under it.

Nothing here formalizes a sentence of the specification: it is proof machinery for
the statements of `StatementCover.lean`.
-/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep DescribeProof.MemberStacks

variable {ms : Ledger} {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {s y : StrandId}
  {st x : Strand SourcePt} {p : Option (Frame SourcePt)} {f g h : Frame SourcePt} {fs : Frames}
  {inside : Option MemberAt} {act : ActId} {w : MemberAt}

/-! ## The names a launch gives -/

theorem seen_lookup (inside : Option MemberAt) (act : ActId) (n : String) : ∀ names : List String,
    (seenNames inside act names).lookup n = if n ∈ names then some (homeIn inside act n) else none
  | [] => rfl
  | x :: xs => by
    have rest := seen_lookup inside act n xs
    show ((x, homeIn inside act x) :: seenNames inside act xs).lookup n = _
    rw [List.lookup_cons, rest]
    cases eq : n == x with
    | true =>
      obtain rfl := beq_iff_eq.mp eq
      simp
    | false =>
      have ne : n ≠ x := fun same => by simp [same] at eq
      simp [ne]

theorem LaunchedAt.seen {code : SiteCode} (made : LaunchedAt code inside act w) :
    ∃ names, w.seen = seenNames inside act names := by
  obtain ⟨⟨s, _, g, pi, refs, _, ⟨_, p, _, _, rfl⟩ | ⟨_, _, rfl⟩⟩, _⟩ := made
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem LaunchedAt.base {code : SiteCode} (made : LaunchedAt code inside act w) : w.base = reaching inside act := by
  obtain ⟨⟨s, _, g, pi, refs, _, ⟨_, p, _, _, rfl⟩ | ⟨_, _, rfl⟩⟩, _⟩ := made
  · rfl
  · rfl

/-- A name stands for the member's own binding, or for what it stood for at the
launch. -/
theorem seen_home {names : List String} (seen : w.seen = seenNames inside act names) (own : ActId) (n : String) :
    w.home own n = own ∨ w.home own n = homeIn inside act n := by
  unfold MemberAt.home
  split
  · exact .inl rfl
  rw [seen, seen_lookup]
  split
  · exact .inr rfl
  · exact .inl rfl

theorem LaunchedAt.home {code : SiteCode} (made : LaunchedAt code inside act w) (own : ActId) (n : String) :
    w.home own n = own ∨ w.home own n = homeIn inside act n := by
  obtain ⟨_, seen⟩ := made.seen
  exact seen_home seen own n

/-- A name that stands for what it stood for at the launch is one the launch
gave. -/
theorem seen_given {names : List String}
    (seen : w.seen = seenNames inside act names) {own : ActId} {n : String} (other : w.home own n ≠ own) : n ∈ names := by
  apply Classical.byContradiction
  intro no
  apply other
  unfold MemberAt.home
  split
  · rfl
  rw [seen, seen_lookup, ite_eq_right no]
  rfl

/-! ## Each member frame's launching frame is on the line -/

theorem Parents.find {code : SiteCode} : ∀ {fs : Frames}, Parents code p fs → h ∈ fs → h.point.inside ≠ none →
    ∃ g, (g ∈ fs ∨ p = some g) ∧ Born code g h
  | [], _, mem, _ => by cases mem
  | v :: fs, par, mem, some_ => by
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨g, here, born⟩ := par.1 some_
      exact ⟨g, here.imp (List.mem_cons_of_mem _) id, born⟩
    · obtain ⟨g, here, born⟩ := par.2.find mem some_
      exact ⟨g, here.imp (List.mem_cons_of_mem _) id, born⟩

private theorem filter_le {A : Type} {P Q : A → Bool} (le : ∀ x, P x = true → Q x = true) :
    ∀ l : List A, (l.filter P).length ≤ (l.filter Q).length
  | [] => Nat.le_refl _
  | a :: l => by
    have rest := filter_le le l
    cases hp : P a with
    | true =>
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos (le a hp)]
      exact Nat.succ_le_succ rest
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp])]
      cases hq : Q a with
      | true =>
        rw [List.filter_cons_of_pos hq]
        exact Nat.le_succ_of_le rest
      | false =>
        rw [List.filter_cons_of_neg (by simp [hq])]
        exact rest

private theorem filter_lt {A : Type} {P Q : A → Bool} (le : ∀ x, P x = true → Q x = true) {z : A} {l : List A}
    (mem : z ∈ l) (yes : Q z = true) (no : P z = false) : (l.filter P).length < (l.filter Q).length := by
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem mem
  have one := filter_le le xs
  have two := filter_le le ys
  rw [List.filter_append, List.filter_append, List.filter_cons_of_pos yes, List.filter_cons_of_neg (by simp [no]),
    List.length_append, List.length_append, List.length_cons]
  omega

/-- How many strands have a shorter number than `s`: no line climbs further. -/
def shorter (m : Machine SourcePt) (s : StrandId) : Nat := (m.strands.filter fun x => x.id.length < s.length).length

theorem shorter_room (m : Machine SourcePt) (s : StrandId) : shorter m s < m.strands.length + 1 :=
  Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- A member that runs has a starter at its join, whose number is shorter. -/
theorem Aligned.starter (reach : Reaches c env (Machine.start c) m) (look : m.strand? s = some st)
    (live : st.completed = false) (member : st.member = true) (wait : Waiting m st p) :
    ∃ z v rest, m.strand? st.starter = some z ∧ z.completed = false ∧ z.frames = v :: rest ∧ p = some v ∧
      shorter m st.starter < shorter m s := by
  obtain ⟨_, z, v, rest, ids, cells, next, get, active, _, head, same, joining, child⟩ := wait.2 member live
  refine ⟨z, v, rest, get, active, head, same, ?_⟩
  have kid : st.id ∈ StrandOrigins.kidsOf z.frames z.mode := by
    rw [joining]
    exact List.mem_append_right _ child
  obtain ⟨o, i, id, owner⟩ := (StepKeeps.sound reach _ _ get).kids _ kid
  have less : z.id.length < s.length := by
    have le := Lineage.lengthLe owner.under
    rw [← found_id look, found_id get, id, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega
  refine filter_lt (z := z) ?_ (List.mem_of_find?_eq_some get) (decide_eq_true less) ?_
  · intro v small
    rw [← found_id get] at small
    exact decide_eq_true (Nat.lt_trans (of_decide_eq_true small) less)
  · exact decide_eq_false (by rw [found_id get]; exact Nat.lt_irrefl _)

/-- The frame that launched a member frame of the line is on it too. -/
theorem Aligned.launcher (ok : Aligned ms c m) (reach : Reaches c env (Machine.start c) m) :
    ∀ (fuel : Nat) {s : StrandId} {st : Strand SourcePt}, m.strand? s = some st → st.completed = false →
      shorter m s < fuel → ∀ h ∈ m.frameLine fuel s, h.point.inside ≠ none →
        ∃ g ∈ m.frameLine fuel s, Born c.code g h := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ room => absurd room (Nat.not_lt_zero _)
  | succ k ih =>
    intro s st look live room h mem some_
    obtain ⟨p, wait, _, _, par⟩ := ok s st look
    simp only [Machine.frameLine, look] at mem ⊢
    rcases List.mem_append.mp mem with here | more
    · obtain ⟨g, there | eq, born⟩ := par.find here some_
      · exact ⟨g, List.mem_append_left _ there, born⟩
      · have member : st.member = true := by
          cases flag : st.member with
          | true => rfl
          | false => cases (wait.1 flag).symm.trans eq
        obtain ⟨z, v, rest, get, _, head, same, less⟩ := Aligned.starter reach look live member wait
        cases Option.some.inj (eq.symm.trans same)
        refine ⟨g, List.mem_append_right _ ?_, born⟩
        rw [ite_eq_left member]
        cases k with
        | zero => exact absurd (Nat.lt_of_lt_of_le less (Nat.lt_succ_iff.mp room)) (Nat.not_lt_zero _)
        | succ k =>
          simp only [Machine.frameLine, get, head]
          exact List.mem_append_left _ List.mem_cons_self
    · split at more
      · rename_i member
        obtain ⟨z, v, rest, get, active, _, _, less⟩ := Aligned.starter reach look live member wait
        obtain ⟨g, there, born⟩ := ih get active (Nat.lt_of_lt_of_le less (Nat.lt_succ_iff.mp room)) h more some_
        exact ⟨g, List.mem_append_right _ (by rw [ite_eq_left member]; exact there), born⟩
      · cases more

/-- A line, with the fuel it is read by. -/
abbrev lineOf (m : Machine SourcePt) (s : StrandId) : Frames := m.frameLine (m.strands.length + 1) s

/-- What an enclosing member's first frame `v` is to a frame `h` it leads to. -/
structure Encloses (code : SiteCode) (y : StrandId) (v h : Frame SourcePt) : Prop where
  act : v.act = (y, 0)
  origin : v.origin = y
  regions : ∃ w₀ w, v.point.inside = some w₀ ∧ h.point.inside = some w ∧
    code.base.source.fn? w₀.fn = code.base.source.fn? w.fn ∧ w₀.region <+: w.region
  homes : ∀ r, y <+: (homeIn h.point.inside h.act r).1 ∨
    homeIn h.point.inside h.act r = homeIn v.point.inside v.act r

theorem Aligned.climb (ok : Aligned ms c m) (reach : Reaches c env (Machine.start c) m)
    (look : m.strand? s = some st) (live : st.completed = false) :
    ∀ (n : Nat) (h : Frame SourcePt), h.origin.length < n → h ∈ lineOf m s → y <+: h.origin →
      ¬ y <+: (reaching h.point.inside h.act).1 → ∃ v ∈ lineOf m s, Encloses c.code y v h := by
  intro n
  induction n with
  | zero => exact fun _ lt => absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    intro h bound mem under out
    have org := line_origin (FrameReach.struct_reaches reach) mem
    cases here : h.point.inside with
    | none =>
      rw [here] at out
      exact absurd (show y <+: h.act.1 from org ▸ under) out
    | some w =>
      obtain ⟨g, there, ⟨d, at_⟩, own, made⟩ := ok.launcher reach _ look live (shorter_room m s) h mem
        (by rw [here]; exact Option.some_ne_none _)
      have launched := made w here
      by_cases first : y = h.origin
      · subst first
        exact ⟨h, mem, own, rfl, ⟨w, w, here, here, rfl, List.prefix_refl _⟩, fun _ => .inr rfl⟩
      have below : y <+: g.origin := by
        rw [at_] at under first
        exact (List.prefix_concat_iff.mp under).resolve_left first
      have away : ¬ y <+: (reaching g.point.inside g.act).1 := by
        rw [here] at out
        rw [← launched.base]
        exact out
      have small : g.origin.length < n := by
        rw [at_, List.length_append] at bound
        simp only [List.length_cons, List.length_nil] at bound
        omega
      obtain ⟨v, on, enc⟩ := ih g small there below away
      obtain ⟨w₀, u, one, two, fn, region⟩ := enc.regions
      obtain ⟨near, nest⟩ := launched.2 u two
      refine ⟨v, on, enc.act, enc.origin, ⟨w₀, w, one, here, fn.trans near, region.trans nest⟩, fun r => ?_⟩
      rw [here]
      show y <+: (w.home h.act r).1 ∨ w.home h.act r = _
      rcases launched.home h.act r with eq | eq
      · rw [eq, org]
        exact .inl under
      · rw [eq]
        exact enc.homes r

/-- A name at a frame stands for a binding of an activation the frame's origin
extends. -/
theorem Aligned.home_under (ok : Aligned ms c m) (reach : Reaches c env (Machine.start c) m)
    (look : m.strand? s = some st) (live : st.completed = false) (r : String) :
    ∀ (n : Nat) (h : Frame SourcePt), h.origin.length < n → h ∈ lineOf m s →
      (homeIn h.point.inside h.act r).1 <+: h.origin := by
  intro n
  induction n with
  | zero => exact fun _ lt => absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    intro h bound mem
    have org := line_origin (FrameReach.struct_reaches reach) mem
    cases here : h.point.inside with
    | none =>
      show h.act.1 <+: _
      rw [org]
      exact List.prefix_refl _
    | some w =>
      obtain ⟨g, there, ⟨d, at_⟩, own, made⟩ := ok.launcher reach _ look live (shorter_room m s) h mem
        (by rw [here]; exact Option.some_ne_none _)
      show (w.home h.act r).1 <+: _
      rcases (made w here).home h.act r with eq | eq
      · rw [eq, org]
        exact List.prefix_refl _
      · rw [eq, at_]
        have small : g.origin.length < n := by
          rw [at_, List.length_append] at bound
          simp only [List.length_cons, List.length_nil] at bound
          omega
        exact (ih g small there).trans (List.prefix_append _ _)

/-- What a frame reaches its statement in is above its origin, and above each
binding a name stands for there. -/
theorem Aligned.reaching_above (ok : Aligned ms c m) (reach : Reaches c env (Machine.start c) m)
    (look : m.strand? s = some st) (live : st.completed = false) :
    ∀ (n : Nat) (h : Frame SourcePt), h.origin.length < n → h ∈ lineOf m s →
      (reaching h.point.inside h.act).1 <+: h.origin ∧
        ∀ r, (reaching h.point.inside h.act).1 <+: (homeIn h.point.inside h.act r).1 := by
  intro n
  induction n with
  | zero => exact fun _ lt => absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    intro h bound mem
    have org := line_origin (FrameReach.struct_reaches reach) mem
    cases here : h.point.inside with
    | none =>
      refine ⟨?_, fun _ => List.prefix_refl _⟩
      show h.act.1 <+: _
      rw [org]
      exact List.prefix_refl _
    | some w =>
      obtain ⟨g, there, ⟨d, at_⟩, _, made⟩ := ok.launcher reach _ look live (shorter_room m s) h mem
        (by rw [here]; exact Option.some_ne_none _)
      have small : g.origin.length < n := by
        rw [at_, List.length_append] at bound
        simp only [List.length_cons, List.length_nil] at bound
        omega
      obtain ⟨above, each⟩ := ih g small there
      have launched := made w here
      show w.base.1 <+: _ ∧ ∀ r, w.base.1 <+: (w.home h.act r).1
      rw [launched.base]
      have up : (reaching g.point.inside g.act).1 <+: h.origin := by
        rw [at_]
        exact above.trans (List.prefix_append _ _)
      refine ⟨up, fun r => ?_⟩
      rcases launched.home h.act r with eq | eq
      · rw [eq, org]
        exact up
      · rw [eq]
        exact each r

/-- The enclosing member's own frame: its launch, and what a name read there and
not the member's own stands for. -/
theorem Aligned.enclosing_launch (ok : Aligned ms c m) (reach : Reaches c env (Machine.start c) m)
    (look : m.strand? s = some st) (live : st.completed = false) (mem : f ∈ lineOf m s) (act : f.act = (y, 0))
    (origin : f.origin = y) (here : f.point.inside = some w) :
    ∃ g : Frame SourcePt, (∃ d, y = g.origin ++ [d]) ∧ LaunchedAt c.code g.point.inside g.act w ∧
      ∀ r, ¬ y <+: (homeIn f.point.inside f.act r).1 →
        w.home f.act r ≠ f.act ∧ (homeIn f.point.inside f.act r).1 <+: g.origin := by
  obtain ⟨g, there, ⟨d, at_⟩, _, made⟩ := ok.launcher reach _ look live (shorter_room m s) f mem
    (by rw [here]; exact Option.some_ne_none _)
  refine ⟨g, ⟨d, origin.symm.trans at_⟩, made w here, fun r away => ?_⟩
  rw [here] at away ⊢
  have away : ¬ y <+: (w.home f.act r).1 := away
  have other : w.home f.act r ≠ f.act := fun eq => away (by rw [eq, act]; exact List.prefix_refl _)
  refine ⟨other, ?_⟩
  show (w.home f.act r).1 <+: _
  rw [((made w here).home f.act r).resolve_left other]
  exact ok.home_under reach look live r _ g (Nat.lt_succ_self _) there

/-! ## The statement executed at the launch -/

/-- Every frame of a function on the line runs above the activation the head
reads in. -/
theorem Chain.body_short (ch : Chain c (h :: fs)) (org : ∀ g ∈ h :: fs, g.act.1 = g.origin) :
    ∀ g ∈ h :: fs, g.point.memberOf = none → g.origin <+: h.readAct.1 := by
  induction fs generalizing h with
  | nil =>
    intro g mem body
    obtain rfl := List.mem_singleton.mp mem
    rw [readAct_of_none body, org g mem]
    exact List.prefix_refl _
  | cons next rest ih =>
    intro g mem body
    by_cases plain : h.point.memberOf = none
    · rw [readAct_of_none plain, org h List.mem_cons_self]
      exact ch.below g mem body
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact absurd body plain
      · rw [ch.2.2.1 plain next rest rfl]
        exact ih ch.rest (fun g h => org g (List.mem_cons_of_mem _ h)) g mem body

theorem Aligned.launch_row (ok : Aligned ms c m) (reach : Reaches c env (Machine.start c) m)
    (look : m.strand? s = some st) (live : st.completed = false) (frames : st.frames = h :: fs)
    (under : y <+: h.origin) (out : ¬ y <+: h.readAct.1) (mem : f ∈ lineOf m s) (act : f.act = (y, 0))
    (origin : f.origin = y) : m.rowOf y s (y, 0) h = true := by
  have chain := ok.line (m.strands.length + 1) look live
  have org : ∀ g ∈ lineOf m s, g.act.1 = g.origin := fun _ mem => line_origin (FrameReach.struct_reaches reach) mem
  have shape : lineOf m s = h :: (fs ++ if st.member then m.frameLine m.strands.length st.starter else []) := by
    show m.frameLine (m.strands.length + 1) s = _
    simp only [Machine.frameLine, look, frames, List.cons_append]
  unfold Machine.rowOf
  simp only [Bool.and_eq_true]
  refine ⟨⟨List.isPrefixOf_iff_prefix.mpr under, List.any_eq_true.mpr ⟨f, List.mem_filter.mpr ⟨mem, ?_⟩,
    beq_iff_eq.mpr act⟩⟩, List.all_eq_true.mpr fun g taken => ?_⟩
  · show y.isPrefixOf f.origin = true
    rw [origin]
    exact List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)
  · obtain ⟨on, inside⟩ := List.mem_filter.mp (List.takeWhile_subset _ taken)
    refine role_iff.mpr fun body => out ?_
    change g ∈ lineOf m s at on
    change Chain c (lineOf m s) at chain
    rw [shape] at chain org on
    exact (List.isPrefixOf_iff_prefix.mp inside).trans (chain.body_short org g on body)

/-! ## The enclosing member's reading -/

theorem line_frame {fuel : Nat} (mem : f ∈ m.frameLine fuel s) : ∃ t x, m.strand? t = some x ∧ f ∈ x.frames := by
  induction fuel generalizing s with
  | zero => simp [Machine.frameLine] at mem
  | succ k ih =>
    cases look : m.strand? s with
    | none => simp [Machine.frameLine, look] at mem
    | some x =>
      simp only [Machine.frameLine, look] at mem
      rcases List.mem_append.mp mem with here | more
      · exact ⟨s, x, look, here⟩
      · split at more
        · exact ih more
        · cases more

private theorem act_unique : ∀ {fs : Frames}, (fs.map Frame.act).Nodup → f ∈ fs → g ∈ fs → f.act = g.act → f = g
  | [], _, hf, _, _ => by cases hf
  | v :: fs, nd, hf, hg, eq => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hf with one | inF
    · rcases List.mem_cons.mp hg with two | inG
      · exact one.trans two.symm
      · exact absurd (List.mem_map.mpr ⟨g, inG, eq.symm.trans (congrArg Frame.act one)⟩) nd.1
    · rcases List.mem_cons.mp hg with two | inG
      · exact absurd (List.mem_map.mpr ⟨f, inF, eq.trans (congrArg Frame.act two)⟩) nd.1
      · exact act_unique nd.2 inF inG eq

/-- The frame that runs a member is the one of its first activation. -/
theorem base_frame (reach : Reaches c env (Machine.start c) m) (mem : f ∈ lineOf m s) (act : f.act = (y, 0)) :
    m.baseFrame? y = some f := by
  obtain ⟨t, x, look, here⟩ := line_frame mem
  unfold Machine.baseFrame?
  cases found : m.strands.findSome? fun st => st.frames.find? (·.act == (y, 0)) with
  | none =>
    have miss := List.findSome?_eq_none_iff.mp found x (List.mem_of_find?_eq_some look)
    exact absurd (beq_iff_eq.mpr act) (List.find?_eq_none.mp miss f here)
  | some g =>
    obtain ⟨z, hz, hit⟩ := List.exists_of_findSome?_eq_some found
    have at_ : m.strand? z.id = some z := strand?_of_nodup (FrameReach.struct_reaches reach).nd hz
    have hg : g ∈ z.frames := List.mem_of_find?_eq_some hit
    have same : g.act = f.act := (beq_iff_eq.mp (List.find?_some (p := fun v : Frame SourcePt => v.act == (y, 0)) hit)).trans act.symm
    have origins : g.origin = f.origin := (StrandOrigins.homes reach _ _ at_ g hg).symm.trans
      ((congrArg Prod.fst same).trans (StrandOrigins.homes reach _ _ look f here))
    have ids := StrandOrigins.originsApart reach at_ look hg here origins
    rw [ids] at at_
    rw [Option.some.inj (at_.symm.trans look)] at hg
    have nd : (x.frames.map Frame.act).Nodup := (List.nodup_append.mp (StrandOrigins.everyone reach _ _ look).nodup).1
    rw [act_unique nd hg here same]

#print axioms Aligned.climb
#print axioms Aligned.launch_row
#print axioms base_frame

end Kernel.CalleeRows
