import Whitefoot.StateProof.Header.NamedPlaces
import Whitefoot.StateProof.ReadKey

/-!
# Following the locations of a reference through older nodes [REF-1]

A copy or a join can stand between a reference and the node that gave it
its targets. Even then, every parent named by a target is older than the
reference. This bounds the recursion in `locationsIn`, including at a node
visited by more than one path.
-/

namespace Kernel.StateProof.Locations

open Growing NamedPlaces

variable {σ : StateSetting} {S : State σ} {x y : String} {n : Nat}

/-- The node named by `x` has fewer than `n` older nodes. -/
def Enough (S : State σ) (n : Nat) (x : String) : Prop :=
  ∃ pre a older, S.nodes = pre ++ a :: older ∧ a.name = x ∧ older.length < n

theorem enough_of_has (h : S.has x = true) : Enough S S.nodes.length x := by
  obtain ⟨a, ha, rfl⟩ := node_of_has h
  obtain ⟨pre, older, eq⟩ := List.append_of_mem ha
  exact ⟨pre, a, older, eq, rfl, by rw [eq, List.length_append, List.length_cons]; omega⟩

theorem Enough.mono {k : Nat} (h : Enough S n x) (le : n ≤ k) : Enough S k x := by
  obtain ⟨pre, a, older, eq, name, lt⟩ := h
  exact ⟨pre, a, older, eq, name, Nat.lt_of_lt_of_le lt le⟩

theorem Enough.has (h : Enough S n x) : S.has x = true := by
  obtain ⟨pre, a, older, eq, rfl, _⟩ := h
  exact has_of_mem (n := a) (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self)

/-- Following a whole read, version or join can add a condition but
cannot give a target a younger parent. -/
theorem parent_older (wf : S.WellFormed = true) :
    ∀ {n x}, Enough S (n + 1) x → ∀ t ∈ S.targetsOf S.nodes.length x,
      ∀ y, t.capture.parent? = some y → Enough S n y := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro x ⟨pre, a, older, eq, rfl, lt⟩ t ht y parent
    have mem : a ∈ S.nodes := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
    have reads : ∀ z ∈ a.reads, Enough S n z := by
      have old := (wf_parts wf).2.1
      rw [eq] at old
      intro z hz
      obtain ⟨b, hb, rfl⟩ := (readsOlder_cons (readsOlder_suffix pre old)).1 z hz
      obtain ⟨p, o, e⟩ := List.append_of_mem hb
      refine ⟨pre ++ a :: p, b, o, by simp [eq, e], rfl, ?_⟩
      rw [e, List.length_append, List.length_cons] at lt
      omega
    rw [ReadKey.targetsOf_node wf mem] at ht
    have follow : ∀ c : Cond, ∀ z ∈ a.reads, t ∈
        (if c.isEmpty then S.targetsOf S.nodes.length z else
          (S.targetsOf S.nodes.length z).map fun u => { u with cond := c ++ u.cond }) → Enough S n y := by
      intro c z hz hm
      have step : ∀ u ∈ S.targetsOf S.nodes.length z, u.capture.parent? = some y → Enough S n y := by
        obtain ⟨p, b, o, e, name, small⟩ := reads z hz
        exact fun u hu h => (ih o.length small
          (show Enough S (o.length + 1) z from ⟨p, b, o, e, name, Nat.lt_succ_self _⟩) u hu y h).mono small.le
      split at hm
      · exact step t hm parent
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
        exact step u hu parent
    have stored : ∀ ts : List RefTarget, t ∈ ts →
        y ∈ ts.flatMap fun u => u.ver :: (u.path.subscripts ++ u.operands) := by
      intro ts h
      have hy : y ∈ t.capture.parent?.toList := by rw [parent]; exact List.mem_cons_self
      exact List.mem_flatMap.2 ⟨t, h, List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hy))))⟩
    obtain ⟨nm, kind, ty⟩ := a
    unfold State.targetInputs at ht
    dsimp only at ht
    split at ht
    · exact reads _ (stored _ ht)
    · exact reads _ (stored _ ht)
    · exact follow _ _ List.mem_cons_self ht
    · exact follow _ _ List.mem_cons_self ht
    · exact follow _ _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) ht
    · obtain ⟨⟨z, i⟩, hz, h⟩ := List.mem_flatMap.1 ht
      exact follow _ z (mem_of_mem_zipIdx hz) h
    · cases ht

/-- The contribution of a target, given the locations of its parent. -/
def one (get : String → List HeaderLoc) (t : RefTarget) : List HeaderLoc :=
  let below := fun l => runLoc l t.capture.steps t.capture.mode?
  match t.capture, t.capture.parent? with
  | .saved l, _ => [l]
  | .element p path, _ => ((get p).filter (·.root == t.root)).map fun l => childLoc l path
  | _, some p => ((get p).filter (·.root == t.root)).map below
  | _, none => [below { root := t.root, steps := t.path.shape }]

theorem one_congr {f g : String → List HeaderLoc} {t : RefTarget}
    (agree : ∀ y, t.capture.parent? = some y → f y = g y) : one f t = one g t := by
  obtain ⟨c, r, ver, path, cap, proj, choice⟩ := t
  cases cap with
  | interval mode lo hi p =>
    cases p with
    | none => rfl
    | some y => simp only [one, Capture.parent?, agree y rfl]
  | element y way => simp only [one, agree y rfl]
  | _ => rfl

/-- Recursion without the memo. -/
def direct (S : State σ) : Nat → String → List HeaderLoc
  | 0, _ => []
  | k + 1, x => ((S.targetsOf S.nodes.length x).flatMap (one (direct S k))).eraseDups

theorem direct_same (wf : S.WellFormed = true) :
    ∀ {n x}, Enough S n x → ∀ {k}, Enough S k x → direct S n x = direct S k x := by
  intro n
  induction n with
  | zero =>
    rintro _ ⟨_, _, _, _, _, h⟩
    exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x hn k hk
    cases k with
    | zero =>
      obtain ⟨_, _, _, _, _, h⟩ := hk
      exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      rw [direct, direct]
      exact congrArg List.eraseDups (flatMap_same _ fun t ht => one_congr fun y hy =>
        ih (parent_older wf hn t ht y hy) (parent_older wf hk t ht y hy))

/-! ## Reading and extending the memo -/

abbrev Memo := List (String × List HeaderLoc)

def Valid (S : State σ) (seen : Memo) : Prop :=
  ∀ x ls, (x, ls) ∈ seen → ∀ k, Enough S k x → ls = direct S k x

/-- One iteration of the fold in `State.locationsIn`. -/
def step (S : State σ) (n : Nat) : List HeaderLoc × Memo → RefTarget → List HeaderLoc × Memo :=
  fun (ls, seen) t =>
    let below := fun l => runLoc l t.capture.steps t.capture.mode?
    match t.capture, t.capture.parent? with
    | .saved l, _ => (ls ++ [l], seen)
    | .element p path, _ =>
      let (ps, next) := S.locationsIn n p seen
      (ls ++ (ps.filter (·.root == t.root)).map (fun l => childLoc l path), next)
    | _, some p =>
      let (ps, next) := S.locationsIn n p seen
      (ls ++ (ps.filter (·.root == t.root)).map below, next)
    | _, none => (ls ++ [below { root := t.root, steps := t.path.shape }], seen)

def Correct (S : State σ) (n : Nat) : Prop :=
  ∀ x, Enough S n x → ∀ seen, Valid S seen →
    (S.locationsIn n x seen).1 = direct S n x ∧ Valid S (S.locationsIn n x seen).2

theorem step_correct (ih : Correct S n) {seen : Memo} (ok : Valid S seen) (ls : List HeaderLoc)
    (t : RefTarget) (older : ∀ y, t.capture.parent? = some y → Enough S n y) :
    (step S n (ls, seen) t).1 = ls ++ one (direct S n) t ∧ Valid S (step S n (ls, seen) t).2 := by
  obtain ⟨c, r, ver, path, cap, proj, choice⟩ := t
  cases cap with
  | interval mode lo hi p =>
    cases p with
    | none => exact ⟨rfl, ok⟩
    | some y =>
      obtain ⟨same, valid⟩ := ih y (older y rfl) seen ok
      refine ⟨?_, valid⟩
      simp only [step, one, Capture.parent?, same]
  | element y way =>
    obtain ⟨same, valid⟩ := ih y (older y rfl) seen ok
    refine ⟨?_, valid⟩
    simp only [step, one, same]
  | _ => exact ⟨rfl, ok⟩

theorem fold_correct (ih : Correct S n) : ∀ ts : List RefTarget,
    (∀ t ∈ ts, ∀ y, t.capture.parent? = some y → Enough S n y) →
    ∀ (ls : List HeaderLoc) (seen : Memo), Valid S seen →
    (ts.foldl (step S n) (ls, seen)).1 = ls ++ ts.flatMap (one (direct S n)) ∧
      Valid S (ts.foldl (step S n) (ls, seen)).2 := by
  intro ts
  induction ts with
  | nil => exact fun _ ls _ ok => ⟨(List.append_nil ls).symm, ok⟩
  | cons t ts rest =>
    intro older ls seen ok
    obtain ⟨eq, valid⟩ := step_correct ih ok ls t (older t List.mem_cons_self)
    obtain ⟨same, final⟩ := rest (fun u hu => older u (List.mem_cons_of_mem _ hu))
      (step S n (ls, seen) t).1 (step S n (ls, seen) t).2 valid
    rw [List.foldl_cons, List.flatMap_cons]
    exact ⟨same.trans (by rw [eq, List.append_assoc]), final⟩

theorem correct (wf : S.WellFormed = true) (n : Nat) : Correct S n := by
  induction n with
  | zero =>
    rintro _ ⟨_, _, _, _, _, h⟩
    exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x enough seen ok
    rw [State.locationsIn]
    cases hit : seen.lookup x with
    | some ls => exact ⟨ok _ _ (mem_of_lookup _ hit) _ enough, ok⟩
    | none =>
      let ts := S.targetsOf S.nodes.length x
      let pair := ts.foldl (step S n) ([], seen)
      obtain ⟨same, valid⟩ := fold_correct ih ts (parent_older wf enough) [] seen ok
      have same' : pair.1.eraseDups = direct S (n + 1) x := by
        rw [direct]
        exact congrArg List.eraseDups same
      refine ⟨same', ?_⟩
      change Valid S ((x, pair.1.eraseDups) :: pair.2)
      intro y ls mem k bound
      rcases List.mem_cons.1 mem with eq | old
      · cases eq
        exact same'.trans (direct_same wf enough bound)
      · exact valid y ls old k bound

theorem locations_eq (wf : S.WellFormed = true) (hx : S.has x = true) :
    S.locations x = direct S S.nodes.length x := by
  have small := enough_of_has hx
  have big := small.mono (Nat.le_succ _)
  exact ((correct wf _ x big [] (fun _ _ h => by cases h)).1).trans (direct_same wf big small)

/-- A parent contributes all its locations at full depth, even when it
was first visited along a longer chain. -/
theorem locations_fold (wf : S.WellFormed = true) (hx : S.has x = true) :
    S.locations x = ((S.targetsOf S.nodes.length x).flatMap (one S.locations)).eraseDups := by
  have big := (enough_of_has hx).mono (Nat.le_succ _)
  refine ((correct wf _ x big [] (fun _ _ h => by cases h)).1).trans ?_
  rw [direct]
  exact congrArg List.eraseDups (flatMap_same _ fun t ht => one_congr fun y hy =>
    (locations_eq wf (parent_older wf big t ht y hy).has).symm)

end Kernel.StateProof.Locations
