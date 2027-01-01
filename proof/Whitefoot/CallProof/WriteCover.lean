module

public import Whitefoot.CallProof.MemberLayer
public import Whitefoot.CallProof.WriteTurns
public import Whitefoot.CallProof.WriteOccurrences
public import Whitefoot.OwnProofs.RowKept

/-! # The first shortest covering write and the store it sees [PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

open RowKept

private theorem minimum (P : Nat → Prop) (ex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, h⟩ := ex
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases less : ∃ m, m < n ∧ P m
    · obtain ⟨m, lt, hm⟩ := less
      exact ih m lt hm
    · exact ⟨n, h, fun m hm => Nat.le_of_not_gt fun lt => less ⟨m, lt, hm⟩⟩

variable {ms : Nat → Machine SourcePt} {j t n : Nat} {y s : StrandId} {x : ActId} {a : Access}

/-- Include the disputed occurrence itself. A consumption can be the
first write that accounts for another write below it. -/
structure CoveringWrite (ms : Nat → Machine SourcePt) (j t n : Nat) (y : StrandId) (a : Access)
    (u m : Nat) (z : StrandId) (w : ActId) (d : Access) : Prop where
  after : j < u
  within : u < t ∨ u = t ∧ m ≤ n
  made : MadeAt ms u m z w d
  write : d.writes = true
  program : ¬ OwnRelease (ms u) z d
  below : y <+: z
  cover : d.place.covers a.place = true

theorem shortest_write (after : j < t) (made : MadeAt ms t n s x a) (write : a.writes = true)
    (program : ¬ OwnRelease (ms t) s a) (below : y <+: s) :
    ∃ u m z w d, CoveringWrite ms j t n y a u m z w d ∧ FreshIn ms j u m y d ∧
      ∀ i h v b e, CoveringWrite ms j t n y a i h v b e → d.place.path.length ≤ e.place.path.length := by
  let C := CoveringWrite ms j t n y a
  have self : C t n s x a :=
    ⟨after, .inr ⟨rfl, Nat.le_refl _⟩, made, write, program, below, ov_covers_refl _⟩
  obtain ⟨len, found, shortest⟩ := minimum
    (fun l => ∃ i h v b e, C i h v b e ∧ e.place.path.length = l)
    ⟨_, _, _, _, _, _, self, rfl⟩
  obtain ⟨u, atU, earliest⟩ := minimum
    (fun i => ∃ h v b e, C i h v b e ∧ e.place.path.length = len) found
  obtain ⟨m, ⟨z, w, d, hit, eq⟩, first⟩ := minimum
    (fun h => ∃ v b e, C u h v b e ∧ e.place.path.length = len) atU
  refine ⟨u, m, z, w, d, hit, ?_, ?_⟩
  · rintro ⟨i, h, v, b, e, early, pre, prior, written, named, under, covers⟩
    have bound := hit.within
    have old : C i h v b e := ⟨early, by unfold Precedes at pre; omega,
      prior, written, named, under, ov_covers_trans covers hit.cover⟩
    have ge := shortest _ ⟨i, h, v, b, e, old, rfl⟩
    have le := (ov_covers_iff.mp covers).2.length_le
    have same : e.place.path.length = len := by omega
    have before := earliest i ⟨h, v, b, e, old, same⟩
    rcases pre with lt | ⟨rfl, lt⟩
    · exact (Nat.not_lt_of_ge before) lt
    · exact (Nat.not_lt_of_ge (first h ⟨v, b, e, old, same⟩)) lt
  · intro i h v b e old
    rw [eq]
    exact shortest _ ⟨i, h, v, b, e, old, rfl⟩

/-- The lower endpoint of the type walk. Only completed turns may
replace the launch as starting store. -/
structure LastCompleted (installed : Nat → Prop) (j t d : Nat) : Prop where
  start : j ≤ d
  before : d < t
  source : d = j ∨ installed d
  latest : ∀ i, j < i → i < t → installed i → i ≤ d

theorem last_completed (installed : Nat → Prop) (after : j < t) :
    ∃ d, LastCompleted installed j t d := by
  let candidates := fun i => j ≤ i ∧ i < t ∧ (i = j ∨ installed i)
  obtain ⟨_, ⟨d, ⟨start, before, source⟩, rfl⟩, best⟩ :=
    minimum (fun n => ∃ i, candidates i ∧ t - i = n)
      ⟨_, j, ⟨Nat.le_refl _, after, .inl rfl⟩, rfl⟩
  refine ⟨d, start, before, source, ?_⟩
  intro i lo hi actual
  have bound := best (t - i) ⟨i, ⟨Nat.le_of_lt lo, hi, .inr actual⟩, rfl⟩
  omega

/-- The caller indexes the installation cause at its row or delivery.
A completed installation must actually write the entire physical root. -/
def RootInstallation (ms : Nat → Machine SourcePt) (y : StrandId) (r : Root)
    (installs : Nat → Nat → StrandId → ActId → Access → Prop) (i : Nat) : Prop :=
  ∃ h z w b, MadeAt ms i h z w b ∧ b.writes = true ∧ ¬ OwnRelease (ms i) z b ∧
    y <+: z ∧ b.place = ⟨r, []⟩ ∧ installs i h z w b

theorem interval_write (installs : Nat → Nat → StrandId → ActId → Access → Prop)
    (after : j < t) (made : MadeAt ms t n s x a) (write : a.writes = true)
    (program : ¬ OwnRelease (ms t) s a) (below : y <+: s) :
    ∃ d u m z w b, LastCompleted (RootInstallation ms y a.place.root installs) j t d ∧
      CoveringWrite ms d t n y a u m z w b ∧ FreshIn ms d u m y b ∧
      (∀ i h v l e, CoveringWrite ms d t n y a i h v l e →
        b.place.path.length ≤ e.place.path.length) ∧
      (FreshIn ms j u m y b ↔ d = j) ∧
      (installs u m z w b → b.place.path = [] → u = t) := by
  obtain ⟨d, last⟩ := last_completed (RootInstallation ms y a.place.root installs) after
  obtain ⟨u, m, z, w, b, hit, fresh, shortest⟩ := shortest_write last.before made write program below
  have root := (ov_covers_iff.mp hit.cover).1
  have lo := hit.after
  have start := last.start
  refine ⟨d, u, m, z, w, b, last, hit, fresh, shortest, ⟨?_, ?_⟩, ?_⟩
  · intro full
    rcases last.source with eq | ⟨h, v, l, e, prior, writes, named, member, whole, _⟩
    · exact eq
    refine Classical.byContradiction fun ne => ?_
    apply full
    refine ⟨d, h, v, l, e, by omega, .inl lo, prior, writes, named, member, ?_⟩
    rw [whole]
    exact ov_covers_iff.mpr ⟨root.symm, List.nil_prefix⟩
  · rintro rfl
    exact fresh
  · intro cause whole
    rcases hit.within with earlier | same
    · have prior : RootInstallation ms y a.place.root installs u := by
        refine ⟨m, z, w, b, hit.made, hit.write, hit.program, hit.below, ?_, cause⟩
        rw [root, ← whole]
      exact (Nat.not_le_of_gt lo (last.latest u (by omega) earlier prior)).elim
    · exact same.1

#print axioms interval_write

/-- Only complete turns after installation and before the disputed
turn change the store in which its type is judged. -/
def PriorPut (ms : Nat → Machine SourcePt) (j t : Nat) (q : Place) (_ : Option Held) : Prop :=
  ∃ i h z b d, j < i ∧ i < t ∧ MadeAt ms i h z b d ∧ d.writes = true ∧ d.place = q

/-- Only an edit above the selected path needs to be attributed to
the member. Edits at the path itself may replace its entire value. -/
theorem shortest_protects {d : Access} {p : Place}
    (shortest : ∀ i h v b e, CoveringWrite ms j t n y a i h v b e →
      d.place.path.length ≤ e.place.path.length)
    (selected : p.covers d.place = true) (hit : d.place.covers a.place = true)
    (member : ∀ i h v b e, j < i → i < t → MadeAt ms i h v b e → e.writes = true →
      e.place.covers a.place = true → ¬ OwnRelease (ms i) v e ∧ y <+: v)
    {q : Place} {value : Option Held} (put : PriorPut ms j t q value) : Protected q p := by
  obtain ⟨i, h, v, b, e, early, prior, made, written, rfl⟩ := put
  apply protect
  intro above
  have cover := ov_covers_trans above (ov_covers_trans selected hit)
  obtain ⟨program, below⟩ := member i h v b e early prior made written cover
  exact Nat.le_trans (ov_covers_iff.mp selected).2.length_le
    (shortest i h v b e ⟨early, .inl prior, made, written, program, below, cover⟩)

theorem live_type_along {T : Type} {c : Started SiteCode} {env : Env} {p : Nat}
    {rootTy : Machine SourcePt → Root → Option T}
    {declared : Machine SourcePt → Root → T → Prop} {r : Root} {ty : T}
    (live : LiveRootTypes c env rootTy declared) (run : RunTo c env ms p)
    (jt : j ≤ t) (tp : t ≤ p) (active : ∀ i, j ≤ i → i ≤ t → r.inLifetime (ms i))
    (read : rootTy (ms j) r = some ty) : rootTy (ms t) r = some ty := by
  induction t with
  | zero =>
    have eq : j = 0 := by omega
    exact eq ▸ read
  | succ t ih =>
    by_cases prior : j ≤ t
    · have lt : t < p := tp
      have reach := reaches_unordered (run.started (Nat.le_of_lt lt))
      obtain ⟨s, step⟩ := run.2 t lt
      have took := openOrdersAllowEveryStep _ _ c env _ _ s step
      have old := active t prior (Nat.le_succ _)
      have now := active _ jt (Nat.le_refl _)
      have before := ih prior (Nat.le_of_lt lt) fun i a b => active i a (Nat.le.step b)
      exact (live.reads _ (reach.tail took) r ty now).mpr
        (live.survives _ _ s reach took r old now ty ((live.reads _ reach r ty old).mp before))
    · have eq : j = t + 1 := by omega
      exact eq ▸ read

theorem prior_edits {c : Started SiteCode} {env : Env} {p : Nat} {r : Root}
    (run : RunTo c env ms p) (jt : j < t) (lt : t < p)
    (active : ∀ act name, r = .binding act name →
      act ∈ (ms (j + 1)).store.acts ∧ act ∈ (ms t).store.acts) :
    FrameStep.Edits (PriorPut ms j t) r (ms (j + 1)).store (ms t).store := by
  have start := run.started (show j + 1 ≤ p by omega)
  suffices all : ∀ u, j < u → u ≤ t → (∀ act name, r = .binding act name → act ∈ (ms u).store.acts) →
      FrameStep.Edits (PriorPut ms j t) r (ms (j + 1)).store (ms u).store from
    all t jt (Nat.le_refl _) fun act name eq => (active act name eq).2
  intro u
  induction u with
  | zero => intro h; exact (Nat.not_lt_zero j h).elim
  | succ u ih =>
    intro after bound alive
    by_cases early : j < u
    · have up : u < p := by omega
      have reach := run.started (Nat.le_of_lt up)
      obtain ⟨src, step⟩ := run.2 u up
      have rel := FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step
      have before : ∀ act name, r = .binding act name → act ∈ (ms u).store.acts := by
        intro act name eq
        have allocated := (FrameStep.inv_reaches start (FrameStep.inv_start c)).acts act (active act name eq).1
        exact (rel.numbered act (alive act name eq)).resolve_right
          (fun absent => absent (allocated_along start (run.reaches early (Nat.le_of_lt up)) allocated))
      apply (ih early (by omega) before).trans
      apply (rel.edits r fun act name eq => ⟨before act name eq, alive act name eq⟩).mono
      rintro q w ⟨e, mem, d, kind, write, place, _⟩
      obtain ⟨h, seen⟩ := List.getElem?_of_mem mem
      rw [stepEvents, List.getElem?_drop, Array.getElem?_toList] at seen
      have turn : AtTurn ms u ((ms u).trace.size + h) e := ⟨Nat.le_add_right _ h, seen⟩
      obtain ⟨x, _, made, _⟩ := turn.made_indexed run up kind
      exact ⟨u, _, e.strand, x, d, early, bound, made, write, place⟩
    · have eq : u = j := by omega
      subst u
      exact .refl

/-- A put below an empty binding cannot initialize it. Only a
whole-root write in a completed turn can invalidate emptiness. -/
theorem empty_before_definition {r : Root} {S : Store}
    (edits : FrameStep.Edits (PriorPut ms j t) r S (ms t).store)
    (empty : S.root? r = none)
    (first : ∀ i h v b e, j < i → i < t → MadeAt ms i h v b e → e.writes = true →
      e.place.root = r → e.place.path ≠ []) : (ms t).store.root? r = none := by
  suffices kept : ∀ U, FrameStep.Edits (PriorPut ms j t) r S U → U.root? r = none from
    kept _ edits
  intro U changes
  induction changes with
  | refl => exact empty
  | same _ eq ih => exact eq.trans ih
  | @put _ _ q _ _ prior root put ih =>
    obtain ⟨i, h, v, b, e, after, lt, made, writes, place⟩ := prior
    cases path : q.path with
    | nil => exact (first i h v b e after lt made writes (by rw [place, root]) (by rw [place, path])).elim
    | cons i rest =>
      obtain ⟨_, _, _, held, _⟩ := FrameStep.put_cons path put
      rw [root, ih] at held
      cases held

variable {T : Type} {tc : TypeCells T} {ty : T} {p : Place} {S U : Store}

/-- The path of a descriptor stops at the storage before reading the
last index. The same prefix protection keeps both kinds of walk. -/
theorem protected_walk {A : Place → Option Held → Prop}
    (edits : FrameStep.Edits A p.root S U)
    (safe : ∀ q w, A q w → q.root = p.root → Protected q p)
    (table : TypeCells T) (root : T) :
    RowKept.walk table S ⟨p.root, []⟩ root p.path = RowKept.walk table U ⟨p.root, []⟩ root p.path := by
  induction edits with
  | refl => rfl
  | @put v w q value _ at_ same put ih =>
    have change : Edit v w q := .inr ⟨value, put⟩
    exact ih.trans (change.walk (safe _ _ at_ same) table p.path ⟨p.root, []⟩ root rfl)
  | same _ eq ih =>
    rw [ih]
    simp only [RowKept.walk, Store.get?, eq]

theorem protected_type {A : Place → Option Held → Prop} {v v' : Owned} {want : Option T}
    (edits : FrameStep.Edits A p.root S U)
    (safe : ∀ q w, A q w → q.root = p.root → Protected q p)
    (old : S.root? p.root = some (.owned v)) (now : U.root? p.root = some (.owned v'))
    (typed : typeAtPath tc ty v p.path = want ∨ (want = some tc.word ∧ DescriptorWordAt tc ty v p.path)) :
    typeAtPath tc ty v' p.path = want ∨ (want = some tc.word ∧ DescriptorWordAt tc ty v' p.path) := by
  have same (q : Place) (root : q.root = p.root) (above : ∀ d, Protected d p → Protected d q) :
      typeAtPath tc ty v q.path = typeAtPath tc ty v' q.path := by
    have changes : FrameStep.Edits A q.root S U := root.symm ▸ edits
    have eq := protected_walk (p := q) changes (fun d w h e => above d (safe d w h (e.trans root))) tc ty
    rw [walk_owned (show S.get? ⟨q.root, []⟩ = some (.owned v) by change S.root? q.root = _; rw [root]; exact old),
        walk_owned (show U.get? ⟨q.root, []⟩ = some (.owned v') by change U.root? q.root = _; rw [root]; exact now)] at eq
    exact eq
  rcases typed with part | ⟨word, base, i, storage, path, bound, at_, elem, plain⟩
  · exact .inl ((same p rfl (fun _ h => h)).symm.trans part)
  · let q : Place := ⟨p.root, base⟩
    have eq : p = q.below [i] := by
      cases p with
      | mk r l => exact congrArg (Place.mk r) path
    have keeps := same q rfl (fun _ h => Protected.above (l := [i]) (eq ▸ h))
    exact .inr ⟨word, base, i, storage, path, bound, keeps.symm.trans at_, elem, plain⟩

#print axioms empty_before_definition
#print axioms shortest_write
#print axioms shortest_protects
#print axioms live_type_along
#print axioms protected_type

end Kernel.CallProof
