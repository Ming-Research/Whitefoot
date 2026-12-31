module

public import Whitefoot.DescribeProof.KnownReferents.Source
public import Whitefoot.DescribeProof.LedSupplied

/-!
# Paths inherited from an earlier borrow (#2191)

A run can start at a path recovered from a reference's definition.
Its subscripts, if any, are wildcards. The filter in `runSource` thus
leaves no offset whose producer would belong to an earlier transfer.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof DescribeProof.KnownReferents DescribeProof.RootTypes

variable {σ : StateSetting} {f : SourceFn} {prm : RowParams} {src : Source}
  {sp : SourceStateParams σ} {bound : List (String × Owned)}

def Wild (path : SPath) : Prop := ∀ i, SStep.index i ∈ path → i = "*"

theorem Wild.append {a b : SPath} (x : Wild a) (y : Wild b) : Wild (a ++ b) := by
  intro i h
  exact (List.mem_append.1 h).elim (x i) (y i)

theorem Wild.empty {path : SPath} (wild : Wild path) (clear : (!path.contains (.index "*")) = true) :
    path.subscripts = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro i mem
  obtain ⟨s, inside, hit⟩ := List.mem_filterMap.1 mem
  cases s with
  | field | payload => cases hit
  | index j =>
    rw [wild j inside] at inside
    simp [inside] at clear

theorem wild_steps : ∀ {ss : List Tree} {path : SPath}, ss.mapM wildStep = some path → Wild path
  | [], _, h => by cases h; intro i mem; cases mem
  | s :: ss, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨first, one, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨tail, more, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    intro i mem
    rcases List.mem_cons.1 mem with eq | later
    · subst first
      unfold wildStep at one
      split at one <;> first | cases one | split at one <;> cases one <;> rfl
    · exact wild_steps (ss := ss) more i later

/-- Follow all the copies, allowing a proper part at each borrow.
The parameter at the start of the chain supplies the whole-root witness. -/
theorem within_source (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) :
    ∀ n, n ≤ (fnPositions f).length + 1 → ∀ pos r rp,
    referentWithin f (fnPositions f) n pos r = some rp →
    Wild rp.path ∧ ∀ y, rp.root = referentName y → ∃ x, Points f x rp.root := by
  intro n
  induction n with
  | zero => intro _ pos r rp h; unfold referentWithin at h; cases h
  | succ n ih =>
    intro le pos r rp h
    have original := h
    unfold referentWithin at h
    obtain ⟨_, h⟩ := guarded h
    split at h
    · next root static =>
      cases h
      exact ⟨(fun _ mem => by cases mem), fun _ _ => ⟨r, pos, within_points le original rfl rfl⟩⟩
    obtain ⟨⟨q, p, payload⟩, source, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨here, _, _, kind⟩ := source_of source
    have last : Wild payload := by
      rcases kind with ⟨_, rfl⟩ | arm
      · intro i mem; cases mem
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := arm
      intro i mem
      cases List.mem_singleton.1 mem
    dsimp only at h
    split at h
    · next y steps _ =>
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
      have local_ := binding_no_referent reads hf (scope_root here hb)
      have base : ∀ path, Wild path → Wild ([] ++ path ++ payload) :=
        fun path wild => wild.append last
      cases steps with
      | nil =>
        obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
        cases start
        obtain ⟨_, wild, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        unfold wildPath at wild
        exact ⟨base _ (wild_steps wild), fun x eq => False.elim (local_ x eq)⟩
      | cons s rest =>
        dsimp only at h
        split at h
        · obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨above, inner, eq⟩ := Option.map_eq_some_iff.1 start
          cases eq
          obtain ⟨_, wild, h⟩ := Option.bind_eq_some_iff.1 h
          cases h
          unfold wildPath at wild
          have first := ih (Nat.le_of_succ_le le) q b above inner
          exact ⟨(first.1.append (wild_steps wild)).append last, first.2⟩
        · obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
          cases start
          obtain ⟨_, wild, h⟩ := Option.bind_eq_some_iff.1 h
          cases h
          unfold wildPath at wild
          exact ⟨base _ (wild_steps wild), fun x eq => False.elim (local_ x eq)⟩
    · cases h


variable {acts : List (Act σ)} {rd : ActReads σ}

def FromPath (f : SourceFn) (acts : List (Act σ)) (root : String) (path : SPath) : Prop :=
  (∀ y ∈ f.params, root = referentName y → ∃ x, Points f x root) ∧
  ∀ i ∈ path.subscripts, Supplied acts i ∧ OffsetName i

def FromRun (f : SourceFn) (acts : List (Act σ)) (run : RunSource) : Prop :=
  ∀ r path, run.place = some (r, path) → FromPath f acts r path

def FromCapture (f : SourceFn) (acts : List (Act σ)) (q : PlaceAt) : Prop :=
  ∀ rp, q.referent.filter (fun r => !r.path.contains (.index "*")) = some rp →
    FromPath f acts rp.root rp.path

theorem from_run {q : PlaceAt} {run : RunBorrow} {ty : σ.Ty} {out : RunSource}
    (direct : ∀ r, q.root = some r → FromPath f acts r q.path)
    (capture : FromCapture f acts q)
    (offsets : ∀ i ∈ q.path.subscripts, Supplied acts i ∧ OffsetName i)
    (found : runSource rd run q ty = some out) : FromRun f acts out := by
  unfold runSource at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  dsimp only at found
  split at found
  · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    cases found
    intro r path h
    obtain ⟨rp, hrp, eq⟩ := Option.map_eq_some_iff.1 h
    cases eq
    exact capture rp hrp
  · split at found
    · next r hr =>
      cases found
      intro y path h
      cases h
      exact direct r hr
    · split at found
      · next rp hrp =>
        cases found
        intro y path h
        cases h
        obtain ⟨root, earlier⟩ := capture rp (Option.filter_eq_some_iff.1 hrp).1
        refine ⟨root, ?_⟩
        intro i mem
        unfold SPath.subscripts at mem
        rw [List.filterMap_append] at mem
        exact (List.mem_append.1 mem).elim (earlier i) (offsets i)
      · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        cases found
        intro y path h
        cases h

end Kernel.LedAlike
