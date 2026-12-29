import Whitefoot.SafetyProof.LaunchTrace
import Whitefoot.SafetyProof.Contexts
import Whitefoot.SourceHandles

namespace Kernel.MemberEntry
open CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- The final reads of the actual preparatory row, after any header
operands. A direct launch with no saved references needs no such row. -/
def Preparation (code : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (j : Nat) (st : Strand SourcePt) (g : Frame SourcePt) : Prop :=
  g.point.refs = [] ∨ ∃ i parent, ∃ frame : Frame SourcePt, ∃ fs home names before after,
      ∃ next : List (String × Held) → SourcePt,
    i < j ∧ (ms i).strand? st.id = some parent ∧
    stepBy code env (ms i) st.id = some (ms (i+1)) ∧
    parent.frames = frame :: fs ∧
    RowPrefix parent.reach (Code.rowAt code frame.point frame.act) (ms i).store
      (readRefs home names [] fun refs => .finish (.goto (next refs))) (ms i).store before ∧
    execRow parent.reach (readRefs home names [] fun refs => .finish (.goto (next refs)))
      (ms i).store before = .ok (ms i).store after (.goto g.point) ∧
    ∀ refs, ∃ bounds inside, (next refs).caller = some (.launch bounds refs inside)

theorem Preparation.lookup (prep : Preparation code env ms j st g)
    {x : String} {v : Held} (mem : (x,v) ∈ g.point.refs) :
    ∃ i parent act, i < j ∧ (ms i).strand? st.id = some parent ∧
      stepBy code env (ms i) st.id = some (ms (i+1)) ∧
      (ms i).store.get? (parent.reached (Place.binding act x)) = some v ∧
      x.startsWith copyPrefix = false ∧ v.targets.isSome = true := by
  rcases prep with empty | ⟨i, parent, frame, fs, home, names, before, after, next, lt, here, edge, _, _, row, caller⟩
  · rw [empty] at mem
    contradiction
  obtain ⟨more, dest, _, reads⟩ := prepared row
  rw [List.nil_append] at dest
  obtain ⟨bounds, inside, saved⟩ := caller more
  rw [dest, SourcePt.refs, saved] at mem
  obtain ⟨listed, filter⟩ := List.mem_filter.mp mem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at filter
  exact ⟨i, parent, home x, lt, here, edge, reads x v listed, filter.1.2, filter.1.1⟩

/-- For both kinds of site, the saved values form the suffix of each
argument list. A private input earlier in the list cannot shadow one. -/
theorem savedSuffix (L : MemberLaunch code env ms p j st g es cs q y k) :
    ∃ args, (es[k.index]'L.index).2 = args ++ g.point.refs := by
  obtain ⟨s, site, ⟨f, fn, made⟩, _, _⟩ := sourceLaunchRow L
  cases form : s.form with
  | run =>
    obtain ⟨_, _, _, _, member⟩ := runAt L site form
    unfold siteMember at member
    repeat' split at member
    all_goals first | (cases member; done) | (injection member with eq; rw [← eq]; exact ⟨_, rfl⟩)
  | loop | certified =>
    rw [form] at made
    obtain ⟨pi, _, each⟩ := made
    obtain ⟨v, args⟩ := each _ (List.getElem_mem L.index)
    rw [args]
    exact ⟨_ :: _, rfl⟩

/-- A successful holder check and the action correspondence for the
particular incoming binding. The incoming root can differ from the
preparation home after an outer launch copied the reference. -/
structure Origin {Ty : Type} [DecidableEq Ty] (u : Machine SourcePt)
    (x : String) (v : Held) (c : Ctx Ty) (a : AState Ty) (place : RPlace Ty)
    (root : Root) (i : Nat) (ts : List Place) : Prop where
  holder : holderOf c place = some x
  checked : placeRejection c a place = none
  live : u.store.rootExists root = true
  targets : v.targets = some ts
  history : ∀ h, a.holders.find? (·.name == x) = some h →
    Trail root ts v.support i h u.trace a

theorem savedSelection (L : MemberLaunch code env ms p j st g es cs q y k)
    (prep : Preparation code env ms j st g)
    {Ty : Type} [DecidableEq Ty] {x : String} {v : Held} {c : Ctx Ty} {a : AState Ty}
    {place : RPlace Ty} {root : Root} {i : Nat} {ts : List Place}
    (origin : Origin (ms j) x v c a place root i ts)
    {prior rest : List (String × Held)} (saved : g.point.refs = prior ++ (x,v)::rest)
    (last : x ∉ rest.map Prod.fst) :
    (∃ n parent act, n < j ∧ (ms n).strand? st.id = some parent ∧
      stepBy code env (ms n) st.id = some (ms (n+1)) ∧
      (ms n).store.get? (parent.reached (Place.binding act x)) = some v) ∧
    Selected root ts v.support i (ms (j+1)).trace ∧
    (ms (j+1)).store.root? (.binding (y,0) x) = some v ∧
    ∃ d, Selected (.binding (y,0) x) ts v.support d (ms (j+1)).trace := by
  obtain ⟨n, parent, act, lt, here, step, read, plain, _⟩ :=
    prep.lookup (x := x) (v := v) (by rw [saved]; simp)
  obtain ⟨h, mem, found, ok⟩ := checkedHolder c a place x origin.holder origin.checked
  obtain ⟨args, suffix⟩ := savedSuffix L
  rw [saved, ← List.append_assoc] at suffix
  exact ⟨⟨n, parent, act, lt, here, step, read⟩,
    preservedSelection L origin.live ((origin.history h found).selection ok mem),
    installedSelection L _ _ _ _ suffix last plain ts origin.targets⟩

#print axioms Preparation.lookup
#print axioms savedSuffix
#print axioms savedSelection

end Kernel.MemberEntry
