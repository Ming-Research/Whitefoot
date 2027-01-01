module

public import Whitefoot.SafetyProof.LaunchTrace
public import Whitefoot.SafetyProof.Contexts
public import Whitefoot.SourceHandles

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- One read of the actual preparation, with the home of the frame
that launches. No intervening step of this strand can replace its continuation. -/
def ReadAt (code : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (j : Nat) (st : Strand SourcePt) (g : Frame SourcePt) (x : String) (v : Held)
    (n : Nat) (r : Root) : Prop :=
  ∃ parent frame fs home names before after, ∃ next : List (String × Held) → SourcePt,
    n < j ∧ (ms n).strand? st.id = some parent ∧
    stepBy code env (ms n) st.id = some (ms (n+1)) ∧
    (∀ l, n < l → l < j → (ms l).strand? st.id = some st) ∧
    parent.frames = frame :: fs ∧ (∀ z, home z = homeIn frame.point.inside g.act z) ∧
    RowPrefix parent.reach (Code.rowAt code frame.point frame.act) (ms n).store
      (readRefs home names [] fun refs => .finish (.goto (next refs))) (ms n).store before ∧
    execRow parent.reach (readRefs home names [] fun refs => .finish (.goto (next refs)))
      (ms n).store before = .ok (ms n).store after (.goto g.point) ∧
    (∀ refs, ∃ bounds inside, (next refs).caller = some (.launch bounds refs inside)) ∧
    parent.reached (Place.binding (home x) x) = ⟨r, []⟩ ∧
    (x,v) ∈ g.point.refs

theorem ReadAt.lookup {x : String} {v : Held} {n : Nat} {r : Root}
    (read : ReadAt code env ms j st g x v n r) :
    (ms n).store.get? ⟨r, []⟩ = some v ∧
      x.startsWith copyPrefix = false ∧ v.targets.isSome = true := by
  obtain ⟨parent, frame, fs, home, names, before, after, next, _, _, _, _, _, _, _, row, caller, homeEq, mem⟩ := read
  obtain ⟨more, dest, _, reads⟩ := prepared row
  rw [List.nil_append] at dest
  obtain ⟨bounds, inside, saved⟩ := caller more
  rw [dest, SourcePt.refs, saved] at mem
  obtain ⟨listed, filter⟩ := List.mem_filter.mp mem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at filter
  rw [← homeEq]
  exact ⟨reads x v listed, filter.1.2, filter.1.1⟩

/-- A direct launch has no saved references. Otherwise retain the
physical root of each read, independently of later name shadowing. -/
def Preparation (code : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (j : Nat) (st : Strand SourcePt) (g : Frame SourcePt) : Prop :=
  ∀ x v, (x,v) ∈ g.point.refs → ∃ n r, ReadAt code env ms j st g x v n r

theorem Preparation.lookup (prep : Preparation code env ms j st g)
    {x : String} {v : Held} (mem : (x,v) ∈ g.point.refs) :
    ∃ n r, ReadAt code env ms j st g x v n r ∧ (ms n).store.get? ⟨r, []⟩ = some v ∧
      x.startsWith copyPrefix = false ∧ v.targets.isSome = true := by
  obtain ⟨n,r,read⟩ := prep x v mem
  exact ⟨n,r,read,read.lookup⟩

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

/-- Follow the binding at the read backwards. Each copy has the
last record of its own indexed launch, still current at the read.
Only the original root at the original event can end the chain. -/
inductive Copies (code : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (root : Root) (x : String) (v : Held) (ts : List Place) (i bound : Nat) :
    Nat → Root → Prop where
  | original (record : lastBind (ms bound).trace root = some (i, ts, v.support)) :
      Copies code env ms root x v ts i bound bound root
  | copy {n j p st g es cs q y k prior rest d fromN fromRoot}
      (launch : MemberLaunch code env ms p j st g es cs q y k)
      (earlier : j < n)
      (saved : g.point.refs = prior ++ (x,v)::rest) (last : x ∉ rest.map Prod.fst)
      (read : ReadAt code env ms j st g x v fromN fromRoot)
      (source : Copies code env ms root x v ts i bound fromN fromRoot)
      (born : lastBind (ms (j+1)).trace (.binding (y,0) x) = some (d,ts,v.support))
      (fresh : (ms j).trace.size ≤ d)
      (current : lastBind (ms n).trace (.binding (y,0) x) = some (d,ts,v.support)) :
      Copies code env ms root x v ts i bound n (.binding (y,0) x)

variable {R : Reader} {w : Witness R} {src : SourceProgram}

def Provenance (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (j : Nat) (st : Strand SourcePt)
    (g : Frame SourcePt) (x : String) (v : Held) (root : Root) (i : Nat) (ts : List Place) : Prop :=
  ∃ n r bound first state, ReadAt code env ms j st g x v n r ∧
    Copies code env ms root x v ts i bound n r ∧
    BindingSource w src code env ms bound root v ts i first state

/-- The binding `r` read at machine `n` goes back, launch by launch, to the
binding `root`, which a source event, the begin of an atomic statement or a
parameter made at index `i`. -/
def Sourced (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (root : Root) (x : String) (v : Held)
    (ts : List Place) (i n : Nat) (r : Root) : Prop :=
  ∃ bound, Copies code env ms root x v ts i bound n r ∧
    ∃ first state, BindingSource w src code env ms bound root v ts i first state

/-- One original binding followed by its trail to the launch is selected there
and has its source. -/
theorem Trail.sourced {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {j n i bound : Nat}
    {root r : Root} {x : String} {v : Held} {ts : List Place} {h : Holder R.BodyTy} {t : History}
    {a : AState R.BodyTy} (path : Trail w src code env ms j root ts v i bound h t a)
    (ok : h.invalid = none) (mem : h ∈ a.holders) (copies : Copies code env ms root x v ts i bound n r) :
    Selected root ts v.support i t ∧ Sourced w src code env ms root x v ts i n r := by
  obtain ⟨selected, origin⟩ := path.selection ok mem
  exact ⟨selected, bound, copies, origin⟩

structure Origin (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (j : Nat) (st : Strand SourcePt)
    (g : Frame SourcePt) (x : String) (v : Held) (c : Ctx R.BodyTy) (a : AState R.BodyTy)
    (place : RPlace R.BodyTy) (root : Root) (i : Nat) (ts : List Place) : Prop where
  holder : holderOf c place = some x
  checked : placeRejection c a place = none
  live : (ms j).store.rootExists root = true
  targets : v.targets = some ts
  selected : Selected root ts v.support i (ms j).trace
  history : ∀ n r, ReadAt code env ms j st g x v n r → Sourced w src code env ms root x v ts i n r

theorem savedSelection (L : MemberLaunch code env ms p j st g es cs q y k)
    (prep : Preparation code env ms j st g)
    {x : String} {v : Held} {c : Ctx R.BodyTy} {a : AState R.BodyTy}
    {place : RPlace R.BodyTy} {root : Root} {i : Nat} {ts : List Place}
    (origin : Origin w src code env ms j st g x v c a place root i ts)
    {prior rest : List (String × Held)} (saved : g.point.refs = prior ++ (x,v)::rest)
    (last : x ∉ rest.map Prod.fst) :
    Provenance w src code env ms j st g x v root i ts ∧
    Selected root ts v.support i (ms (j+1)).trace ∧
    (ms (j+1)).store.root? (.binding (y,0) x) = some v ∧
    ∃ d, Selected (.binding (y,0) x) ts v.support d (ms (j+1)).trace := by
  obtain ⟨n,r,read,_,plain,_⟩ :=
    prep.lookup (x := x) (v := v) (by rw [saved]; simp)
  obtain ⟨args, suffix⟩ := savedSuffix L
  rw [saved, ← List.append_assoc] at suffix
  obtain ⟨bound, chain, first, state, formation⟩ := origin.history n r read
  exact ⟨⟨n,r,bound,first,state,read,chain,formation⟩,
    preservedSelection L origin.live origin.selected,
    installedSelection L _ _ _ _ suffix last plain ts origin.targets⟩

#print axioms ReadAt.lookup
#print axioms Preparation.lookup
#print axioms savedSuffix
#print axioms savedSelection
#print axioms Trail.sourced

end Kernel.MemberEntry
