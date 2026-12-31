module

public import Whitefoot.SafetyProof.LaunchSelection

@[expose] public section


namespace Kernel.MemberEntry

/-- The two reads at a header, after relocation into the enclosing member.
The continuation includes the pre-read of outer references. -/
def headerReads (lower upper : Place) (home : String → ActId) (names : List String)
    (next : Int → Int → List (String × Held) → SourcePt) (leave : SourcePt) : Row SourcePt :=
  .read lower fun i => .read upper fun u =>
    match i, u with
    | .owned (.int 64 false lo), .owned (.int 64 false hi) =>
      if lo < hi then readRefs home names [] fun refs => .finish (.goto (next lo hi refs))
      else .finish (.goto leave)
    | _, _ => .outside "a counted loop binder that is no u64"

theorem ordinaryHeader (f : SourceFn) (pt : SourcePt) (act : ActId) (pi : PosInfo)
    (info : posInfo f pt.pos = some pi) :
    loopHeaderRow f pt act = headerReads (Place.binding act (loopBinder pi.stmt pt.pos))
      (Place.binding act (hiddenName "upper" pt.pos)) (fun _ => act) (usedRefs f [pt.pos])
      (fun lo hi refs => { pt with phase := loopLaunchPhase, caller := some (.launch (some (lo,hi)) refs none) }) { pt with phase := leavePhase 1 } := by
  rw [loopHeaderRow, info]
  rfl

/-- Nested preparation relocates the reads. The value a read returned
already contains its selected places and is carried unchanged. -/
theorem nestedRefs (w : MemberAt) (act : ActId) (names : List String)
    (seen : List (String × Held)) (next : List (String × Held) → SourcePt) :
    w.row act (readRefs (fun _ => act) names seen fun refs => .finish (.goto (next refs))) =
      readRefs (w.home act) names seen fun refs => .finish (.goto (w.next (next refs))) := by
  induction names generalizing seen with
  | nil => simp [readRefs, MemberAt.row, MemberAt.control]
  | cons n names ih =>
    rw [readRefs, MemberAt.row, readRefs]
    have eq : w.place act (Place.binding act n) = Place.binding (w.home act n) n := by
      simp [MemberAt.place, Place.binding]
    rw [eq]
    exact congrArg (Row.read _) (funext fun h => ih (seen ++ [(n,h)]))

theorem nestedHeader (w : MemberAt) (act : ActId) (lower upper : Place)
    (names : List String) (next : Int → Int → List (String × Held) → SourcePt) (leave : SourcePt) :
    w.row act (headerReads lower upper (fun _ => act) names next leave) =
      headerReads (w.place act lower) (w.place act upper) (w.home act) names
        (fun lo hi refs => w.next (next lo hi refs)) (w.next leave) := by
  unfold headerReads
  rw [MemberAt.row]
  apply congrArg (Row.read _)
  funext i
  rw [MemberAt.row]
  apply congrArg (Row.read _)
  funext u
  split
  · split
    · exact nestedRefs w act names [] _
    · simp [MemberAt.row, MemberAt.control]
  · simp [MemberAt.row]

def UnsignedAt (s : Store) (p : Place) : Prop :=
  ∀ n, s.get? p = some (.owned (.int 64 false n)) → 0 ≤ n ∧ n < 2 ^ 64

def HeaderInput (code : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (j : Nat) (st : Strand SourcePt) (g : Frame SourcePt) : Prop :=
  ∃ i parent, ∃ frame : Frame SourcePt, ∃ fs lower upper home names leave after,
    ∃ next : Int → Int → List (String × Held) → SourcePt,
    i < j ∧ (ms i).strand? st.id = some parent ∧ parent.frames = frame :: fs ∧
    stepBy code env (ms i) st.id = some (ms (i+1)) ∧
    Code.rowAt code frame.point frame.act = headerReads lower upper home names next leave ∧
    execRow parent.reach (Code.rowAt code frame.point frame.act) (ms i).store [] =
      .ok (ms i).store after (.goto g.point) ∧
    leave ≠ g.point ∧ (∀ lo hi refs, ∃ inside,
      (next lo hi refs).caller = some (.launch (some (lo,hi)) refs inside)) ∧
    UnsignedAt (ms i).store (parent.reached lower) ∧
    UnsignedAt (ms i).store (parent.reached upper)

/-- Retain the strict predecessor and the selected physical reads of the
two endpoints and all saved references, including enclosing redirects. -/
theorem HeaderInput.reads {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
    (input : HeaderInput code env ms j st g) :
    ∃ i parent lower upper, ∃ home : String → ActId, ∃ lo hi refs inside,
      i < j ∧ (ms i).strand? st.id = some parent ∧
      stepBy code env (ms i) st.id = some (ms (i+1)) ∧
      (ms i).store.get? (parent.reached lower) = some (.owned (.int 64 false lo)) ∧
      (ms i).store.get? (parent.reached upper) = some (.owned (.int 64 false hi)) ∧
      g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
      (∀ x v, (x,v) ∈ refs → (ms i).store.get? (parent.reached (Place.binding (home x) x)) = some v) ∧
      0 ≤ lo ∧ hi < 2 ^ 64 := by
  obtain ⟨i, parent, frame, fs, lower, upper, home, names, leave, after, next, lt, strand, _, step,
    row, ran, distinct, saves, low, high⟩ := input
  rw [row, headerReads, execRow] at ran
  split at ran
  · rename_i _ _ a
    rw [execRow] at ran
    split at ran
    · rename_i _ _ b
      split at ran
      · rename_i lo hi
        split at ran
        · obtain ⟨more, dest, _, reads⟩ := prepared ran
          obtain ⟨inside, eq⟩ := saves lo hi ([] ++ more)
          rw [List.nil_append] at dest eq
          exact ⟨i, parent, lower, upper, home, lo, hi, more, inside, lt, strand, step,
            a, b, dest ▸ eq, reads, (low lo a).1, (high hi b).2⟩
        · simp only [execRow] at ran
          cases ran
          exact absurd rfl distinct
      · cases ran
    · cases ran
  · cases ran

theorem HeaderInput.saved {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
    (input : HeaderInput code env ms j st g) :
    ∃ lo hi refs inside, g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
      0 ≤ lo ∧ hi < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, lo, hi, refs, inside, _, _, _, _, _, caller, _, bounds⟩ := input.reads
  exact ⟨lo, hi, refs, inside, caller, bounds⟩

#print axioms HeaderInput.reads
#print axioms ordinaryHeader
#print axioms nestedRefs
#print axioms nestedHeader
#print axioms HeaderInput.saved

end Kernel.MemberEntry
