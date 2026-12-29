import Whitefoot.DescribeProof.InPlaceExit

/-!
# A call on the first and last row of an activation (#2192)

The two table entries made by an exit with a call cannot have a
`Traced` exit in the machines through the first ready frame. A
`CallEnded` witness needs a machine strictly later than the calling row.
-/

namespace Kernel.InPlaceExitTrace

variable {R : Reader} {src : SourceProgram} {s : StrandId} {act : ActId}

/-- No row of this activation strictly precedes the newest machine. -/
def First (s : StrandId) (act : ActId) (ms : List (Machine SourcePt)) : Prop :=
  ∀ now prior, (now :: prior) <:+ ms → ∀ made earlier, (made :: earlier) <:+ prior →
    ∀ g : Frame SourcePt, g.readAct = act → ¬ Ready made s g

def AtCall (R : Reader) (src : SourceProgram) (q : SPt) : Prop :=
  ∃ p before info after, SymCode.into (R.symbolic src) q = .continuation p before info after

theorem no_trace {ms : List (Machine SourcePt)} {q : SPt} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} (trace : R.Traced src s act ms q a inputs) (first : First s act ms)
    (atCall : AtCall R src q ∨ ∃ p acts, SymCode.into (R.symbolic src) q = .step p acts ∧ AtCall R src p) :
    False := by
  induction trace with
  | entry ms p sig a into _ _ _ =>
    rcases atCall with ⟨_, _, _, _, eq⟩ | ⟨_, _, eq, _⟩ <;> rw [into] at eq <;> cases eq
  | along ms p q a b before after _ step _ ih =>
    cases step with
    | step _ _ acts st _ _ _ _ into _ _ =>
      rcases atCall with ⟨_, _, _, _, eq⟩ | ⟨_, _, eq, call⟩
      · rw [into] at eq
        cases eq
      · cases into.symm.trans eq
        exact ih first (.inl call)
    | join _ _ _ _ _ _ _ _ _ _ _ _ into _ _ _
    | headerEnter _ _ _ _ _ _ _ _ _ into _ _
    | headerNext _ _ _ _ _ _ _ _ _ _ _ _ into _ _ _ _
    | invariant _ _ _ _ _ _ _ _ _ _ into _ _ =>
      rcases atCall with ⟨_, _, _, _, eq⟩ | ⟨_, _, eq, _⟩ <;> rw [into] at eq <;> cases eq
  | returned ms p q a b before after a1 args a2 _ _ ended _ =>
    obtain ⟨now, prior, made, earlier, g, _, _, _, _, _, _, sub, row, _⟩ := ended
    exact first now prior sub made earlier row.before g row.own row.ready
  | later m ms p a inputs _ ih =>
    exact ih (fun now prior sub => first now prior (sub.trans (List.suffix_cons _ _))) atCall
  | settles m prior f a inputs _ _ _ _ _ _ ih => exact ih first atCall

/-- The exit condition before the current row was admitted. -/
def OldEndsAt (R : Reader) (src : SourceProgram) (n : Machine SourcePt) (later : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (rs : List Owned) (atEnd : Machine SourcePt) : Prop :=
  ∃ x ∈ (R.symbolic src).exits, { x.point with tag := "" } = SPt.of f.point ∧
    ∃ last to_, R.Traced src s f.readAct (n :: later) x.point last to_ ∧
      R.EndReads src f.act f.point.fn last (R.reading src n later s f) atEnd ∧
      ∀ st, R.stateAt src x.point = some st → ∀ v, to_ v → CoversUnder (R.setting src) st last v →
        contentIn (evalAll (R.setting src) v st) (st.canon x.value) = some (.owned (packResults rs))

theorem no_direct_exit {m : Machine SourcePt} {prior : List (Machine SourcePt)} {f : Frame SourcePt}
    (first : First s f.readAct (m :: prior))
    (only : ∀ y ∈ (R.symbolic src).exits, { y.point with tag := "" } = SPt.of f.point →
      ∃ p acts, SymCode.into (R.symbolic src) y.point = .step p acts ∧ AtCall R src p)
    (rs : List Owned) (atEnd : Machine SourcePt) : ¬ OldEndsAt R src m prior s f rs atEnd := by
  rintro ⟨y, mem, here, _, _, traced, _⟩
  exact no_trace traced first (.inr (only y mem here))

/-- The old evidence still suffices for any ordinary return. -/
theorem ordinary {m : Machine SourcePt} {prior : List (Machine SourcePt)} {f : Frame SourcePt}
    {rs : List Owned} {atEnd : Machine SourcePt} (old : OldEndsAt R src m prior s f rs atEnd) :
    R.EndsAt src m prior s f rs atEnd := by
  obtain ⟨y, mem, here, a, out, traced, reads, value⟩ := old
  exact ⟨y, mem, here, a, out, .inl traced, reads, value⟩

end Kernel.InPlaceExitTrace
