module

public import Whitefoot.ViewsProof.Written
public import Whitefoot.CallProof.MemberChildren

/-! # Operand selections in the member's own row [EFF-2, EXEC-3] -/

@[expose] public section


namespace Kernel.CallProof

attribute [local instance] PointReading.own
attribute [-instance] instPointReadingSourcePt
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

open Joins RowComparison StrandLocal

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {ms : Nat → Machine SourcePt} {p t n j : Nat} {st z : Strand SourcePt} {g fr : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s : StrandId} {k : MemberKey} {a : Access} {x : ActId}
  {fn : String} {i : Nat} {b : BodyView T} {f : Fn T K}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- While a row runs, an earlier access in the same turn cannot be
object cleanup. It belongs to the very same strand. -/
theorem FreshIn.same_turn (fresh : FreshIn ms j t n y a) (early : j < t) (ys : y <+: s)
    (run : RunningFrame c env (ms t) s z fr)
    (step : stepBy c env (ms t) s = some (ms (t + 1))) :
    ¬ Touched ms t t n a.place := by
  rintro ⟨u, m, v, act, d, since, pre, made, writes, cov⟩
  have eq : u = t := by unfold Precedes at pre; omega
  subst u
  obtain ⟨reach, _, look, empty, _⟩ := run
  have same := (cause reach (src := .strand s) step made.listed).1
  change s = v at same
  subst v
  refine fresh ⟨t, m, s, act, d, early, pre, made, writes, ?_, ys, cov⟩
  rintro ⟨_, _, actor, here, pending⟩
  cases Option.some.inj (look.symm.trans here)
  exact pending empty

/-- A selected operand before its access, with the cuts that lead
to its anchor. The last selection need not be a cut of the anchor. -/
def OperandAt (prog : Prog T K) (r : Realization T SourcePt) (m : Machine SourcePt)
    (fr : Frame SourcePt) (S : Store) (fn : String) (i : Nat) (b : BodyView T)
    (w : Bool) (d : Place) (X : PathAccess) : Prop :=
  X ∈ nodeContributes prog b i ∧ (∃ y, X.path.root = .refParam y) ∧ (w = true → X.write = true) ∧
    (∀ n ≤ (anchorSteps X.path.steps).length,
      ∃ z ∈ r.reachedAt m S fr fn i w (X.path.upTo n), z.covers d = true) ∧
    ∃ z ∈ r.reachedAt m S fr fn i w X.path, z.covers d = true

omit [TypeSys T] in
/-- If a finite path accounts for this operand, no separate information
about captured targets is used. -/
theorem operand_of_anchor {m : Machine SourcePt} {S : Store} {w : Bool} {d : Place}
    (reached : NodeReaches prog r m fr S fn i b w d)
    (summary : (∃ X ∈ nodeContributes prog b i, (∃ y, X.path.root = .refParam y) ∧
      (w = true → X.write = true) ∧ anchorSteps X.path.steps ≠ X.path.steps) →
      ∃ X, OperandAt prog r m fr S fn i b w d X) :
    ∃ X, OperandAt prog r m fr S fn i b w d X := by
  obtain ⟨_, X, mem, root, mode, cuts⟩ := reached
  by_cases plain : anchorSteps X.path.steps = X.path.steps
  · refine ⟨X, mem, root, mode, cuts, ?_⟩
    have last := cuts X.path.steps.length (by simp [plain])
    rw [show X.path.upTo X.path.steps.length = X.path by simp [CodePath.upTo]] at last
    exact last
  exact summary ⟨X, mem, root, mode, plain⟩

theorem RowPremises.operand (R : RowPremises prog c r env ms p)
    (nf : a.place.root.isFrozen = false) (lt : t < p) (run : RunningFrame c env (ms t) s z fr) (at_ : AtNode prog r fr.point fn i f b)
    {S : Store} (now : StoreAt c env ms t n S) (bound : i < b.nodes.length)
    {X : PathAccess} (op : OperandAt prog r (ms t) fr S fn i b a.writes a.place X)
    (fresh : ¬ Touched ms t t n a.place) :
    FullNode prog r (ms t) fr (ms t).store fn i b a.writes a.place := by
  obtain ⟨mem, ⟨arg, root⟩, mode, cuts, d, seen, covers⟩ := op
  have le := Nat.le_refl t
  have tp := Nat.le_of_lt lt
  have live := running_has run
  refine ⟨bound, X, mem, ⟨arg, root⟩, mode,
    R.node_covers le tp lt live now run at_ mem root nf false (fun m lem => ?_) fresh, ?_⟩
  · obtain ⟨q, hq, cov⟩ := cuts m lem
    unfold Realization.reachedAt at hq
    obtain ⟨l, hl, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨sel, selected, hq⟩ := ViewsProof.mem_places hq
    obtain ⟨_, res⟩ := reached_resolves hl
    have same : l.root = X.path.root := (reached_root res hl).trans (R.paths.rooted fn i (X.path.upTo m) _ res)
    rw [same] at selected
    exact ⟨l, hl, sel, selected, q, hq, cov⟩
  · unfold Realization.reachedAt at seen
    obtain ⟨l, hl, seen⟩ := List.mem_flatMap.mp seen
    obtain ⟨sel, selected, seen⟩ := ViewsProof.mem_places seen
    obtain ⟨_, res⟩ := reached_resolves hl
    have same := (reached_root res hl).trans (R.paths.rooted fn i X.path _ res)
    rw [same] at selected
    have named : NamedPath prog f b i X.path :=
      .inr ⟨X, mem, ⟨arg, root⟩, X.path.steps.length, by simp [CodePath.upTo]⟩
    refine reached_back nf res (R.crossed le tp lt live now run at_ named root res)
      (fun q h => ?_) hl false selected ⟨d, seen, covers⟩
    cases hit : q.covers a.place with
    | false => rfl
    | true => exact absurd (h.under hit) fresh


/-- A page may have grown since capture. Map selections still expose
the same lengths, including for an empty selection. -/
theorem captured_access {cap walk : Sel} (pre : cap.IsPrefix walk) (w : Bool) :
    cap.accessed w ⊆ walk.accessed w := by
  cases w with
  | true => exact pre.places_subset
  | false =>
    have sub := pre.places_subset
    cases cap <;> cases walk <;> simp only [Sel.IsPrefix] at pre
    · exact sub
    · obtain ⟨rfl, _, _⟩ := pre
      simp only [Sel.accessed, Sel.reach]
      split
      · intro d mem
        exact List.mem_append.mpr ((List.mem_append.mp mem).imp_left (fun h => sub h))
      · exact sub

omit [TypeSys T] in
/-- A saved target and the walk at the actual event determine the
selection, including the base retained by a captured page. -/
theorem select_capture {tc : TypeCells T} {val : Valuation} {S : Store} {act : ActId}
    {G : TargetMap} {l : Loc T} {cap : Sel} (match_ : l.selectsUnder tc val S act G cap) :
    ∃ walk, l.select tc val S act G = some walk ∧ cap.IsPrefix walk := by
  cases l with
  | path path =>
    have sel := (Bool.and_eq_true_iff.mp match_.2.1).1
    unfold locSelects at sel
    cases h : concretize tc val S act path with
    | none => simp [h] at sel
    | some walk =>
      refine ⟨walk, h, Sel.matchesCapture_prefix (steps := path.steps) ?_⟩
      simpa [h] using sel
  | cover anchor key suffix measured =>
    obtain ⟨_, start, saved, _, walk, steps, captured⟩ := match_.2.2
    refine ⟨walk, ?_, Sel.matchesCapture_prefix captured⟩
    rw [Loc.select, saved]
    exact fold_steps steps

/-- The ownership reading (#2118) identifies the operand at this event
and the map used to read it. The node correspondence supplies the
static access and its cuts. No arrival facts are used. -/
def OperandMatch (prog : Prog T K) (c : Started SiteCode) (r : Realization T SourcePt)
    (m : Machine SourcePt) (z : Strand SourcePt) (fr : Frame SourcePt)
    (fn : String) (i : Nat) (b : BodyView T) (n : Nat) (a : Access) : Prop :=
  ∀ store evs ctl, execRow z.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl →
    ((RowEvent.accesses evs)[n]?).map (rowStamp c m store z fr z.frames.tail ctl).access = some a →
    ∀ S, rowStoreBefore c m z fr n = some S →
    PassedIn (r.states fn i).openedNames S fr.act a.place → ¬ CopyRoot a.place.root →
    (∃ X ∈ nodeContributes prog b i, (∃ y, X.path.root = .refParam y) ∧
      (a.writes = true → X.write = true) ∧ anchorSteps X.path.steps ≠ X.path.steps) →
    let o := r.states fn i
    (∀ X ∈ nodeContributes prog b i, ∀ arg, X.path.root = .refParam arg → o.stepwise X.path = true) ∧
    ∃ (l : Loc T) (cap : Sel), o.sameAccess (nodeContributes prog b i) a.writes true l = true ∧
      let now := formationStore m.store S fr.act l.known.root
      concretizesB o.tc (r.val m fr) now fr.act l a.place = true ∧
      (a.writes = true → l.stored o.tc (r.val m fr) now fr.act a.place = true) ∧
      l.selectsUnder o.tc (r.val m fr) now fr.act (r.targets m fr) cap ∧
      ∃ d ∈ cap.accessed a.writes, d.covers a.place = true

/-- Only a row event at this index can require the target behind a
summary. A result named by the control does not supply such an event. -/
def SummaryOperand (prog : Prog T K) (c : Started SiteCode) (r : Realization T SourcePt)
    (m : Machine SourcePt) (z : Strand SourcePt) (fr : Frame SourcePt)
    (fn : String) (i : Nat) (b : BodyView T) (n : Nat) (a : Access) : Prop :=
  ∀ store evs ctl, execRow z.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl →
    ((RowEvent.accesses evs)[n]?).map (rowStamp c m store z fr z.frames.tail ctl).access = some a →
    ∀ S, rowStoreBefore c m z fr n = some S →
      PassedIn (r.states fn i).openedNames S fr.act a.place → ¬ CopyRoot a.place.root →
      (∃ X ∈ nodeContributes prog b i, (∃ y, X.path.root = .refParam y) ∧
        (a.writes = true → X.write = true) ∧ anchorSteps X.path.steps ≠ X.path.steps) →
      ∃ X, OperandAt prog r m fr S fn i b a.writes a.place X

omit [TypeSys T] [ContractReads K] in
theorem OperandMatch.summary {m : Machine SourcePt}
    (match_ : OperandMatch prog c r m z fr fn i b n a) :
    SummaryOperand prog c r m z fr fn i b n a := by
  intro store evs ctl ran access S now passed plain summary
  obtain ⟨steps, l, cap, same, selected, stored, held, d, mem, cover⟩ :=
    match_ store evs ctl ran access S now passed plain summary
  obtain ⟨X, contrib, mode, arg, root, member, cuts⟩ :=
    ViewsProof.contributed_location (r := r) (fn := fn) (i := i) (m := m) (fr := fr) (now := S)
      rfl same steps selected stored passed
  obtain ⟨walk, sel, pre⟩ := select_capture held
  refine ⟨X, contrib, ⟨arg, root⟩, mode, cuts, d, List.mem_flatMap.mpr ⟨l, member, ?_⟩, cover⟩
  rw [show l.root = l.known.root by cases l <;> rfl, show fr.readAct = fr.act from rfl, sel]
  exact captured_access pre _ mem

/-- The initial frame has no destinations of its own. Its row uses
the store just before the operand, and its control uses the store
before the step. -/
theorem RowPremises.first_operand (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (lt : t < p) (made : MadeAt ms t n s x a) (early : j < t) (ys : y <+: s)
    (fresh : FreshIn ms j t n y a)
    (run : RunningFrame c env (ms t) s z fr) (first : fr.act = (y, 0))
    (mine : stepBy c env (ms t) s = some (ms (t + 1))) (at_ : AtNode prog r fr.point fn i f b)
    (passed : PassedTo c env r ms p (y, 0) t a.place)
    (function : FunctionAt c env ms p fr.act)
    (summary : SummaryOperand prog c r (ms t) z fr fn i b n a) :
    FullNode prog r (ms t) fr ((ms t).store.recall (ms t).store fr.act) fn i b a.writes a.place := by
  apply FullNode.recalled
  have le := Nat.le_of_lt lt
  have step : stepAt c env (ms t) (.strand s) = some (ms (t + 1)) := mine
  have untouched := fresh.same_turn early ys run mine
  have no : ¬ SuppliedRun r ms p fr.act := by rw [first]; exact R.member_body L
  rw [← first] at passed
  obtain ⟨reach, _, look, owes, mode, rest, frames⟩ := id run
  have hy := List.mem_of_find?_eq_some look
  have hh : fr ∈ z.frames := by rw [frames]; exact List.mem_cons_self
  obtain ⟨_, _, z', lookup, why⟩ := cause reach step made.listed
  obtain rfl : z = z' := Option.some.inj (look.symm.trans lookup)
  have rowOf : ∀ {f : Frame SourcePt} {fs : List (Frame SourcePt)} {store : Store} {evs : List RowEvent} {ctl : Control SourcePt},
      StepUses.Ran c (ms t) z f fs store evs ctl → fr = f ∧ RowAt c env (ms t) s z fr ctl := fun ran => by
    obtain ⟨rfl, _⟩ := List.cons.inj (frames.symm.trans ran.frames)
    exact ⟨rfl, run, _, _, ran.row⟩
  cases why with
  | row ran stamped =>
    obtain ⟨physical, here, rfl⟩ := Option.map_eq_some_iff.mp stamped
    obtain ⟨rfl, _⟩ := rowOf ran
    obtain ⟨less, _⟩ := List.getElem?_eq_some_iff.mp here
    obtain ⟨now, hnow⟩ := prefix_store (point := fr.point) ran.row less
    have hnow : rowStoreBefore c (ms t) z fr n = some now := hnow
    have pin := passed_in passed (Nat.le_refl t) hy hh .self at_.site (.inr ⟨n, hnow⟩)
    have reaches := R.rows t lt s z fr fn i f b _ _ _ n physical now run at_ ran.row here hnow
      pin passed.1 function
    obtain ⟨X, op⟩ := operand_of_anchor reaches (summary _ _ _ ran.row (by rw [ran.frames, here]; rfl) now hnow pin passed.1)
    exact R.operand (a := physical) passed.unfrozen lt run at_ (.inr ⟨s, z, fr, run, mine,
      (List.getElem?_eq_some_iff.mp made.listed).1, hnow⟩) reaches.1 op untouched
  | control ran made _ =>
    obtain ⟨rfl, row⟩ := rowOf ran
    cases made with
    | named q mem adm =>
      rcases mem with mem | mem
      · refine R.node_written_at lt (Nat.le_refl t) row at_ mem (ov_covers_refl _) passed _ (Nat.le_refl t)
          (running_has run) ?_
        rintro ⟨u, m, _, _, _, after, pre, _⟩
        unfold Precedes at pre
        omega
      · exact (R.causes.own_place lt (Nat.le_refl t) row no mem passed).elim
    | closed q mem adm => exact (R.causes.own_place lt (Nat.le_refl t) row no mem passed).elim
    | returned q mem vs ret adm =>
      have starts : BeginsAt c env (ms j) st.id st g (ms (j + 1)) fr.act := first.symm ▸ L.begins.begins
      have dest := (kept R.run t le z hy).dests fr hh q mem j st.id st g early starts
      rw [first] at dest
      exact (L.noResult R.run ⟨_, dest, ov_covers_refl _⟩).elim
    | discarded vs ret => exact (passed.not_own rfl .self).elim
    | created kind walk v dest next is =>
      subst is
      rcases passed.2 with ⟨d, i, root, _⟩ | ⟨o, root, _, new⟩
      · cases kind <;> cases root
      · refine (new ⟨t, s, z, fr.act, Nat.le_refl t, mine, ?_, look, running_actor run, .self⟩).elim
        cases kind <;> cases root
        exact create_event reach mine look ran
  | late late =>
    cases late with
    | release owes' => exact absurd (owes'.symm.trans owes) (List.cons_ne_nil _ _)
    | emptied owes' => exact absurd (owes'.symm.trans owes) (List.cons_ne_nil _ _)
    | given owes' => exact absurd (owes'.symm.trans owes) (List.cons_ne_nil _ _)
    | copied _ _ _ _ mode' _ _ => cases mode'.symm.trans mode
    | reduced _ mode' => cases mode'.symm.trans mode
    | joined _ mode' => cases mode'.symm.trans mode
    | word _ mode' => cases mode'.symm.trans mode
    | test _ mode' => cases mode'.symm.trans mode
    | resumed _ mode' => cases mode'.symm.trans mode
    | produced mode' => cases mode'.symm.trans mode

end Kernel.CallProof
