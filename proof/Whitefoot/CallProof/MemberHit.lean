module

public import Whitefoot.CallProof.MemberExternal
public import Whitefoot.CallProof.MemberLengths

/-! # A current hit read back through all intervening member steps -/

@[expose] public section


namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t n j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s : StrandId} {k : MemberKey} {x : ActId} {a : Access}

/-- The grounds of a cut concern storage and the length of a window,
not the element the access will ultimately select. -/
def CutGrounds (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt)
    (p j : Nat) (g : Frame SourcePt) (y : StrandId) (k : MemberKey) (d : Place)
    (tc : TypeCells T) (val : Valuation) (start : Option Sel) (ss : List (StepR T)) : Prop :=
  ∀ (i : Nat) (step : StepR T) (w : Place), ss[i]? = some step → w.covers d = true →
    (ss.take i).foldl (ovStep tc val (ms (j + 1)).store) start = some (.one w) →
    ListedBase view (ms j) g k.index w ∧
      (((∃ ty off, step = .page ty off) ∨ (∃ ty part, step = .part ty part)) →
        ∃ b : Access, b.place.covers (w.below [Layout.len]) = true ∧
          ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k b)

/-- For a hit in the store of the current access, use only earlier
writes, and read witnesses at strictly enclosing launches. This works
for a position word too, without treating the word as the original
path or claiming the latter has selected successfully. -/
theorem MemberInputs.member_hit (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k) (ys : y <+: s)
    (fresh : FreshIn ms j t n y a) (outer : OuterReads c env view ms p t y a)
    (from_ : BegunFrom c env ms p (y, 0) x) (passed : PassedTo c env r ms p (y, 0) t a.place)
    (refers : RefersTo (ms (j + 1)).store (y, 0) a.place.root)
    (free : ¬ Race (ms j).trace)
    {q : Nat} {s' : StrandId} {z : Strand SourcePt} {fr : Frame SourcePt}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    {u : Nat} (qu : q ≤ u) (ut : u ≤ t) (run : RunningFrame c env (ms q) s' z fr) (live : (ms u).hasFrame fr.act)
    (first : fr.act = (y, 0)) (at_ : AtNode prog r fr.point fn i f b)
    {path : CodePath} {whole l : Loc T} (contrib : NamedPath prog f b i path) {arg : String}
    (root : path.root = .refParam arg) (res : (r.states fn i).resolve path = some whole)
    (route : Route (r.states fn i).tc whole l)
    (held : whole.heldAt (r.states fn i).tc (r.val (ms q) fr) (ms q).store fr.act (r.targets (ms q) fr) = true)
    (target : whole.targetHeld (r.states fn i).tc (r.val (ms q) fr) (ms q).store fr.act (r.targets (ms q) fr) = true)
    (paths : CutGrounds view ms p j g y k a.place (r.states fn i).tc (r.val (ms q) fr)
      (walkBase (ms q).store fr.act (r.targets (ms q) fr) l) (walkSteps l))
    {write : Bool}
    (hit : Hit (r.states fn i).tc (r.val (ms q) fr) ((ms q).store.recall (ms u).store fr.act)
      fr.act (r.targets (ms q) fr) write a.place l.duringCall) :
    Hit (r.states fn i).tc (r.val (ms q) fr) (ms j).store g.act
      (r.targets (ms q) fr) write a.place l.duringCall := by
  have tp := Nat.le_of_lt lt
  have qp := Nat.le_trans qu (Nat.le_trans ut tp)
  have after := begun_later R.run L.begins.begins L.begins.lt .self qp (first ▸ running_allocated run)
  have outside := I.external R L passed refers
  have stable := I.stableCuts R.run cut lt made named history L ys fresh outer from_ passed refers free
    (fun v l V _ => outside v l (members_of_reaches (R.run.started V.begins.lt)
      (R.run.reaches V.begins.lt (Nat.le_refl _)) V.begins.listed)
      (V.origin.trans L.origin.symm) (V.count.trans L.count.symm)) ut paths
  obtain ⟨sel, selected, over⟩ := hit
  rw [R.member_select qu (Nat.le_trans ut tp) run live at_ contrib root res route held target] at selected
  obtain ⟨start, launched, covers, _⟩ := R.member_walk L after qu (Nat.lt_of_le_of_lt ut lt) run live first at_ contrib root res route passed.unfrozen
    stable selected over
  exact ⟨start, R.initial_walk I.rows L qp run first at_ contrib root res route held target launched, covers⟩

end Kernel.CallProof
