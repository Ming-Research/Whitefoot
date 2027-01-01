module

public import Whitefoot.CallProof.MemberLayer
public import Whitefoot.SourceNames
public import Whitefoot.CallProof.MemberStart
public import Whitefoot.CallProof.Removals
public import Whitefoot.CallProof.RowClimb
public import Whitefoot.SourceArguments
public import Whitefoot.CopyNames
public import Whitefoot.OwnProofs.CallEntry

/-! The special call member executes its arguments in the starter.
The private input witnesses the selection without another machine read.
A whole call using ordinary member rows does not have this role. -/

@[expose] public section


namespace Kernel.CallProof.WrapperInput

variable {pt : SourcePt} {args : Launch.Args} {installedStore now : Store}
  {wrapper caller : ActId} {key : String} {fr : Frame SourcePt} {a : Access}

/-- A direct read of a named argument. The same physical read is
checked against both the installed input and its access prefix. -/
def checks (pt : SourcePt) (args : Launch.Args) (installedStore : Store) (wrapper caller : ActId)
    (key : String) (fr : Frame SourcePt) (now : Store) (a : Access) : Bool :=
  fr.act == wrapper && fr.point == pt && pt.callAct? == some caller && pt.phase == 0 &&
  caller != wrapper && a.kind == .read && a.place == Place.binding caller key &&
  a.place.outsideCopies && args.contains ("%arg." ++ key, Held.ref a.place) &&
  installedStore.root? (.binding wrapper ("%arg." ++ key)) == some (Held.ref a.place) &&
  now.root? (.binding wrapper ("%arg." ++ key)) == some (Held.ref a.place)

/-- In particular the private selection has not turned the read into
an access of the wrapper's own storage. -/
theorem checked (ok : checks pt args installedStore wrapper caller key fr now a = true) :
    fr.act = wrapper ∧ fr.point = pt ∧ pt.callAct? = some caller ∧ pt.phase = 0 ∧
    a.kind = .read ∧ a.place = Place.binding caller key ∧
    ("%arg." ++ key, Held.ref a.place) ∈ args ∧
    installedStore.root? (.binding wrapper ("%arg." ++ key)) = some (Held.ref a.place) ∧
    now.root? (.binding wrapper ("%arg." ++ key)) = some (Held.ref a.place) ∧
    (∀ opened, PassedIn opened now fr.act a.place) ∧ ¬ CopyRoot a.place.root := by
  simp only [checks, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨act, point⟩, saved⟩, phase⟩, ne⟩, kind⟩, place⟩, plain⟩, supplied⟩, first⟩, current⟩ := ok
  refine ⟨act, point, saved, phase, kind, place, supplied, first, current, ?_, ?_⟩
  · intro _
    exact .inl ⟨caller, key, congrArg Place.root place, act.symm ▸ ne⟩
  · rintro ⟨b, i, root⟩
    have reserved : (copyName i).startsWith copyPrefix = true := by
      rw [copyName, String.startsWith_string_iff, String.toList_append]
      exact ⟨_, rfl⟩
    simp [Place.outsideCopies, root, reserved] at plain

private theorem indexed {P Q : Type} {f : P → Except String Q} {xs : List P} {ys : List Q}
    (ok : xs.mapM f = .ok ys) {i : Nat} (bound : i < ys.length) :
    ∃ h : i < xs.length, f xs[i] = .ok ys[i] := by
  induction xs generalizing ys i with
  | nil =>
    simp only [List.mapM_nil] at ok
    cases ok
    exact (Nat.not_lt_zero i bound).elim
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y, here, ok⟩ := SiteCode.bind_ok ok
    obtain ⟨rest, later, ok⟩ := SiteCode.bind_ok ok
    cases ok
    cases i with
    | zero => exact ⟨Nat.zero_lt_succ _, here⟩
    | succ i =>
      obtain ⟨h, eq⟩ := ih later (i := i) (Nat.lt_of_succ_lt_succ bound)
      exact ⟨Nat.succ_lt_succ h, eq⟩

/-- Recover the actual list, including the captured references after
the named inputs. A sibling's index cannot be substituted here. -/
theorem arguments {c : Started SiteCode} {m : Machine SourcePt} {st : Strand SourcePt}
    {g : Frame SourcePt} {entries : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
    {s : SourceSite} {i : Nat} (site : AtSite c m st g entries cells next)
    (found : c.code.siteAt g.point = some s) (form : s.form = .run)
    (bound : i < entries.length) (role : entries[i].1.callAct? = some caller) :
    ∃ h : i < s.positions.length, ∃ f pi, c.code.base.source.fn? s.fn = some f ∧
      posInfo f s.positions[i] = some pi ∧ g.point.inside = none ∧ caller = g.act ∧
      entries[i].1 = s.entry g.act s.positions[i] ∧
      entries[i].2 = memberBindings g.act pi ++ g.point.refs := by
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  obtain ⟨s', here, ⟨f, fn, made⟩, _⟩ := SiteCode.launch_row (c := c.code) row
  obtain rfl := Option.some.inj (here.symm.trans found)
  simp only [form] at made
  obtain ⟨h, at_⟩ := indexed made bound
  unfold siteMember at at_
  split at at_
  · cases at_
  rename_i pi info
  split at at_
  · cases at_
  split at at_
  · cases at_
  split at at_
  · rename_i yes
    have eq := Except.ok.inj at_
    rw [← eq] at role
    have outside := (Bool.and_eq_true_iff.mp yes).1
    refine ⟨h, f, pi, fn, info, by simpa using outside, (Option.some.inj role).symm, ?_, ?_⟩ <;>
      rw [← eq]
  · have eq := Except.ok.inj at_
    rw [← eq] at role
    simp only [MemberAt.next_called] at role
    cases role

#print axioms checked
#print axioms arguments

end Kernel.CallProof.WrapperInput
