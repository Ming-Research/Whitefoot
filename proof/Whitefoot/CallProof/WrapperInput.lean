import Whitefoot.CallProof.MemberStart
import Whitefoot.CallProof.Removals
import Whitefoot.CallProof.RowClimb
import Whitefoot.SourceArguments
import Whitefoot.CopyNames
import Whitefoot.OwnProofs.CallEntry

/-! The special call member executes its arguments in the starter.
The private input witnesses the selection without another machine read.
A whole call using ordinary member rows does not have this role. -/

namespace Kernel.CallProof.WrapperInput

variable {pt : SourcePt} {args : Launch.Args} {given now : Store}
  {wrapper caller : ActId} {key : String} {fr : Frame SourcePt} {a : Access}

/-- A direct read of a named argument. The same physical read is
checked against both the installed input and its access prefix. -/
def checks (pt : SourcePt) (args : Launch.Args) (given : Store) (wrapper caller : ActId)
    (key : String) (fr : Frame SourcePt) (now : Store) (a : Access) : Bool :=
  fr.act == wrapper && fr.point == pt && pt.callAct? == some caller && pt.phase == 0 &&
  caller != wrapper && a.kind == .read && a.place == Place.binding caller key &&
  a.place.outsideCopies && args.contains ("%arg." ++ key, Held.ref a.place) &&
  given.root? (.binding wrapper ("%arg." ++ key)) == some (Held.ref a.place) &&
  now.root? (.binding wrapper ("%arg." ++ key)) == some (Held.ref a.place)

/-- In particular the private selection has not turned the read into
an access of the wrapper's own storage. -/
theorem checked (ok : checks pt args given wrapper caller key fr now a = true) :
    fr.act = wrapper ∧ fr.point = pt ∧ pt.callAct? = some caller ∧ pt.phase = 0 ∧
    a.kind = .read ∧ a.place = Place.binding caller key ∧
    ("%arg." ++ key, Held.ref a.place) ∈ args ∧
    given.root? (.binding wrapper ("%arg." ++ key)) = some (Held.ref a.place) ∧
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

/-- Use the same installation equation for ordered and taken sites.
Copy initialization cannot replace a private argument. -/
theorem installed {m n : Machine SourcePt} {o : StrandId} {taken : Bool}
    {entries : Launch.Entries SourcePt} {extra : Launch.Args} {store : Store} {i : Nat}
    (batch : Launch.Installed m n o taken entries extra store)
    (entry : entries[i]? = some (pt, args)) (distinct : (args.map Prod.fst).Nodup)
    (input : ("%arg." ++ key, Held.ref (Place.binding caller key)) ∈ args) :
    let child := (o ++ [(m.counts o).started + i], 0)
    n.store.root? (.binding child ("%arg." ++ key)) = some (.ref (Place.binding caller key)) := by
  have plain := plainName_append (w := "%arg.") (by decide +kernel) (by decide +kernel) key
  exact ((batch.entry i _ entry).2.2.2 _ plain).trans (bindArgs_lookup _ _ _ distinct input)

/-- Resolve a source occurrence in the statement's scope, then
check its direct read against the installation at this member index. -/
theorem fromBase {m n : Machine SourcePt} {o : StrandId} {taken : Bool}
    {entries : Launch.Entries SourcePt} {extra : Launch.Args} {store : Store} {i : Nat}
    {pi : PosInfo} {refs : Launch.Args} {tok : Tok}
    (batch : Launch.Installed m n o taken entries extra store)
    (entry : entries[i]? = some (pt, args)) (distinct : (args.map Prod.fst).Nodup)
    (givenArgs : args = memberBindings caller pi ++ refs)
    (base : Tree.node "pbase" [.leaf tok] ∈ pi.stmt.subtrees)
    (lookup : pi.scope.lookup tok.text = some key)
    (actor : wrapper = (o ++ [(m.counts o).started + i], 0))
    (frame : fr.act = wrapper) (point : fr.point = pt)
    (role : pt.callAct? = some caller) (phase : pt.phase = 0)
    (apart : caller ≠ wrapper) (read : a.kind = .read)
    (place : a.place = Place.binding caller key) (plain : a.place.outsideCopies = true)
    (kept : now.root? (.binding wrapper ("%arg." ++ key)) =
      n.store.root? (.binding wrapper ("%arg." ++ key))) :
    checks pt args n.store wrapper caller key fr now a = true := by
  have input : ("%arg." ++ key, Held.ref (Place.binding caller key)) ∈ args := by
    rw [givenArgs]
    apply List.mem_append_left
    unfold memberBindings
    exact List.mem_map.mpr ⟨key, List.mem_eraseDups.mpr
      (List.mem_filterMap.mpr ⟨_, base, lookup⟩), rfl⟩
  have bound : n.store.root? (.binding wrapper ("%arg." ++ key)) = some (.ref a.place) := by
    rw [actor, place]
    exact installed batch entry distinct input
  rw [← place] at input
  simp only [checks, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.contains_iff_mem]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨frame, point⟩, role⟩, phase⟩, apart⟩, read⟩, place⟩, plain⟩, input⟩, bound⟩,
    kept.trans bound⟩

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
    ∃ (h : i < s.positions.length) f pi, c.code.base.source.fn? s.fn = some f ∧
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

section
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

/-- With no saved formal a plain path cannot supply the bare cut,
even via a position read. A cover can use the target table instead. -/
theorem needsCover {P T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {r : Realization T P} {m : Machine P} {frame : Frame P}
    {fn : String} {i : Nat} {b : BodyView T} {write : Bool} {d : Place}
    (paths : PathsResolveByStep prog r)
    (empty : ∀ name, m.store.root? (.binding frame.act (entryName name)) = none)
    (node : NodeReaches prog r m frame now fn i b write d) :
    ∃ x ∈ nodeContributes prog b i, ∃ name base target suffix measured,
      x.path.root = .refParam name ∧
      (r.states fn i).resolve (x.path.upTo 0) = some (.cover base target suffix measured) := by
  obtain ⟨_, x, listed, ⟨name, formal⟩, _, cuts⟩ := node
  obtain ⟨z, hit, _⟩ := cuts 0 (Nat.zero_le _)
  unfold Realization.reachedAt at hit
  obtain ⟨loc, reached, selected⟩ := List.mem_flatMap.mp hit
  unfold OverlapAt.reached at reached
  cases res : (r.states fn i).resolve (x.path.upTo 0) with
  | none => simp [res] at reached
  | some l =>
    cases l with
    | cover base target suffix measured =>
      exact ⟨x, listed, name, base, target, suffix, measured, formal, res⟩
    | path p =>
      have root : p.root = .refParam name := (paths.rooted fn i _ _ res).trans formal
      have fromPath : ∃ q : RPlace T, loc = .path q ∧ q.root = p.root := by
        simp only [res, List.mem_cons] at reached
        rcases reached with rfl | pos
        · exact ⟨p, rfl, rfl⟩
        split at pos
        · cases pos
        · simp only [Loc.positionReads] at pos
          obtain ⟨ss, _, rfl⟩ := List.mem_map.mp pos
          exact ⟨_, rfl, rfl⟩
      obtain ⟨q, rfl, same⟩ := fromPath
      have missing : concretize (r.states fn i).tc (r.val m frame)
          (formationStore m.store now frame.act q.root) frame.act q = none := by
        cases result : concretize (r.states fn i).tc (r.val m frame)
            (formationStore m.store now frame.act q.root) frame.act q with
        | none => rfl
        | some sel =>
          obtain ⟨_, found, _⟩ := rooted_walk result
          simp [same, root, formationStore, rootSel, Store.root?_setRoot_self, empty] at found
      simp only [Loc.select, Loc.root] at selected
      rw [missing] at selected
      cases selected

/-- The former row requirement forces an unvalidated cover at this
read if the wrapper has no saved formal. This does not assume that a
source witness validates all bare cuts. -/
theorem uncheckedCut {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {r : Realization T SourcePt} {m : Machine SourcePt}
    {c : Started SiteCode} {env : Env} {s : StrandId} {st : Strand SourcePt}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {n : Nat}
    (paths : PathsResolveByStep prog r)
    (empty : ∀ name, m.store.root? (.binding fr.act (entryName name)) = none)
    (ok : checks pt args given wrapper caller key fr now a = true)
    (active : RunningFrame c env m s st fr) (at_ : AtNode prog r fr.point fn i f b)
    (row : execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl)
    (index : (RowEvent.accesses evs)[n]? = some a)
    (before : rowStoreBefore c m st fr n = some now)
    (old : RowReachedByNodeAt c env prog r m) :
    ∃ x ∈ nodeContributes prog b i, ∃ name, x.path.root = .refParam name ∧
      r.standsAt m fr fn i (x.path.upTo 0) = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, outside, plain⟩ := checked ok
  have node := old s st fr fn i f b store evs ctl n a now active at_ row index before (outside _) plain
  obtain ⟨x, mem, name, base, target, suffix, measured, formal, res⟩ := needsCover paths empty node
  refine ⟨x, mem, name, formal, Bool.eq_false_iff.mpr ?_⟩
  intro stands
  simp only [Realization.standsAt, res, Option.any_some, Bool.and_eq_true] at stands
  obtain ⟨held, valid⟩ := stands
  cases lookup : r.targets m fr target with
  | none => simp [Loc.targetHeld, lookup] at valid
  | some sel =>
    obtain ⟨_, selected, _⟩ := target_roots held valid lookup
    have root : base.root = .refParam name := (paths.rooted fn i _ _ res).trans formal
    change rootSel m.store fr.act base.root = some _ at selected
    simp [root, rootSel, empty] at selected

#print axioms uncheckedCut
#print axioms needsCover
end

#print axioms checked
#print axioms installed
#print axioms fromBase
#print axioms arguments

end Kernel.CallProof.WrapperInput
