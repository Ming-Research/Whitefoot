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

section
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

private theorem ownAct {P : Type} (f : Frame P) :
    @Frame.readAct P (PointReading.own P) f = f.act := rfl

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
      simp only [Loc.select, Loc.root, ownAct] at selected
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
    (ok : checks pt args installedStore wrapper caller key fr now a = true)
    (active : RunningFrame c env m s st fr) (at_ : AtNode prog r fr.point fn i f b)
    (row : execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl)
    (index : (RowEvent.accesses evs)[n]? = some a)
    (before : rowStoreBefore c m st fr n = some now)
    (old : RowReachedByNodeAt c env prog r m (fun _ => True)) :
    letI := PointReading.own SourcePt
    ∃ x ∈ nodeContributes prog b i, ∃ name, x.path.root = .refParam name ∧
      r.standsAt m fr fn i (x.path.upTo 0) = false := by
  letI := PointReading.own SourcePt
  obtain ⟨_, _, _, _, _, _, _, _, _, outside, plain⟩ := checked ok
  have node := old s st fr fn i f b store evs ctl n a now active at_ row index before (outside _) plain trivial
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
    simp only [ownAct] at selected
    simp [root, rootSel, empty] at selected

#print axioms uncheckedCut
#print axioms needsCover
end

section
variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat}
  {st : Strand SourcePt} {g : Frame SourcePt} {entries : Launch.Entries SourcePt}
  {cells : List Cell} {next : SourcePt} {y : StrandId} {k : MemberKey}

/-- An ordinary iteration may also have private argument bindings.
Check the complete installed list, including the iteration binder. -/
theorem member_noFormals (L : MemberLaunch c env ms p j st g entries cells next y k)
    (fresh : ∀ arg ∈ (entries[k.index]'L.index).2, ∀ key, arg.1 ≠ entryName key) :
    ∀ key, (ms (j + 1)).store.root? (.binding (y, 0) (entryName key)) = none := by
  intro key
  have apart : ∀ arg ∈ Launch.copies cells, arg.1 ≠ entryName key := by
    intro arg h eq
    have reserved := Launch.copyNames cells arg h
    rw [eq, SourceNames.entry key] at reserved
    contradiction
  rw [L.argument _ apart]
  exact (Launch.bindAbsent {} (y, 0) (entryName key) (entries[k.index]'L.index).2
    (fun arg mem => fresh arg mem key)).trans rfl

/-- Captured references are appended after the private inputs. Only
the appended list needs to be checked for a saved formal name. -/
theorem noFormals (L : MemberLaunch c env ms p j st g entries cells next y k)
    {pi : PosInfo}
    (argsAt : (entries[k.index]'L.index).2 = memberBindings g.act pi ++ g.point.refs)
    (fresh : ∀ arg ∈ g.point.refs, ∀ name, arg.1 ≠ entryName name) :
    ∀ name, (ms (j + 1)).store.root? (.binding (y, 0) (entryName name)) = none := by
  intro name
  have apart : ∀ arg ∈ Launch.copies cells, arg.1 ≠ entryName name := by
    intro arg h eq
    have reserved := Launch.copyNames cells arg h
    rw [eq, SourceNames.entry name] at reserved
    contradiction
  rw [L.argument _ apart, argsAt]
  refine (Launch.bindAbsent {} (y, 0) (entryName name) (memberBindings g.act pi ++ g.point.refs) ?_).trans rfl
  intro arg mem
  rcases List.mem_append.mp mem with input | cap
  · unfold memberBindings at input
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp input
    intro eq
    change "%arg." ++ n = "$in" ++ name at eq
    have chars := congrArg String.toList eq
    rw [String.toList_append, String.toList_append] at chars
    have bad : some '%' = some '$' := congrArg List.head? chars
    exact (by decide : some '%' ≠ some '$') bad
  · exact fresh arg cap name

/-- At a direct read, recover the caller from the value installed by
this launch. The empty path selects the binding in the launch store.
The launch reading must independently list this same operand. -/
theorem direct {T Q : Type} [DecidableEq T] {view : LaunchReading SourcePt Q T}
    {r : Realization T SourcePt} {fn : String} {i : Nat}
    (L : MemberLaunch c env ms p j st g entries cells next y k)
    (ok : checks (entries[k.index]'L.index).1 (entries[k.index]'L.index).2
      (ms (j + 1)).store (y, 0) g.act key fr now a = true)
    (point : r.site g.point = some (fn, i))
    (resolve : (r.states fn i).resolve ⟨.binding key, []⟩ = some (.path ⟨.binding key, []⟩))
    (listed : ContributionReading view (ms j) g k.index (r.states fn i).tc (r.val (ms j) g) (r.targets (ms j) g)
      (.path ⟨.binding key, []⟩) false) :
    InstalledRoute c env r view ms j g y k.index (entries[k.index]'L.index) cells a := by
  obtain ⟨_, _, role, _, read, place, _, bound, _⟩ := checked ok
  have saved : (entries[k.index]'L.index).1.caller = some (.call g.act) := by
    unfold SourcePt.callAct? at role
    split at role
    · rename_i d h
      exact h.trans (congrArg (fun v => some (SiteCaller.call v)) (Option.some.inj role))
    · cases role
  have apart : ∀ arg ∈ Launch.copies cells, arg.1 ≠ "%arg." ++ key := by
    intro arg h eq
    have reserved := Launch.copyNames cells arg h
    have plain := plainName_append (w := "%arg.") (by decide +kernel) (by decide +kernel) key
    rw [eq, plain] at reserved
    contradiction
  rw [place] at bound
  have mode : a.writes = false := by simp [Access.writes, read]
  refine ⟨?_, ?_, key, g.act, id, fn, i, [], .inl ⟨saved, rfl, rfl⟩, .self, point, [], .path ⟨.binding key, []⟩, resolve, apart,
    (L.argument _ apart).symm.trans bound, ?_, .inl rfl, ?_⟩
  · intro d name root
    rw [place] at root
    exact (Root.binding.inj root).1 ▸ running_allocated L.begins.begins.running
  · intro o root
    rw [place] at root
    cases root
  · have identity : MemberSelections.renamed id = id := by
      have place : Place.renamed id = id := funext Place.renamed_id
      funext sel
      cases sel <;> simp [MemberSelections.renamed, place]
    rw [Store.renamed_id, identity, mode]
    exact listed
  · intro _
    rw [mode, place, Store.renamed_id]
    exact ⟨.one (Place.binding g.act key), rfl, _, List.mem_singleton.mpr rfl, ov_covers_refl _⟩

/-- An indexed row occurrence supplies both the physical access and
the two consumers of the direct route. The prefix store is the one
returned by the executing row, even if other strands ran first. -/
theorem atRead {T Q : Type} [DecidableEq T] {view : LaunchReading SourcePt Q T}
    {r : Realization T SourcePt} {fn : String} {i : Nat} {site : SourceSite} {t n : Nat}
    {z : Strand SourcePt} {fs : List (Frame SourcePt)} {store : Store}
    {evs : List RowEvent} {ctl : Control SourcePt}
    (L : MemberLaunch c env ms p j st g entries cells next y k)
    (run : RunTo c env ms p) (early : j < t) (lt : t < p)
    (found : c.code.siteAt g.point = some site) (form : site.form = .run)
    (fresh : ∀ arg ∈ g.point.refs, ∀ name, arg.1 ≠ entryName name)
    (step : stepBy c env (ms t) y = some (ms (t + 1)))
    (look : (ms t).strand? y = some z) (ran : StepUses.Ran c (ms t) z fr fs store evs ctl)
    (here : (RowEvent.accesses evs)[n]? = some a)
    (ok : rowStoreBefore c (ms t) z fr n = some now ∧
      checks (entries[k.index]'L.index).1 (entries[k.index]'L.index).2
      (ms (j + 1)).store (y, 0) g.act key fr now a = true)
    (point : r.site g.point = some (fn, i))
    (resolve : (r.states fn i).resolve ⟨.binding key, []⟩ = some (.path ⟨.binding key, []⟩))
    (listed : ContributionReading view (ms j) g k.index (r.states fn i).tc (r.val (ms j) g) (r.targets (ms j) g)
      (.path ⟨.binding key, []⟩) false) :
    rowStoreBefore c (ms t) z fr n = some now ∧ MadeAt ms t n y (y, 0) a ∧
    (∀ opened, PassedIn opened now fr.act a.place) ∧
    PassedTo c env r ms p (y, 0) t a.place ∧
    InstalledLayer c r env ms j st g (y, 0) t n y (y, 0) a ∧
    ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a := by
  obtain ⟨act, _, role, _, read, place, _, _, _, external, plain⟩ := checked ok.2
  obtain ⟨_, _, _, _, _, _, _, _, argsAt⟩ := arguments L.site found form L.index role
  have route := direct L ok.2 point resolve listed
  have passed : PassedTo c env r ms p (y, 0) t a.place :=
    ⟨plain, .inl ⟨g.act, key, congrArg Place.root place, fun below =>
      begun_after run L.begins.begins L.begins.lt below (running_allocated L.begins.begins.running)⟩⟩
  have ordinary : ¬ PassedHandBack c r env ms t n y (y, 0) a := by
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, write, _⟩
    rw [write] at read
    cases read
  have mutable : a.place.root.immutableB = false := by rw [place]; rfl
  refine ⟨ok.1, ⟨row_listed (run.started (Nat.le_of_lt lt)) step look ran here, z, look, ?_⟩,
    external, passed, L.wrapper_layer run early lt ordinary (noFormals L argsAt fresh) route,
    L.wrapper_listed run mutable passed route⟩
  rw [Strand.actor, ran.owes, ran.frames]
  exact congrArg some act

#print axioms atRead
#print axioms noFormals
#print axioms direct
end

#print axioms checked
#print axioms installed
#print axioms fromBase
#print axioms arguments

end Kernel.CallProof.WrapperInput

namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {view : LaunchReading SourcePt Q T} {ms : Nat → Machine SourcePt} {p : Nat}

/-- At an installed member use the same launch view as the member
proof. The caller identity and listing are checked by InstalledRoute.
A member run in order has no listing and owes the row evidence alone. -/
def WrapperOperands (prog : Prog T K) (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (view : LaunchReading SourcePt Q T)
    (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ t n s x a j z st g A, t < p → MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
    ¬ PassedHandBack c r env ms t n s x a →
    BeginsAt c env (ms j) z st g (ms (j + 1)) A → j < p →
    BegunFrom c env ms p A x → PassedTo c env r ms p A t a.place →
    ¬ FunctionAt c env ms p A →
    ((∃ members cells next y k, ∃ L : MemberLaunch c env ms p j st g members cells next y k,
      A = (y, 0) ∧
      ((members[k.index]'L.index).1.callAct? = some g.act →
        (∃ site, c.code.siteAt g.point = some site ∧ site.form = .run) ∧
        ∀ arg ∈ g.point.refs, ∀ key, arg.1 ≠ entryName key) ∧
      ((members[k.index]'L.index).1.callAct? = none →
        ∀ arg ∈ (members[k.index]'L.index).2, ∀ key, arg.1 ≠ entryName key) ∧
      InstalledRoute c env r view ms j g y k.index (members[k.index]'L.index) cells a) ∨
      (env.overlap g.origin ((ms j).counts g.origin).sites = false ∧ InstalledLayer c r env ms j st g A t n s x a)) ∧
    ParentPath prog c r env ms p j t g a

omit [TypeSys T] [ContractReads K] in
theorem WrapperOperands.inputs (run : RunTo c env ms p)
    (operands : WrapperOperands prog c env r view ms p) : WrapperInputs prog c r env ms p := by
  intro t n s x a j z st g A lt made named ordinary begins jp below passed wrapper
  obtain ⟨⟨members, _, _, y, k, L, rfl, called, member, route⟩ | ⟨_, layer⟩, path⟩ :=
    operands t n s x a j z st g A lt made named ordinary begins jp below passed wrapper
  rotate_left
  · exact ⟨layer, path⟩
  obtain ⟨_, look, act⟩ := made.actor
  have jt := begun_later run begins jp below (Nat.le_of_lt lt)
    (actor_allocated (run.started (Nat.le_of_lt lt)) (List.mem_of_find?_eq_some look) act)
  refine ⟨L.wrapper_layer run jt lt ordinary ?_ route, path⟩
  obtain ⟨_, _, _, _, _, _, _, _, role, _⟩ := route
  rcases role with ⟨call, _, _⟩ | ⟨w, own, _⟩
  · have atCall : (members[k.index]'L.index).1.callAct? = some g.act := by
      simp only [SourcePt.callAct?, call]
    obtain ⟨⟨site, found, form⟩, fresh⟩ := called atCall
    obtain ⟨_, _, _, _, _, _, _, _, argsAt⟩ := WrapperInput.arguments L.site found form L.index atCall
    exact WrapperInput.noFormals L argsAt fresh
  · exact WrapperInput.member_noFormals L (member (by simp only [SourcePt.callAct?, own]))

#print axioms WrapperOperands.inputs

end Kernel.CallProof
