module

public import Whitefoot.SiteJudges

/-!
# What the choice of a source's overlap sites asks, answered once

`sitesOf` (`SiteSelection.lean`) tries one run of statements after another, and
each is judged by what its members prove by themselves. Whether a member proves
its obligations, its states and what its function's reference variables may refer
to depend on the path that leads to it, and not on the run that is tried.
`tabledAnswers` keeps each answer with that path, so that it is formed once, where
it is first asked for. `tabledAnswers_direct` proves the answers those that the
source gives.
-/

@[expose] public section


namespace Kernel

/-- What the judgment of a source's sites asks of its functions and their members. -/
@[ext] structure SiteAnswers (src : Source) where
  /-- The reading of a function, with what its reference variables may refer to. -/
  function : String → Option (FnReads × RefFlow)
  /-- Whether the declarations a function needs are read. -/
  ready : String → Bool
  /-- Whether the source gives no function a typed signature. -/
  unsigned : Unit → Bool
  /-- Whether the member inside the given ones proves each of its obligations. -/
  proved : String → List SoloMember → SoloMember → Bool
  reads : SoloReader src

/-- The answers as the source gives them. -/
def SiteAnswers.direct (prm : RowParams) (src : Source) : SiteAnswers src where
  function n := (src.fn? n).map fun f => (FnReads.of prm src f, .of (.of prm src f))
  ready n := (SiteTypes.read src).ready n
  unsigned _ := (SiteTypes.read src).signatures.isEmpty
  proved n outer m := (src.fn? n).any fun f => m.owesNothing prm src f (soloCode prm src f (outer ++ [m]))
  reads := memberReads prm src

/-! ## The members of one function -/

/-- What is known of a member, each part formed where it is first asked for. -/
structure MemberAnswers (I : ChapterInput) where
  code : Thunk (SrcCode I.chapterSetting)
  states : Thunk (List (SPt × State I.chapterSetting))
  launch : Thunk (Option (State I.chapterSetting × Option (String × String)))
  owesNothing : Thunk Bool

/-- `SitePair.launch` of a member, from the code around it and its own. -/
def launchFrom {I : ChapterInput} (fn : String) (m : SoloMember) (around own : Thunk (SrcCode I.chapterSetting)) :
    Option (State I.chapterSetting × Option (String × String)) :=
  match m with
  | .statement first _ =>
    let c := around.get
    (siteStateAt c (siteDerivationIn c) { fn, pos := first }).map (·, none)
  | .iteration q => headerLaunch own.get { fn, pos := q, tag := "header" }

section Members

variable {I : ChapterInput} (prm : RowParams) (src : Source) (f : SourceFn) (sp : SourceStateParams I.chapterSetting)

/-- What is known of the member `m` entered from the code `around`. -/
def memberAnswers (around : Thunk (SrcCode I.chapterSetting)) (m : SoloMember) : MemberAnswers I :=
  let code := Thunk.mk fun _ => enterAloneIn I f.name around.get m
  let derives := Thunk.mk fun _ => siteDerivationIn code.get
  let states := Thunk.mk fun _ => siteStatesOf code.get derives.get
  { code, states, launch := Thunk.mk fun _ => launchFrom f.name m around code
    owesNothing := Thunk.mk fun _ => (m.unprovedIn prm src f sp code.get derives.get states.get).isEmpty }

set_option genSizeOfSpec false in
/-- A member with those that lie inside it. -/
inductive MemberTree (I : ChapterInput) where
  | node (facts : MemberAnswers I) (inside : Thunk (List (SoloMember × MemberTree I)))

/-- The members among `all` that `inside` admits, entered from the code `around`.
`fuel` bounds how deep they lie. -/
def MemberTree.build (all : List SoloMember) :
    Nat → Thunk (SrcCode I.chapterSetting) → (SoloMember → Bool) → List (SoloMember × MemberTree I)
  | 0, _, _ => []
  | fuel + 1, around, inside => (all.filter inside).map fun m =>
      (m, .node (memberAnswers prm src f sp around m)
        (Thunk.mk fun _ => build all fuel (memberAnswers prm src f sp around m).code fun x =>
          m.region.isPrefixOf x.region && x != m))

/-- The member a path leads to. -/
def MemberTree.find : List (SoloMember × MemberTree I) → List SoloMember → Option (MemberAnswers I)
  | _, [] => none
  | among, m :: rest =>
    match among.find? (·.1 == m) with
    | none => none
    | some (_, .node facts inside) => if rest.isEmpty then some facts else find inside.get rest

/-- What a path leads to is known of its last member, entered from the code that
the members before it are entered in. -/
theorem MemberTree.find_build (all : List SoloMember) : ∀ (path : List SoloMember) (fuel : Nat)
    (around : Thunk (SrcCode I.chapterSetting)) (inside : SoloMember → Bool) (x : MemberAnswers I),
    MemberTree.find (MemberTree.build prm src f sp all fuel around inside) path = some x →
      ∃ outer m, path = outer ++ [m] ∧
        x = memberAnswers prm src f sp (Thunk.mk fun _ => outer.foldl (enterAloneIn I f.name) around.get) m := by
  intro path
  induction path with
  | nil =>
    intro fuel around inside x h
    unfold MemberTree.find at h
    cases h
  | cons m rest ih =>
    intro fuel around inside x h
    unfold MemberTree.find at h
    split at h
    · cases h
    rename_i m' facts more found
    have picked := List.find?_some found
    have same : m' = m := eq_of_beq picked
    have mem := List.mem_of_find?_eq_some found
    cases fuel with
    | zero =>
      unfold MemberTree.build at mem
      cases mem
    | succ fuel =>
      unfold MemberTree.build at mem
      obtain ⟨k, _, made⟩ := List.mem_map.mp mem
      obtain ⟨here, made⟩ := Prod.mk.inj made
      obtain ⟨facts_, more_⟩ := MemberTree.node.inj made
      subst here
      subst facts_
      subst more_
      subst same
      cases rest with
      | nil =>
        have done : ([] : List SoloMember).isEmpty = true := rfl
        rw [ite_eq_left done] at h
        exact ⟨[], k, rfl, (Option.some.inj h).symm⟩
      | cons y ys =>
        have more : ¬ (y :: ys).isEmpty = true := Bool.false_ne_true
        rw [ite_eq_right more] at h
        obtain ⟨outer, last, path_, known⟩ := ih fuel _ _ x h
        exact ⟨k :: outer, last, by rw [path_]; rfl, known⟩

end Members

/-! ## The functions of a source -/

/-- What is known of a function. -/
structure FnTable (I : ChapterInput) where
  fn : SourceFn
  reads : Thunk (FnReads × RefFlow)
  members : Thunk (List (SoloMember × MemberTree I))

/-- Every member a path of a function may name: each of its statements in a run
that begins at or before it in its block, and an iteration at it. -/
def SourceFn.members (f : SourceFn) : List SoloMember :=
  (fnPositions f).flatMap fun p =>
    .iteration p :: (List.range (p.getLast?.getD 0 + 1)).map fun i => .statement (p.dropLast ++ [i]) p

def fnTable {I : ChapterInput} (prm : RowParams) (src : Source) (sp : SourceStateParams I.chapterSetting)
    (f : SourceFn) : FnTable I where
  fn := f
  reads := Thunk.mk fun _ =>
    let c := FnReads.of prm src f
    (c, .of c)
  members := Thunk.mk fun _ =>
    MemberTree.build prm src f sp f.members ((fnPositions f).length + 1) (Thunk.mk fun _ => siteSymIn sp prm src f)
      fun _ => true

abbrev SiteTable (I : ChapterInput) := List (String × FnTable I)

def siteTableIn {I : ChapterInput} (prm : RowParams) (src : Source) (sp : SourceStateParams I.chapterSetting) :
    SiteTable I :=
  src.fns.filterMap fun g => (src.fn? g.name).map fun f => (g.name, fnTable prm src sp f)

def SiteTable.fn? {I : ChapterInput} (t : SiteTable I) (n : String) : Option (FnTable I) :=
  (t.find? (·.1 == n)).map (·.2)

def SiteTable.member? {I : ChapterInput} (t : SiteTable I) (n : String) (outer : List SoloMember) (m : SoloMember) :
    Option (SourceFn × MemberAnswers I) :=
  (t.fn? n).bind fun x => (MemberTree.find x.members.get (outer ++ [m])).map (x.fn, ·)

theorem siteTable_fn {I : ChapterInput} {prm : RowParams} {src : Source} {sp : SourceStateParams I.chapterSetting}
    {n : String} {x : FnTable I} (h : (siteTableIn prm src sp).fn? n = some x) :
    ∃ f, src.fn? n = some f ∧ x = fnTable prm src sp f := by
  unfold SiteTable.fn? at h
  obtain ⟨⟨k, y⟩, found, rfl⟩ := Option.map_eq_some_iff.mp h
  have picked := List.find?_some found
  have same : k = n := eq_of_beq picked
  obtain ⟨g, _, made⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
  obtain ⟨f, named, made⟩ := Option.map_eq_some_iff.mp made
  obtain ⟨here, made⟩ := Prod.mk.inj made
  exact ⟨f, by rw [← same, ← here]; exact named, made.symm⟩

theorem siteTable_member {I : ChapterInput} {prm : RowParams} {src : Source} {sp : SourceStateParams I.chapterSetting}
    {n : String} {outer : List SoloMember} {m : SoloMember} {f : SourceFn} {x : MemberAnswers I}
    (h : (siteTableIn prm src sp).member? n outer m = some (f, x)) :
    src.fn? n = some f ∧ x = memberAnswers prm src f sp
      (Thunk.mk fun _ => outer.foldl (enterAloneIn I f.name) (siteSymIn sp prm src f)) m := by
  unfold SiteTable.member? at h
  obtain ⟨t, entry, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g, named, rfl⟩ := siteTable_fn entry
  obtain ⟨y, found, made⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨here, same⟩ := Prod.mk.inj made
  have here : g = f := here
  subst here
  subst same
  obtain ⟨outer', m', path, known⟩ := MemberTree.find_build prm src g sp _ _ _ _ _ y found
  obtain ⟨rfl, last⟩ := List.append_inj' path rfl
  cases last
  exact ⟨named, known⟩

/-- The answers of a source, each formed once. -/
def tabledAnswers (prm : RowParams) (src : Source) : SiteAnswers src :=
  let types := Thunk.mk fun _ => SiteTypes.read src
  let t : SiteTable (siteInput src) := siteTableIn prm src (siteStateParams src prm)
  { function := fun n => match t.fn? n with
      | some x => some x.reads.get
      | none => (SiteAnswers.direct prm src).function n
    ready := fun n => types.get.ready n
    unsigned := fun _ => types.get.signatures.isEmpty
    proved := fun n outer m => match t.member? n outer m with
      | some (_, x) => x.owesNothing.get
      | none => (SiteAnswers.direct prm src).proved n outer m
    reads := fun k =>
      if k.withheld = {} then
        match k.path with
        | [m] =>
          match t.member? k.fn k.outer m with
          | some (f, x) => some (k.readsWith prm src f x.states x.launch)
          | none => memberReads prm src k
        | _ => memberReads prm src k
      else memberReads prm src k }

theorem soloCode_last (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (m : SoloMember) :
    soloCode prm src f (outer ++ [m]) = enterAlone src f.name (soloCode prm src f outer) m := by
  unfold soloCode
  rw [List.foldl_append]
  rfl

theorem withheldCode_none (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember) :
    withheldCode prm src f ms {} = soloCode prm src f ms := by
  unfold withheldCode SrcCode.withholding
  exact ite_eq_left rfl

private theorem memberStates_eq (prm : RowParams) (src : Source) (f : SourceFn)
    (outer : List SoloMember) (m : SoloMember) :
    (memberAnswers prm src f (siteStateParams src prm)
        (Thunk.mk fun _ => soloCode prm src f outer) m).states =
      Thunk.mk fun _ => SitePair.states prm src { f, outer, first := [m], second := [m] } false := by
    refine congrArg Thunk.mk (funext fun _ => ?_)
    have code : withheldCode prm src f (outer ++ [m]) {} = enterAlone src f.name (soloCode prm src f outer) m :=
      (withheldCode_none ..).trans (soloCode_last ..)
    show _ = siteStatesOf (withheldCode prm src f (outer ++ [m]) {})
      (siteDerivationFor src (withheldCode prm src f (outer ++ [m]) {}))
    rw [code]
    rfl

private theorem memberLaunch_eq (prm : RowParams) (src : Source) (f : SourceFn)
    (outer : List SoloMember) (m : SoloMember) :
    (memberAnswers prm src f (siteStateParams src prm)
        (Thunk.mk fun _ => soloCode prm src f outer) m).launch =
      Thunk.mk fun _ => SitePair.launch prm src { f, outer, first := [m], second := [m] } := by
    refine congrArg Thunk.mk (funext fun _ => ?_)
    cases m with
    | statement first here => rfl
    | iteration q =>
      exact congrArg (fun c => headerLaunch (I := siteInput src) c
        { fn := f.name, pos := q, tag := "header" })
        (soloCode_last prm src f outer (.iteration q)).symm

theorem tabledAnswers_direct (prm : RowParams) (src : Source) : tabledAnswers prm src = .direct prm src := by
  have known : ∀ {n outer m f} {x : MemberAnswers (siteInput src)},
      (siteTableIn prm src (siteStateParams src prm)).member? n outer m = some (f, x) →
        src.fn? n = some f ∧ x = memberAnswers prm src f (siteStateParams src prm)
          (Thunk.mk fun _ => soloCode prm src f outer) m := fun h => siteTable_member h
  apply SiteAnswers.ext
  · funext n
    show (match (siteTableIn prm src (siteStateParams src prm)).fn? n with
      | some x => some x.reads.get
      | none => (SiteAnswers.direct prm src).function n) = _
    split
    · rename_i x entry
      obtain ⟨f, named, rfl⟩ := siteTable_fn entry
      show _ = (src.fn? n).map _
      rw [named]
      rfl
    · rfl
  · rfl
  · rfl
  · funext n outer m
    show (match (siteTableIn prm src (siteStateParams src prm)).member? n outer m with
      | some (_, x) => x.owesNothing.get
      | none => (SiteAnswers.direct prm src).proved n outer m) = _
    split
    · rename_i f x entry
      obtain ⟨named, rfl⟩ := known entry
      show _ = (src.fn? n).any _
      rw [named, Option.any_some, soloCode_last]
      rfl
    · rfl
  · funext k
    obtain ⟨n, outer, path, withheld⟩ := k
    show (if withheld = {} then
        match path with
        | [m] =>
          match (siteTableIn prm src (siteStateParams src prm)).member? n outer m with
          | some (f, x) => some (SoloKey.readsWith prm src ⟨n, outer, path, withheld⟩ f x.states x.launch)
          | none => memberReads prm src ⟨n, outer, path, withheld⟩
        | _ => memberReads prm src ⟨n, outer, path, withheld⟩
      else memberReads prm src ⟨n, outer, path, withheld⟩) = memberReads prm src ⟨n, outer, path, withheld⟩
    split
    · rename_i free
      subst free
      split
      · rename_i m
        split
        · rename_i f x entry
          obtain ⟨named, rfl⟩ := known entry
          show _ = (src.fn? n).map _
          rw [named]
          have states := memberStates_eq prm src f outer m
          have launch := memberLaunch_eq prm src f outer m
          exact congrArg some (congr (congrArg (SoloKey.readsWith prm src ⟨n, outer, [m], {}⟩ f) states) launch)
        · rfl
      · rfl
    · rfl

end Kernel
