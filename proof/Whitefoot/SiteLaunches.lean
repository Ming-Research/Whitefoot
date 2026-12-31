module

public import Whitefoot.LaunchPlacesProof
public import Whitefoot.RootNames
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.ReferenceLedger
public import Whitefoot.StatementCover
public import Whitefoot.TypeProof.Subscripts

/-!
# What the places of a derived site stand for at its launch (PAR-1, PAR-2)

The reading of a source's sites that `launchDenotes` takes (`siteReading`),
for a run, a counted loop and one with a certificate alike. The containers of
a place are selected in the store of the launching machine. An offset has the
value a visit of its member (`MemberVisits`) reads where the statement that
evaluates it begins, by the time the visit stands where the access is made
(`standsAt`), so an offset an iteration computes has
the value that iteration gives it, and not one the launch would. A visit runs
the member alone from the launch and may go on as a member of a site inside it. An offset that
the formation of an outer reference captured has the value it had at that
formation. A header outside the member gives its last selection at launch
(`launchOffset`, `headerTarget`). A header within the member gives its
offsets at the last arrival in the visit. A private unknown tail is
covered by its known prefix in the launch store.

A site inside a member of another is launched by a frame whose activation holds
none of the bindings declared outside that member. A place names a binding by
its name, which one position of the source declares, so the store is read with
those bindings and the launching activation's of the same names exchanged
(`swapOwner`). An exchange is its own inverse, so places apart in the store read
so are apart in the machine.

The judges separate as OWN-7 requires or exclude simultaneous accesses
(`siteCode_separatesAsOwn7`). For parameters the enclosing row must cover
both the original paths and their call-time widenings. The remaining
conditions are that the derivation's answers are true, that two accesses answered never
both made are not both made and that two offsets that are one value have one
number (`SiteAnswersHold`), that the places the row keeps apart are apart
(`SiteParametersApart`) and that the references are well formed
(`SiteReferencesHold`).

A place of this reading selects by its root and its offsets alone, one through
ranges too (`concretize_kept`): a container the member itself writes keeps the
slots its offsets name. Of a place with no range the path is named besides
(`concretize_plain`), so the element an access reaches is the one the launch's
store names (`withSteps_element`).
-/

@[expose] public section


namespace Kernel

/-- The launching machine's store with its roots named as the launching frame
names them. -/
def launchStore (m : Machine SourcePt) (f : Frame SourcePt) : Store :=
  m.store.renamed (swapOwner f.act (homeIn f.point.inside f.act))

/-- Only launches in an atomic body can see the opening. Parameter
snapshots keep their own namespace, even for arbitrary input strings. -/
def inAtomicBody (src : Source) (pt : SourcePt) : Bool :=
  (src.fn? pt.fn).any fun fn => (atomicAround fn.body pt.pos).isSome

def openingKey (act : ActId) : Root → Bool
  | .binding a x => a == act && namesOpened x && !isEntryName x
  | _ => false

/-- A state root names a whole object. Renaming activations leaves its
target alone. Never consult the current binder for a missing opening. -/
def stateEntries (L : Ledger) (act : ActId) : List (Root × Held) :=
  (L.opened act).filterMap fun (x, p) =>
    let r := Root.binding act x
    match p with
    | ⟨.state o, []⟩ => if openingKey act r then some (r, .ref ⟨.state o, []⟩) else none
    | _ => none

def siteStore (src : Source) (L : Ledger) (m : Machine SourcePt) (f : Frame SourcePt) : Store :=
  let st := launchStore m f
  if inAtomicBody src f.point then
    { st with roots := stateEntries L f.act ++ st.roots.filter fun e => !openingKey f.act e.1 }
  else st

private theorem state_entry {L : Ledger} {act : ActId} {e : Root × Held} (h : e ∈ stateEntries L act) :
    openingKey act e.1 = true ∧ passedOutside act e = true ∧ rangeHeldOk e = true := by
  obtain ⟨⟨x, p⟩, _, made⟩ := List.mem_filterMap.mp h
  dsimp only at made
  split at made
  · split at made
    · cases made
      exact ⟨by assumption, by simp [passedOutside, Held.targets, outsideAct, Held.support,
        Held.base, Held.selectors, RefSupport.places], rfl⟩
    · cases made
  · cases made

private theorem find_ordinary {act : ActId} {r : Root} (ordinary : openingKey act r = false)
    (xs : List (Root × Held)) :
    (xs.filter fun e => !openingKey act e.1).find? (·.1 == r) = xs.find? (·.1 == r) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    by_cases same : e.1 = r
    · simp [same, ordinary]
    · cases key : openingKey act e.1 <;> simp [key, same, ih]

theorem siteStore_ordinary (src : Source) (L : Ledger) (m : Machine SourcePt) (f : Frame SourcePt)
    (r : Root) (ordinary : openingKey f.act r = false) :
    (siteStore src L m f).root? r = (launchStore m f).root? r := by
  have missing : (stateEntries L f.act).find? (·.1 == r) = none := by
    apply List.find?_eq_none.mpr
    intro e mem eq
    have key := (state_entry mem).1
    rw [eq_of_beq eq, ordinary] at key
    cases key
  unfold siteStore
  dsimp only
  split
  · simp only [Store.root?, List.find?_append, missing, Option.none_or, find_ordinary ordinary]
  · rfl

theorem siteStore_wellFormed (src : Source) (L : Ledger) {m : Machine SourcePt} {f : Frame SourcePt}
    (held : heldWellFormed (launchStore m f) f.act = true) :
    heldWellFormed (siteStore src L m f) f.act = true := by
  unfold siteStore
  dsimp only
  split
  · simp only [heldWellFormed, passedRefsOutside, rangesWellFormed, Bool.and_eq_true, List.all_eq_true] at held ⊢
    constructor
    · intro e mem
      rcases List.mem_append.mp mem with added | old
      · exact (state_entry added).2.1
      · exact held.1 e (List.mem_filter.mp old).1
    · intro e mem
      rcases List.mem_append.mp mem with added | old
      · exact (state_entry added).2.2
      · exact held.2 e (List.mem_filter.mp old).1
  · exact held

/-! ## The values of a member's offsets -/

/-- The value an offset has at a launch, by the ledger there: a literal's own,
one that a reference's formation captured as the variable that holds the
reference keeps it, and one of the target a variable had at a loop's header
[REF-1]. -/
def launchOffset (L : Ledger) (act : ActId) : SiteOffset → Option Nat
  | .lit n => some n
  | .value .. => none
  | .captured root formed holder => (L.refs act holder).bind fun e => e.offset root formed
  | .header loop holder root i =>
    (L.headers act (targetName loop holder)).bind fun e =>
      if (e.target.place.map (·.place.root)) = some root then e.values[i]?.join else none

/-- The values of a place's symbols where each of its offsets has one. -/
def offsetValues (ns : List (Option Nat)) : Option Valuation :=
  (ns.mapM id).map fun ns s =>
    match s with
    | .at i => ns[i]?.getD 0
    | _ => 0

/-- What a variable referred to, by the name of its target, at the last arrival
at a loop's header. -/
def headerTarget (L : Ledger) (st : Store) (act : ActId) (key : String) : Option Sel :=
  (L.headers act key).bind fun e => e.whole.bind fun q =>
    (offsetValues (q.offsets.map (launchOffset L act))).bind fun v => concretize siteCells v st act q.place

/-! ## What the outer references of a member hold -/

/-- The places a location selects in a store, its offsets those of a launch. -/
def formedTargets (L : Ledger) (st : Store) (act : ActId) (q : ResolvedPlace) : Option (List Place) :=
  (offsetValues (q.offsets.map (launchOffset L act))).bind fun v =>
    (({ toTargetPlace := q.toTargetPlace } : SitePlace).loc.select siteCells v st act
      fun t => headerTarget L st act t.2).map Sel.places

/-- A statement run starts at its first statement. A counted loop launches
after reading its bounds, at the node for `loopLaunchPhase`. -/
def SourceSite.launchNode (s : SourceSite) : FlowNode :=
  (s.first, if s.form == .run then 0 else 3)

/-- Resolve an outer reference by its binding name, already known from the
scope at launch. Its targets come from the same table as in `placesAt`. -/
def MemberCtx.outerPlaces (ctx : MemberCtx) (n : FlowNode) (r : String) : List (Option ResolvedPlace) :=
  (ctx.flow.targetsAt n r).map fun t =>
    (t.bind ctx.fromOutside).map fun q => { toTargetPlace := q, ty := referentTy ctx.tys r }

/-- The variables in scope before the members that a member uses, with the
places each may refer to when the site launches. -/
def SiteCode.outerReferences (c : SiteCode) (s : SourceSite) : List (String × List (Option ResolvedPlace)) :=
  match c.base.source.fn? s.fn, s.solo with
  | some f, m :: _ =>
    let ctx := MemberCtx.of c.base.params c.base.source f s.outer m
    ((usedRefs f s.positions).filter fun r => (scopeAt f s.first).any (·.2 == r)).map fun r =>
      (r, ctx.outerPlaces s.launchNode r)
  | _, _ => []

/-- Whether a reference variable holds, in a store, the places that one of the
locations `qs` selects there, by a ledger of the launch. It asks nothing of a
run with no element, which keeps neither of its ends and which no element is
reached through, nor of a reference to a place that is gone, nor of a variable
of which a location is not known. -/
def holdsFormed (L : Ledger) (st : Store) (act : ActId) (r : String) (qs : List (Option ResolvedPlace)) : Bool :=
  match (st.root? (.binding act r)).bind Held.targets with
  | some ps => ps.isEmpty || !ps.all st.placeExists || qs.any fun q => q.all fun q => formedTargets L st act q == some ps
  | none => false

/-- A ledger of a launching machine, as the members find it. -/
noncomputable def launchLedger (c : Started SiteCode) (env : Env) (m₀ : Machine SourcePt) (f : Frame SourcePt)
    (history : Machine SourcePt → Ledger := ledgerAt c env) : Ledger :=
  (history m₀).atLaunch c.code.base.params c.code.base.source f

noncomputable def siteLaunchStore (c : Started SiteCode) (env : Env) (m : Machine SourcePt)
    (f : Frame SourcePt) (history : Machine SourcePt → Ledger := ledgerAt c env) : Store :=
  siteStore c.code.base.source (launchLedger c env m f history) m f

/-- At each launch, an outer reference that a member names holds one of the
places its view has for it, so an access through the reference reaches a place
the view names. ReferenceSelection.LocalInputs.formed derives this from
the ledger and storage along the same history (#2360). Launch separation
does not use this result. Access coverage does (#2158, #2144). -/
def SiteReferencesFormed (c : Started SiteCode) (env : Env)
    (history : Machine SourcePt → Ledger := ledgerAt c env) : Prop :=
  ∀ m₀ f, LaunchingAt c env m₀ f → ∀ s, c.code.siteAt f.point = some s → ∀ x ∈ c.code.outerReferences s,
    holdsFormed (launchLedger c env m₀ f history) (siteLaunchStore c env m₀ f history) f.act x.1 x.2 = true

section Values
variable (c : Started SiteCode) (env : Env)

/-- Member `k` of the site frame `f` launches at machine `m₀`, taken, starts as
strand `y` at machine `start`. -/
structure MemberStarts (m₀ : Machine SourcePt) (f : Frame SourcePt) (k : Nat) (y : StrandId)
    (start : Machine SourcePt) : Prop where
  launch : ∃ st, m₀.strand? st.id = some st ∧ st.frames.head? = some f ∧ stepBy c env m₀ st.id = some start
  member : ∃ key : MemberKey, (y, key) ∈ start.members ∧ (y, key) ∉ m₀.members ∧ key.taken = true ∧ key.index = k

/-- Whether strand `y` stands, in a member's own statements, at the beginning of
the statement at `here` of function `fn`. Pending work can already have
the next position on the stack before its row is ready to run. A function that
a statement calls can reach the same position of the same function with other
values, so every frame has to be of the member (`SourcePt.memberRole`). -/
def standsAt (y : StrandId) (fn : String) (here : SPos) (u : Machine SourcePt) : Bool :=
  (rowFrame? u (.strand y)).any fun g =>
    g.point.fn == fn && g.point.pos == here && g.point.phase == 0 &&
      (u.strand? y).any fun st => st.frames.all (·.point.memberRole)

/-- The value of an offset of a place of function `fn` that strand `y` reads at
a machine: a literal's own, or, where the strand's member stands at the
beginning of the statement that evaluates the offset, what the binding holds. It
evaluates no other.
A frame above a callee's is no part of the member's own statements. -/
def offsetAt (y : StrandId) (fn : String) (u : Machine SourcePt) : SiteOffset → Option Nat
  | .lit n => some n
  | .value r here =>
    (u.strand? y).bind fun st =>
      match st.frames with
      | [] => none
      | g :: _ =>
        if st.frames.all (·.point.memberRole) && g.point.fn == fn && g.point.pos == here && g.point.phase == 0 then
          countIn u.store g r
        else none
  | _ => none

/-- What was read last of each offset, a machine later. -/
def seenAt (y : StrandId) (fn : String) (os : List SiteOffset) (u : Machine SourcePt) (seen : List (Option Nat)) :
    List (Option Nat) :=
  os.zipIdx.map fun (o, i) => (offsetAt y fn u o).or (seen[i]?.join)

/-- Follow the member's own header arrivals on the very same solo prefix
as its statement reads. The launch hands the new activation its references. -/
inductive OffsetsSeen (y : StrandId) (fn : String) (os : List SiteOffset) (start : Machine SourcePt)
    (initial : Ledger) : Machine SourcePt → List (Option Nat) → Ledger → Prop
  | start : OffsetsSeen y fn os start initial start (seenAt y fn os start []) initial
  | step {u u' : Machine SourcePt} {seen : List (Option Nat)} {L : Ledger} :
      OffsetsSeen y fn os start initial u seen L → stepBy c env.solo u y = some u' →
      OffsetsSeen y fn os start initial u' (seenAt y fn os u' seen)
        (L.step c.code u (.strand y) u')

/-- Whether no frame of a strand is of a function that a statement called, nor
of a launch outside every member. -/
def ownStatements (y : StrandId) (u : Machine SourcePt) : Bool :=
  (u.strand? y).any fun st => st.frames.all (·.point.memberRole)

/-- The regions of the members inside the site's member that the statement
of a place lies in, the outermost first. -/
def SitePlace.nestedRegions (q : SitePlace) : List SPos :=
  (q.path.drop (q.depth + 1)).map SoloMember.region

/-- Whether a strand begins a member with one of the regions. -/
def beginsIn (fn : String) (regions : List SPos) (z : StrandId) (u : Machine SourcePt) : Bool :=
  (rowFrame? u (.strand z)).any fun g =>
    g.point.inside.any fun w => w.fn == fn && regions.contains w.region

/-- Strand `y`, in the member's own statements, launches a site of which `z`
begins a member that the statement lies in. The machine need not be one an
execution from the entry reaches. -/
structure MemberEnters (fn : String) (regions : List SPos) (u : Machine SourcePt) (y : StrandId)
    (v : Machine SourcePt) (z : StrandId) : Prop where
  own : ownStatements y u = true
  stands : (rowFrame? u (.strand y)).isSome = true
  step : stepBy c env u y = some v
  child : ∃ key : MemberKey, (z, key) ∈ v.members ∧ (z, key) ∉ u.members ∧ key.taken = true
  fresh : u.strand? z = none
  region : beginsIn fn regions z v = true

/-- The runs from a member's birth to a machine, by the strand that runs
last: what each offset read last, and the ledger. The strand may take its next
step alone, which runs an inner site in order, or launch the site and go on as
one of the members begun there, which an earlier member that never returns
does not hold up. A launch hands the new member its references as any other
step of the ledger does. -/
inductive MemberVisits (fn : String) (os : List SiteOffset) (regions : List SPos) (first : StrandId)
    (start : Machine SourcePt) (initial : Ledger) :
    StrandId → Machine SourcePt → List (Option Nat) → Ledger → Prop
  | start : MemberVisits fn os regions first start initial first start (seenAt first fn os start []) initial
  | stay {y : StrandId} {u v : Machine SourcePt} {seen : List (Option Nat)} {L : Ledger} :
      MemberVisits fn os regions first start initial y u seen L → stepBy c env.solo u y = some v →
      MemberVisits fn os regions first start initial y v (seenAt y fn os v seen) (L.step c.code u (.strand y) v)
  | enter {y z : StrandId} {u v : Machine SourcePt} {seen : List (Option Nat)} {L : Ledger} :
      MemberVisits fn os regions first start initial y u seen L → MemberEnters c env fn regions u y v z →
      MemberVisits fn os regions first start initial z v (seenAt z fn os v seen) (L.step c.code u (.strand y) v)

/-- A plain loop's first statement passes the header itself. Include this
arrival before the row binds anything, just as at a launch. The trace
continues from the original ledger, advancing once for each actual step. -/
def memberOffset (prm : RowParams) (src : Source) (u : Machine SourcePt) (L : Ledger)
    (y : StrandId) (seen : List (Option Nat)) (i : Nat) (o : SiteOffset) : Option Nat :=
  if o.isRead then seen[i]?.join else do
    let g ← rowFrame? u (.strand y)
    launchOffset (L.atLaunch prm src g) (y, 0) o

/-- The values the symbols of a place may have for member `k` of the site
launched at `m₀`, where a visit makes the access: its last strand stands at the
access's statement. Only values already fixed at launch use its ledger. -/
def SiteValue (m₀ : Machine SourcePt) (f : Frame SourcePt) (k : Nat) (q : SitePlace) (v : Valuation)
    (history : Machine SourcePt → Ledger := ledgerAt c env) : Prop :=
  (∀ i o, q.offsets[i]? = some o → q.localOffset o = false →
    launchOffset (launchLedger c env m₀ f history) f.act o = some (v (.at i))) ∧
  ∃ first start y u seen, MemberStarts c env m₀ f k first start ∧
    ∃ L, MemberVisits c env q.fn q.offsets q.nestedRegions first start
      ((history m₀).handoff c.code m₀ f start) y u seen L ∧
      standsAt y q.fn q.here u = true ∧
      ∀ i o, q.offsets[i]? = some o → q.localOffset o = true →
        memberOffset c.code.base.params c.code.base.source u L y seen i o = some (v (.at i))

end Values

/-! ## The reading -/

/-- The view of the site launched at a point, as the judgment reads it. -/
def SiteCode.launchView (c : SiteCode) (pt : SourcePt) : SiteView SitePlace :=
  match c.siteAt pt with
  | some s =>
    (s.view c.base.source (((s.members c.base.params c.base.source).getD []).map (·.1))).getD (.run [])
  | none => .run []

/-- Two places' offsets that are one value, as the judges take them
(`sameOffsets`). -/
def SiteCode.same (c : SiteCode) (p q : SitePlace) : List (Option Nat) :=
  sameOffsets (memberReads c.base.params c.base.source) p q

/-- One valuation of the symbols of two sides (`siteSide`). -/
def joinSides (v v' : Valuation) : Valuation
  | .at n => if n % 2 = 0 then v (.at (n / 2)) else v' (.at (n / 2))
  | .header l h r p e => if l % 2 = 0 then v (.header (l / 2) h r p e) else v' (.header (l / 2) h r p e)

theorem joinSides_first (same : List (Option Nat)) (v v' : Valuation) (s : Sym) :
    joinSides v v' (siteSide same false s) = v s := by
  have even : ∀ n : Nat, 2 * n % 2 = 0 := by omega
  have half : ∀ n : Nat, 2 * n / 2 = n := by omega
  cases s <;> simp [siteSide, joinSides, even, half]

/-- The second side's symbols have its values where each offset that is one
value with one of the first's has the first's number. -/
theorem joinSides_second {same : List (Option Nat)} {v v' : Valuation}
    (one : ∀ i j, same[j]? = some (some i) → v (.at i) = v' (.at j)) (s : Sym) :
    joinSides v v' (siteSide same true s) = v' s := by
  have half : ∀ n : Nat, (2 * n + 1) / 2 = n := by omega
  cases s with
  | header l h r p e =>
    show (if (2 * l + 1) % 2 = 0 then v (.header ((2 * l + 1) / 2) h r p e)
      else v' (.header ((2 * l + 1) / 2) h r p e)) = _
    rw [ite_eq_right (by omega), half]
  | «at» n =>
    simp only [siteSide, ↓reduceIte]
    split
    · rename_i i here
      have double : 2 * i / 2 = i := by omega
      show (if 2 * i % 2 = 0 then v (.at (2 * i / 2)) else v' (.at (2 * i / 2))) = _
      rw [ite_eq_left (by omega), double]
      exact one i n here
    · show (if (2 * n + 1) % 2 = 0 then v (.at ((2 * n + 1) / 2)) else v' (.at ((2 * n + 1) / 2))) = _
      rw [ite_eq_right (by omega), half]

/-- How the views of a source's sites are read at their launches. What an outer
reference was formed with is what an execution from what the entry receives
leaves (`Ledger`), so the reading is of a code with that. -/
noncomputable def siteReading (c : Started SiteCode) (env : Env)
    (history : Machine SourcePt → Ledger := ledgerAt c env) : LaunchReading SourcePt SitePlace String where
  views := c.code.launchView
  cells _ := siteCells
  answers _ ask p q := siteAnswers (memberReads c.code.base.params c.code.base.source) ask p q
  never _ ask p q := siteNever (memberReads c.code.base.params c.code.base.source) ask p q
  loc _ q := some q.loc
  value m f k p v := SiteValue c env m f k p v history
  side p q := siteSide (c.code.same p q)
  joined _ _ := joinSides
  targets m₀ f t := headerTarget (launchLedger c env m₀ f history) (siteLaunchStore c env m₀ f history) f.act t.2
  store m f := siteLaunchStore c env m f history
  place pt act p := p.renamed (swapOwner act (homeIn pt.inside act))
  keeps pt act _ _ h := Place.renamed_overlaps (swapOwner_twice act (homeIn pt.inside act)) h
  covers _ _ _ _ h := Place.renamed_covers h

/-- Executable when following a particular execution, with the ledger at
the launch supplied by that execution. -/
def memberSelection (src : Source) (L : Ledger) (m : Machine SourcePt) (f : Frame SourcePt)
    (v : Valuation) (q : SitePlace) : Option (List Place) :=
  let st := siteStore src L m f
  (q.loc.select siteCells v st f.act (fun t => headerTarget L st f.act t.2)).map fun sel =>
    sel.reach.map (Place.renamed (swapOwner f.act (homeIn f.point.inside f.act)))

theorem memberSelection_iff (c : Started SiteCode) (env : Env) (m : Machine SourcePt) (f : Frame SourcePt)
    (v : Valuation) (q : SitePlace) (x : Place) (history : Machine SourcePt → Ledger := ledgerAt c env) :
    x ∈ (memberSelection c.code.base.source (launchLedger c env m f history) m f v q).getD [] ↔
      (siteReading c env history).Selects m f v q.loc x := by
  let r := siteReading c env history
  change x ∈ ((q.loc.select (r.cells f.point) v (r.store m f) f.act (r.targets m f)).map
    fun sel => sel.reach.map (r.place f.point f.act)).getD [] ↔ r.Selects m f v q.loc x
  unfold LaunchReading.Selects
  cases eq : q.loc.select (r.cells f.point) v (r.store m f) f.act (r.targets m f) <;>
    simp [List.mem_map, eq_comm]

theorem siteCells_lawful : LawfulCells siteCells := by
  have injective : LawfulSubscripts siteCells := by
    intro t _ h c n hn i k hi hk
    simp only [siteCells, siteSubscript]
    split
    · exact slotMapInjective (some h) c n (by omega) hn i k hi hk
    · exact fun e => e
  refine ⟨injective, fun t _ h c => ⟨?_, injective t rfl h c c (Nat.le_refl c)⟩, fun _ _ => rfl,
    fun _ _ => rfl, fun _ h => False.elim (Bool.false_ne_true h), fun _ _ => ⟨rfl, rfl⟩, by decide,
    fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  intro i hi
  simp only [siteCells, siteSubscript]
  split
  · exact (slotOf_lt (some h) c i hi).2
  · exact hi

/-- A range is formed only over storage read at its logical offsets. -/
theorem direct_of_range {t : String} (h : (siteRangeKind t).isSome = true) :
    siteCells.subscript t = directSubscript := by
  have ne : (t == "Ring") = false := by
    by_cases e : t = "Ring"
    · subst t
      exact absurd h (by decide)
    · simp [e]
  simp only [siteCells, siteSubscript, ne, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ## The conditions -/

/-- The judges of a source's sites separate two places only where OWN-7's
judgment does by the derivation's answers, or those say that the two accesses are
never both made, for every source: they are defined
so. -/
theorem siteCode_separatesAsOwn7 (c : Started SiteCode) (env : Env)
    (history : Machine SourcePt → Ledger := ledgerAt c env) :
    SeparatesAsOwn7 c.code c.code.judges (siteReading c env history) := by
  rintro pt _ _ k k' p q ask l l' ⟨_, _, _, asked, el, el'⟩
  cases el
  cases el'
  have says : siteSeparate (memberReads c.code.base.params c.code.base.source) ask p q = .proved := by
    cases ask with
    | none => exact asked
    | some rels =>
      obtain ⟨_, _, _, _, _, says⟩ := asked
      exact says
  unfold siteSeparate at says
  dsimp only at says
  split at says
  · rename_i apart
    rcases Bool.or_eq_true_iff.mp apart with apart | never
    · unfold separatedBy at apart
      exact .inr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp apart).1)
    · exact .inl never
  · cases says

/-- This reading answers that two places are apart where the row keeps them
so. -/
theorem siteAnswers_apart {src : Source} (R : SoloReader src) (ask : Option (List Stated)) (p q : SitePlace)
    (a b : RPlace String) : siteAnswers R ask p q (.apart a b) = rowSeparates src p q := rfl

theorem rowCoversApart_paths {src : Source} {p q : SitePlace} (h : rowCoversApart src p q = true) :
    (p.current = none ∧ p.place.steps.all comparableStep = true) ∧ q.current = none ∧ q.place.steps.all comparableStep = true := by
  unfold rowCoversApart at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact ⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.1.1.2, h.1.2⟩

theorem kept_duringCall : ∀ ss : List (StepR String), ss.all isKept = true → stepsDuringCall ss = ss
  | [], _ => rfl
  | [s], h => by
    cases s with
    | part _ _ => simp [isKept, isPlain] at h
    | _ => rfl
  | s :: t :: ss, h => by
    have rest : (t :: ss).all isKept = true := by
      rw [List.all_cons] at h
      exact (Bool.and_eq_true_iff.mp h).2
    show s :: stepsDuringCall (t :: ss) = s :: t :: ss
    rw [kept_duringCall (t :: ss) rest]

/-- For a private current target, following its relative suffix stays
under the prefix the view selects. The target can differ in each run.
The enclosure premise is the cover check of `Loc.targetHeld` [REF-1]. -/
theorem SitePlace.privateSelection {p : SitePlace} {t : CurrentTarget} {v : Valuation}
    {st : Store} {act : ActId} {targets : Nat × String → Option Sel} {base result : Sel}
    (current : p.current = some t) (inside : p.localHeader t.loop = true)
    (kept : p.place.steps.all isKept = true)
    (bound : locSelects siteCells v st act (.cover p.place (0, targetName t.loop t.holder) [] false)
      base.places base.base? = true)
    (resolved : StepR.deref ∉ t.steps) (walk : stepsFrom siteCells v st base t.steps = some result)
    {x : Place} (selected : x ∈ result.places) :
    ∃ s, p.loc.duringCall.select siteCells v st act targets = some s ∧
      ∃ y ∈ s.reach, y.covers x = true := by
  have under := RowComparison.encloses_steps resolved walk (Joins.cover_iff.mp bound)
  have reaches := (under.1 x selected).reach
  have eq : p.loc.duringCall = .path p.place := by
    simp [SitePlace.loc, current, inside, Loc.duringCall, RPlace.duringCall, kept_duringCall _ kept]
  rw [eq]
  cases h : concretize siteCells v st act p.place with
  | none => rw [h] at reaches; simp [ovReach] at reaches
  | some s =>
    rw [h] at reaches
    exact ⟨s, h, reaches⟩

/-- A place of field, payload, element and range steps is during a call what it is before. -/
theorem SitePlace.loc_duringCall {p : SitePlace} (h : p.current = none ∧ p.place.steps.all isKept = true) :
    p.loc.duringCall = p.loc := by
  unfold SitePlace.loc
  rw [h.1]
  exact congrArg (fun ss => Loc.path { p.place with steps := ss }) (kept_duringCall _ h.2)

theorem SitePlace.widened_loc {p : SitePlace} (h : p.current = none) :
    p.widened.loc = p.loc.duringCall := by
  simp only [SitePlace.widened, SitePlace.loc, h, Loc.duringCall]

/-- Each answer the derivation gives about two places of two members of a
launched site is true of the values the two members read, two of their offsets
that are one value (`sameOffsets`) have one number, and two accesses that both
members make are not answered never both made. The first is the soundness of the
derivation (#2088) at the state of the launch with that of each member where it
makes its access (`pairMerged`), which the runs of the symbolic code describe
(#1881). The third is the same of a relation no state makes true, since each of
the two runs stands where its access is made (`SiteValue`). The second is what
those states say of values that [STATE-3] makes one; `SiteValue.same` proves it
of an offset the launch itself gives. -/
def SiteAnswersHoldAt (c : Started SiteCode) (env : Env) (m₀ : Machine SourcePt) (f : Frame SourcePt)
    (history : Machine SourcePt → Ledger := ledgerAt c env) : Prop :=
  ∀ p q ask l l' v v',
    (siteReading c env history).Compared c.code.judges m₀ f p q ask l l' v v' →
      (∀ x : Query String, x.isApart = false →
        siteAnswers (memberReads c.code.base.params c.code.base.source) ask p q x = true →
          (siteReading c env history).Holds m₀ f (joinSides v v') x) ∧
      (∀ i j, (c.code.same p q)[j]? = some (some i) → v (.at i) = v' (.at j)) ∧
      siteNever (memberReads c.code.base.params c.code.base.source) ask p q = false

def SiteAnswersHold (c : Started SiteCode) (env : Env) : Prop :=
  ∀ m₀ f, LaunchingAt c env m₀ f → SiteAnswersHoldAt c env m₀ f

/-- An offset that two places both have, where neither member reads it, has one
number for two members of one launch. -/
theorem SiteValue.same {history : Machine SourcePt → Ledger} {c : Started SiteCode} {env : Env} {m₀ : Machine SourcePt} {f : Frame SourcePt} {k k' : Nat}
    {p q : SitePlace} {v v' : Valuation} (first : SiteValue c env m₀ f k p v history) (second : SiteValue c env m₀ f k' q v' history)
    {i j : Nat} {o : SiteOffset} (left : p.offsets[i]? = some o) (right : q.offsets[j]? = some o)
    (given : p.localOffset o = false ∧ q.localOffset o = false) : v (.at i) = v' (.at j) :=
  Option.some.inj ((first.1 i o left given.1).symm.trans (second.1 j o right given.2))

/-- Two places of a launched site below two reference parameters whose paths the
function's row names, one by a write (`rowSeparates`), are apart where they
stand. Every caller proved it of the paths [EFF-5, OWN-7]. `RowApartHoldsAt`
says it at every running frame of every machine, the launching one among them,
for the values of one frame; here the two members have values of their own.
The comparison at the field prefixes suffices (LaunchRows.lean). -/
def SiteParametersApartAt (c : Started SiteCode) (env : Env) (m₀ : Machine SourcePt) (f : Frame SourcePt)
    (history : Machine SourcePt → Ledger := ledgerAt c env) : Prop :=
  ∀ p q ask l l' v v',
    (siteReading c env history).Compared c.code.judges m₀ f p q ask l l' v v' →
      rowSeparates c.code.base.source p q = true →
      (siteReading c env history).Stands m₀ f v l.duringCall → (siteReading c env history).Stands m₀ f v' l'.duringCall →
      ∀ wide : Bool,
      let a := if wide then l.duringCall else l
      let b := if wide then l'.duringCall else l'
      let ps := comparedPaths (a.mapSyms (siteSide (c.code.same p q) false))
        (b.mapSyms (siteSide (c.code.same p q) true))
      (siteReading c env history).Holds m₀ f (joinSides v v') (.apart ps.1 ps.2)

def SiteParametersApart (c : Started SiteCode) (env : Env) : Prop :=
  ∀ m₀ f, LaunchingAt c env m₀ f → SiteParametersApartAt c env m₀ f

theorem siteCode_widenedApartAt {c : Started SiteCode} {env : Env} {m₀ : Machine SourcePt} {f : Frame SourcePt}
    {history : Machine SourcePt → Ledger} (parameters : SiteParametersApartAt c env m₀ f history) :
    WidenedApartHoldsAt c.code.judges (siteReading c env history) m₀ f := by
  intro p q ask l l' v v' compared a b answered _ stands stands'
  unfold a b
  rw [Loc.duringCall_mapSyms, Loc.duringCall_mapSyms]
  exact parameters p q ask l l' v v' compared answered.answer stands stands' true

theorem siteCode_widenedApart {c : Started SiteCode} {env : Env} (parameters : SiteParametersApart c env) :
    WidenedApartHolds c env c.code.judges (siteReading c env) :=
  fun m f launch => siteCode_widenedApartAt (parameters m f launch)

/-- The references a launching frame names are well formed (#814). -/
def SiteReferencesHold (c : Started SiteCode) (env : Env) : Prop :=
  ∀ m₀ f, LaunchingAt c env m₀ f → heldWellFormed (launchStore m₀ f) f.act = true

theorem siteCode_launchFactsAt {c : Started SiteCode} {env : Env} {m₀ : Machine SourcePt} {f : Frame SourcePt}
    {history : Machine SourcePt → Ledger}
    (answers : SiteAnswersHoldAt c env m₀ f history) (parameters : SiteParametersApartAt c env m₀ f history)
    (references : heldWellFormed (launchStore m₀ f) f.act = true) :
    LaunchFactsHoldAt c.code.judges (siteReading c env history) m₀ f := by
  refine ⟨siteCells_lawful, fun p q ask l l' v v' compared =>
      ⟨fun s _ => joinSides_first _ v v' s,
        fun s _ => joinSides_second (answers p q ask l l' v v' compared).2.1 s⟩,
    fun p q ask l l' v v' compared => (answers p q ask l l' v v' compared).1,
    fun p q ask l l' v v' compared => (answers p q ask l l' v v' compared).2.2, ?_,
    siteStore_wellFormed c.code.base.source (launchLedger c env m₀ f history) references⟩
  intro p q ask l l' v v' compared _ _ answered stands stands'
  exact parameters p q ask l l' v v' compared answered.answer stands stands' false

theorem siteCode_launchFacts {c : Started SiteCode} {env : Env} (answers : SiteAnswersHold c env)
    (parameters : SiteParametersApart c env) (references : SiteReferencesHold c env) :
    LaunchFactsHold c env c.code.judges (siteReading c env) := by
  intro m₀ f launching
  exact siteCode_launchFactsAt (answers m₀ f launching) (parameters m₀ f launching) (references m₀ f launching)

/-- What the judges of a source's sites separate at a launch is apart, for a
run, a counted loop and one with a certificate, where the derivation's answers
are true, what the row keeps apart is apart and the references are well
formed. -/
theorem siteCode_launchesSeparate {c : Started SiteCode} {env : Env} (answers : SiteAnswersHold c env)
    (parameters : SiteParametersApart c env) (references : SiteReferencesHold c env) :
    LaunchesSeparate c env c.code.judges c.code.launchView (launchDenotes (siteReading c env)) :=
  launchesSeparate (r := siteReading c env) (siteCode_separatesAsOwn7 c env)
    (siteCode_launchFacts answers parameters references) (siteCode_widenedApart parameters)

/-- No place a member of a source's site writes overlaps a word another's place
is found through, for a site of any form, where also no view writes such a word
(`WritesSpareWords`). -/
theorem siteCode_launchWordsApart {c : Started SiteCode} {env : Env} (answers : SiteAnswersHold c env)
    (parameters : SiteParametersApart c env) (references : SiteReferencesHold c env)
    (spared : WritesSpareWords c env (siteReading c env)) :
    LaunchWordsApart c env c.code.judges c.code.launchView (launchDenotes (siteReading c env)) :=
  launchWordsApart (r := siteReading c env) (siteCode_separatesAsOwn7 c env)
    (siteCode_launchFacts answers parameters references) (siteCode_widenedApart parameters) spared

/-! ## The element a place names -/

/-- The path below a place that a field or element step of this reading
selects. -/
def plainPath (v : Valuation) : StepR String → Path
  | .field i => [i]
  | .index _ i => Layout.slotPath (v i)
  | _ => []

private theorem fold_none (v : Valuation) (st : Store) : ∀ ss : List (StepR String),
    ss.foldl (fun acc s => acc.bind fun sel => selStep siteCells v st sel s) none = none
  | [] => rfl
  | _ :: ss => fold_none v st ss

private theorem fold_plain (v : Valuation) (st : Store) : ∀ (ss : List (StepR String)) (b : Place) (x : Sel),
    ss.all isPlain = true →
    ss.foldl (fun acc s => acc.bind fun sel => selStep siteCells v st sel s) (some (.one b)) = some x →
    x = .one (b.below (ss.flatMap (plainPath v)))
  | [], b, x, _, h => by
    cases h
    simp [Place.below]
  | s :: ss, b, x, plain, h => by
    simp only [List.all_cons, Bool.and_eq_true] at plain
    simp only [List.foldl_cons, Option.bind_some] at h
    cases s with
    | field i =>
      have rest := fold_plain v st ss _ x plain.2 h
      rw [rest]
      simp [Place.below, plainPath]
    | index t i =>
      cases d : descriptor st b with
      | none =>
        have none_ : selStep siteCells v st (.one b) (.index t i) = none := by simp only [selStep, d, Option.bind_none]
        rw [none_, fold_none] at h
        cases h
      | some w =>
        have here : selStep siteCells v st (.one b) (.index t i) = some (.one (b.below (Layout.slotPath (v i)))) := by
          simp only [selStep, d, Option.bind_some, direct_of_range (t := t) plain.1]
          rfl
        rw [here] at h
        have rest := fold_plain v st ss _ x plain.2 h
        rw [rest]
        simp [Place.below, plainPath]
    | _ => exact absurd plain.1 (by simp [isPlain])

/-- A place of field and element steps selects, below its root's place, the
path its own offsets name, whatever the store holds. -/
theorem concretize_plain {v : Valuation} {st : Store} {act : ActId} {p : RPlace String} {b : Place} {x : Sel}
    (plain : p.steps.all isPlain = true) (root : rootSel st act p.root = some (.one b))
    (h : concretize siteCells v st act p = some x) : x = .one (b.below (p.steps.flatMap (plainPath v))) := by
  unfold concretize at h
  rw [root] at h
  exact fold_plain v st p.steps b x plain h

private theorem selStep_kept {v : Valuation} {st st' : Store} {s : StepR String} {x y y' : Sel} (kept : isKept s = true)
    (one : selStep siteCells v st x s = some y) (two : selStep siteCells v st' x s = some y') : y = y' := by
  cases x with
  | one q =>
    cases s with
    | field i => exact Option.some.inj (one.symm.trans two)
    | payload v i => exact Option.some.inj (one.symm.trans two)
    | index t i =>
      simp only [selStep, direct_of_range (t := t) kept, Option.bind_eq_some_iff] at one two
      obtain ⟨⟨n, h, c⟩, _, here⟩ := one
      obtain ⟨⟨n', h', c'⟩, _, there⟩ := two
      exact Option.some.inj (here.symm.trans there)
    | range t lo hi =>
      simp only [selStep, direct_of_range (t := t) kept, Option.map_eq_some_iff] at one two
      obtain ⟨⟨n, h, c⟩, _, here⟩ := one
      obtain ⟨⟨n', h', c'⟩, _, there⟩ := two
      exact here.symm.trans there
    | _ => exact absurd kept (by simp [isKept, isPlain])
  | elems b es =>
    cases s with
    | field i => simp [selStep] at one
    | payload v i => simp [selStep] at one
    | index t i => exact Option.some.inj (one.symm.trans two)
    | range t lo hi => exact Option.some.inj (one.symm.trans two)
    | _ => exact absurd kept (by simp [isKept, isPlain])

private theorem fold_kept (v : Valuation) (st st' : Store) : ∀ (ss : List (StepR String)) (b x x' : Sel),
    ss.all isKept = true →
    ss.foldl (fun acc s => acc.bind fun sel => selStep siteCells v st sel s) (some b) = some x →
    ss.foldl (fun acc s => acc.bind fun sel => selStep siteCells v st' sel s) (some b) = some x' → x = x'
  | [], b, x, x', _, h, h' => Option.some.inj (h.symm.trans h')
  | s :: ss, b, x, x', kept, h, h' => by
    simp only [List.all_cons, Bool.and_eq_true] at kept
    simp only [List.foldl_cons, Option.bind_some] at h h'
    cases e : selStep siteCells v st b s with
    | none =>
      rw [e, fold_none] at h
      cases h
    | some y =>
      cases e' : selStep siteCells v st' b s with
      | none =>
        rw [e', fold_none] at h'
        cases h'
      | some y' =>
        cases selStep_kept kept.1 e e'
        rw [e] at h
        rw [e'] at h'
        exact fold_kept v st st' ss y x x' kept.2 h h'

/-- A place of a member selects in the launch's store what it selects in any
later one where its root is the same: a write of a container by the member
itself moves no element. -/
theorem concretize_kept {v : Valuation} {st st' : Store} {act : ActId} {p : RPlace String} {b x x' : Sel}
    (kept : p.steps.all isKept = true) (root : rootSel st act p.root = some b)
    (root' : rootSel st' act p.root = some b) (h : concretize siteCells v st act p = some x)
    (h' : concretize siteCells v st' act p = some x') : x = x' := by
  unfold concretize at h h'
  rw [root] at h
  rw [root'] at h'
  exact fold_kept v st st' p.steps b x x' kept h h'

/-- The row of a subscript goes on from the place `concretize_plain` gives for
the value it reads of the offset: the element an access reaches is the one the
view names where the offset has that value (`OffsetsSeen`). -/
theorem withSteps_element {Q : Type} {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}
    {fuel : Nat} {b : KeyedPlace} {s a : Tree} {o e : Tok} {rest : List Tree} {k : KeyedPlace → Row Q}
    (form : s.kids = [.leaf o, a, .leaf e]) (integer : prm.key src s = none)
    (cell : prm.subscript src s = some directSubscript) :
    withSteps prm src act scope (fuel + 1) b (s :: rest) k =
      withAtom prm src act scope fuel a fun h =>
        match h with
        | .owned (.int 64 false i) =>
          withSteps prm src act scope fuel (b.below (Layout.slotPath i.toNat)) rest k
        | _ => .outside "a subscript offset that is no u64" := by
  simp only [withSteps, form, integer, cell]
  rfl

-- The axioms the theorems depend on, printed where they are built.
#print axioms siteCode_launchesSeparate
#print axioms siteCode_launchWordsApart
#print axioms concretize_kept

end Kernel
