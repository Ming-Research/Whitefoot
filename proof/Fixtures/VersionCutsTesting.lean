import Fixtures.LedAlike
import Whitefoot.SafetyProof.WalkPath
import Whitefoot.DescribeProof.ReferentVersions.Remaining

/-!
# The facts a parameter's versions still need, held and failed (#2199)

`DescribeProof/ReferentVersions/Remaining.lean` states five facts of the runs of
accepted programs. Here each condition they ask of one loop, call or use is met
by one constructed state and failed by another. No claim is made that an accepted
program reaches a state that fails one.
-/

namespace VersionCutsTesting

open Kernel Kernel.ReferentVersions RelProbe StateProbe LedAlike.Projected

theorem only {st : St} {d0 d : FormalReads} {r : String} (one : st.known = [("s", d0)])
    (h : st.formal? r = some d) : r = "s" ∧ d = d0 := by
  have look : st.known.lookup r = some d := by
    unfold State.formal? at h
    split at h
    · cases h
    · exact h
  rw [one] at look
  by_cases e : r = "s"
  · subst e
    change some d0 = some d at look
    cases look
    exact ⟨rfl, rfl⟩
  · simp [List.lookup, beq_eq_false_iff_ne.mpr e] at look

def known : List (String × FormalReads) := [("s", formal)]
def used : String → Prop := (· = "s")

/-- `atRead` where the reference `p` holds has ended. -/
def ended : ArrivalAt stSetting := { atRead with history := ([] : List Root) }

/-! ## The parameters followed (`Lasting`)

They are valid, and never assigned another reference. -/

example : Lasting known used used atRead := by
  intro r d live found
  obtain rfl : r = "s" := live
  change some formal = some d at found
  cases found
  exact ⟨rfl, rfl⟩

-- One the function assigns is not followed, though its new reference is valid.
example : ¬ Lasting known (fun _ => False) used atRead := fun lasts => (lasts "s" formal rfl rfl).1

example : ¬ Lasting known used used ended := by
  intro lasts
  have valid := (lasts "s" formal rfl rfl).2
  cases valid

/-! ## A call brings no ended reference back (`EndedStayEnded`) -/

theorem stays : Back known used atRead ended := by
  intro r d uses found valid
  obtain rfl : r = "s" := uses
  change some formal = some d at found
  cases found
  cases valid

theorem comes_back : ¬ Back known used ended atRead := by
  intro back
  have valid := back "s" formal rfl rfl rfl
  cases valid

/-! ## A back edge's run passed the loop's entry (`LoopsPassTheirEntry`) -/

/-- What the run read at the entry. -/
def entered (a : ArrivalAt stSetting) (e : SPt) : Passage stSetting :=
  ⟨[], e, a, (· = valuation filled)⟩

example (e : SPt) : PassedEntry known used [entered atRead e] e ({} : St) [] ended (valuation filled) := by
  refine ⟨[], atRead, _, atRead, _, valuation filled, List.mem_cons_self, .nil _ _ _, rfl, ?_, fun _ _ => rfl, stays⟩
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro x mem
    cases mem
  · intro x mem
    cases mem
  · intro x mem
    cases mem

-- The run did not pass the loop's entry.
example (e : SPt) : ¬ PassedEntry known used [] e ({} : St) [] ended (valuation filled) := by
  rintro ⟨_, _, _, _, _, _, mem, _⟩
  cases mem

-- It did, but the parameter had ended there and is valid on the back edge.
example (e : SPt) : ¬ PassedEntry known used [entered ended e] e ({} : St) [] atRead (valuation filled) := by
  rintro ⟨_, _, _, _, _, _, mem, taken, _, _, _, back⟩
  cases List.mem_singleton.mp mem
  cases taken
  exact comes_back back

/-! ## A loop's header over a parameter that ended (`LoopHeadersUnderCuts`) -/

/-- The header lists the whole referent, as for a write through a reference it does
not know the place of. -/
def listing : HeaderInfo := { name := "L", writes := [("s", { path := [] })] }

/-- The store with nothing left where `p` refers to. -/
def emptied : ArrivalAt stSetting := { atRead with store := storeOf [("p", capture)] }

/-- The store with a value of another type there. -/
def mistyped : ArrivalAt stSetting :=
  { atRead with store := storeOf [("p", capture), ("xs", .owned (.fullArray [u 5]))] }

theorem whole_listed (row : List RowEntry) (alive : String → Prop) (a : ArrivalAt stSetting)
    (there : Tracked row alive "s" formal → ReferentThere stSetting a.store (T.projection .pair) capture) :
    HeaderCuts row alive projected projected listing [] a (valuation filled) where
  stored := by
    intro r d found _ ty c type cap tracked
    obtain ⟨rfl, rfl⟩ := only rfl found
    change some (T.projection .pair) = some ty at type
    cases type
    change some capture = some c at cap
    cases cap
    exact there tracked
  cuts := by
    intro r d found _ part
    obtain ⟨rfl, rfl⟩ := only rfl found
    cases part

theorem there : ReferentThere stSetting atRead.store (T.projection .pair) capture := by
  refine ⟨filled, rfl, by simp, ?_, T.pair, rfl, ?_⟩
  · intro p mem
    obtain rfl := List.mem_singleton.mp mem
    rfl
  · intro p mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨pairV 1 2 3, rfl, rfl⟩

example : HeaderCuts [] (fun _ => True) projected projected listing [] atRead (valuation filled) :=
  whole_listed _ _ _ fun _ => there

theorem not_followed : ¬ Tracked [] (fun _ => False) "s" formal := by
  rintro (no | ⟨_, mem, _⟩)
  · exact no
  · cases mem

-- Where the parameter ended the header may find nothing, or a value of another type.
example : HeaderCuts [] (fun _ => False) projected projected listing [] emptied (valuation filled) :=
  whole_listed _ _ _ fun tracked => absurd tracked not_followed

example : HeaderCuts [] (fun _ => False) projected projected listing [] mistyped (valuation filled) :=
  whole_listed _ _ _ fun tracked => absurd tracked not_followed

theorem listed : "s" ∈ listing.overlayRoots := by decide

-- Were it still in use, the element would have to be there.
example : ¬ HeaderCuts [] (fun _ => True) projected projected listing [] emptied (valuation filled) := by
  intro cuts
  obtain ⟨_, _, _, _, _, _, all⟩ := cuts.stored "s" formal rfl listed _ capture rfl rfl (.inl trivial)
  obtain ⟨_, at_, _⟩ := all slot List.mem_cons_self
  cases at_

-- And it would have to be a pair.
example : ¬ HeaderCuts [] (fun _ => True) projected projected listing [] mistyped (valuation filled) := by
  intro cuts
  obtain ⟨_, _, _, _, _, element, all⟩ := cuts.stored "s" formal rfl listed _ capture rfl rfl (.inl trivial)
  obtain ⟨_, at_, typed⟩ := all slot List.mem_cons_self
  cases element
  cases at_
  exact absurd typed (by decide)

/-- The header lists the elements of the range. -/
def partly : HeaderInfo := { listing with writes := [("s", { path := [.index "i"] })] }

/-- What the element holds before the loop, which the store does not hold. -/
def older : Owned := .agg false 0 (.full (pairV 4 5 6) .nil)

-- The listed elements differ from the version before the loop, and no entry of the
-- row writes the parameter.
example : ¬ HeaderCuts [] (fun _ => True) projected projected partly [] atRead (valuation older) := by
  intro facts
  have changed : HeaderChange (StateProof.HeaderPlaces.namedAt stSetting (partly.placesOf "s") true (T.projection .pair))
      (StateProof.HeaderPlaces.roomsAt stSetting (partly.placesOf "s") true (T.projection .pair)) older
      (headerOverlay stSetting true older filled (T.projection .pair) (partly.placesOf "s")) [] := by
    refine Or.inl ⟨⟨{ path := [.index "i"] }, List.mem_cons_self, [], [], rfl, ?_⟩, by decide +kernel⟩
    exact StateProof.HeaderPlaces.TagNames.slots (s := []) (b := []) (x := "i") rfl rfl (.here _ _) rfl rfl
  rcases facts.cuts "s" formal rfl (by decide) rfl "now" (T.projection .pair) capture older filled
    rfl rfl rfl rfl rfl with ⟨_, _, mem, _⟩ | all
  · cases mem
  · obtain ⟨_, ⟨⟨_, mem, _⟩, _⟩, _⟩ := all [] changed
    cases mem

-- With an entry that writes the parameter the same header meets what is asked.
example : HeaderCuts [⟨.writes, ⟨"p", []⟩⟩] (fun _ => True) projected projected partly [] atRead
    (valuation older) where
  stored := by
    intro r d found _ ty c type cap _
    obtain ⟨rfl, rfl⟩ := only rfl found
    change some (T.projection .pair) = some ty at type
    cases type
    change some capture = some c at cap
    cases cap
    exact there
  cuts := by
    intro r d found _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨rfl, rfl⟩ := only rfl found
    exact Or.inl ⟨rfl, ⟨.writes, ⟨"p", []⟩⟩, List.mem_cons_self, rfl, rfl, rfl⟩

/-! ## What a call wrote is under a cut of the row (`CallWritesUnderCuts`) -/

namespace Call

open Kernel.StateProof.CallWrites

def plain : FormalReads := { formal with mode := none, requirements := [] }

def held : RefTarget := { root := "s", ver := "entry s", path := [], cond := [], capture := .plain }

def st : St :=
  { nodes := [{ name := "holder", kind := .val (.ref [held]), ty := T.ref .pair },
              { name := "now", kind := .ver .base, ty := T.pair },
              { name := "entry s", kind := .ver .base, ty := T.pair },
              { name := "entry p", kind := .ver (.value "cap"), ty := T.ref .pair },
              { name := "cap", kind := .val .own, ty := T.ref .pair }],
    roots := [("s", "now")], known := [("s", plain)] }

/-- The function's row writes the whole of what `q` refers to. -/
def info : CallInfo stSetting :=
  { callee := "setSecond", contract := { params := ["q"], result := "result", requires := [], ensures := [] },
    values := [], refs := [("q", "holder")], result := "called", resultTy := u64, site := "call" }

def held_ : Held := .ref (pl "w") []

/-- `w` holds `now`, after `p` was entered with a reference to it. -/
def at_ (now : List (String × Held)) : ArrivalAt stSetting :=
  let a := arrive (("p", held_) :: now) [] [("s", "w")]
  { a with history := ([rootOf "p"] : List Root) }

def before := at_ [("w", .owned (pairV 1 2 3))]
def after := at_ [("w", .owned (pairV 4 5 6))]
def lost := at_ []

def values : SValuation := witness before [("entry s", pairV 1 2 3), ("now", pairV 1 2 3)] [("cap", held_)]

def row : List RowEntry := [⟨.writes, ⟨"p", []⟩⟩]

def version (b : ArrivalAt stSetting) (new : String) : Option Held :=
  contentIn (evalAll stSetting (values.supply (StateProof.CallWrites.newInputs st (callWritten stSetting st info)
    (rootContent st b))) (callWritten stSetting st info)) new

-- The call gives the referent a new version, with the content the store then has.
#guard ((callWritten stSetting st info).rootVer "s").any fun new =>
  (match version after new with | some (.owned w) => w == pairV 4 5 6 | _ => false) && (version lost new).isNone

-- It writes one place at least.
#guard (callWrites stSetting info st.canon).any fun e =>
  (StateProof.CallWrites.chosenTargets st values e).any fun t =>
    (rowPlaces stSetting st values before.store e.1 t e.2).any (!·.isEmpty)

example : ReturnWrites row (fun _ => True) st info values before after where
  changed := by
    intro r d h old new ty found _ cap root type _ _
    obtain ⟨rfl, rfl⟩ := only rfl found
    change some held_ = some h at cap
    cases cap
    change some "now" = some old at root
    cases root
    change some T.pair = some ty at type
    cases type
    refine ⟨⟨pairV 4 5 6, rfl, rfl⟩, ?_⟩
    intro w _ p written
    refine ⟨?_, Or.inr ⟨[], ⟨⟨⟨.writes, ⟨"p", []⟩⟩, List.mem_cons_self, rfl, rfl,
      pl "w", rfl, rfl⟩, fun _ => ⟨rfl, pairV 4 5 6, rfl, rfl⟩⟩, List.nil_prefix⟩⟩
    obtain ⟨e, listed, t, ps, one, places, rootEq, z, member, path⟩ := written
    have mem : ("s", z) ∈ callPlaces stSetting st info values before.store := mem_callPlaces.mpr
      ⟨e, listed, t, by rw [one]; exact List.mem_cons_self, rootEq, by rw [places]; exact member⟩
    have physical : placeOf held_ p = some z :=
      path_plain (src := st.rangeSource "s" e.1) (b := pl "w") (ks := []) (parent := none) rfl path
    exact ⟨z, mem, physical, ⟨.writes, ⟨"p", []⟩⟩, List.mem_cons_self, rfl, rfl, [], pl "w", p,
      ⟨rfl, rfl⟩, rfl, (Option.some.inj physical).symm⟩
  window := by
    intro op table
    cases table

-- Nothing is left where the parameter refers to.
example (new : String) (root : (callWritten stSetting st info).rootVer "s" = some new)
    (changed : version lost new ≠ contentIn (evalAll stSetting values st) "now") :
    ¬ ReturnWrites row (fun _ => True) st info values before lost := by
  intro writes
  obtain ⟨⟨_, at_, _⟩, _⟩ := writes.changed "s" plain held_ "now" new T.pair rfl (.inl trivial) rfl rfl rfl root changed
  cases at_

-- Nothing is asked of a parameter that is not followed.
example : ReturnWrites [] (fun _ => False) st info values before lost where
  changed := by
    intro r d h old new ty _ tracked
    rcases tracked with no | ⟨_, mem, _⟩
    · exact no.elim
    · cases mem
  window := by
    intro op table
    cases table

-- The row has no entry over the place the call wrote.
example (new : String) (root : (callWritten stSetting st info).rootVer "s" = some new)
    (changed : version after new ≠ contentIn (evalAll stSetting values st) "now") {p : Path}
    (written : StateProof.CallWrites.PathAt st info values before.store "s" p) :
    ¬ ReturnWrites [] (fun _ => True) st info values before after := by
  intro writes
  obtain ⟨_, cuts⟩ := writes.changed "s" plain held_ "now" new T.pair rfl (.inl trivial) rfl rfl rfl root changed
  obtain ⟨_, _, _, _, mem, _⟩ := (cuts (pairV 1 2 3) rfl p written).physical
  cases mem

-- A window an operation of the table updates is under a cut whole.
example : BelowCut row plain held_ (pl "w") [] :=
  ⟨⟨.writes, ⟨"p", []⟩⟩, List.mem_cons_self, rfl, rfl, [], pl "w", [], ⟨rfl, rfl⟩, rfl, rfl⟩

example : ¬ BelowCut [⟨.writes, ⟨"p", [.field 0]⟩⟩] plain held_ (pl "w") [] := by
  rintro ⟨e, mem, _, _, cut, z, tail, path, eq, _⟩
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨rfl, _⟩ := path
  cases eq

end Call

/-! ## A use the source check admits (`ParameterUsesChecked`)

The reference has to be valid where the edge starts, and no act before the use may
end it. Here an act takes a root out of scope. `StateCounter.ReferentVersionsTesting`
has the programs refused where a use follows such an end. -/

example : formalValid projected atRead "s" = true := rfl

example : ¬ formalValid projected ended "s" = true := by
  intro valid
  cases valid

example : SparesBinding projected atRead atRead (valuation filled) "p" (pl "p") capture (.leave "i") :=
  ⟨by decide, rfl⟩

-- `xs` holds the element the parameter refers to.
example : ¬ SparesBinding projected atRead atRead (valuation filled) "p" (pl "p") capture (.leave "xs") := by
  intro spares
  cases spares.2

namespace Narrow
open Kernel.StateProof

def track : FormalTracking := ⟨[], Call.st.known, used⟩
def later : ArrivalAt stSetting := { Call.before with history := ([] : List Root) }

theorem earlier : track.live Call.before "s" := by
  refine ⟨⟨Call.plain, rfl⟩, ?_⟩
  intro d found
  change some Call.plain = some d at found
  cases found
  exact ⟨rfl, rfl⟩

theorem endedHere : ¬ track.live later "s" := by
  intro now
  have valid := (now.2 Call.plain rfl).2
  cases valid

example : Tracked [] (track.live Call.before) "s" Call.plain := .inl earlier
example : ¬ Tracked [] (track.live later) "s" Call.plain := by
  rintro (live | ⟨_, mem, _⟩)
  · exact endedHere live
  · cases mem

example : ¬ Lasting track.known track.used (fun r => track.live Call.before r ∨ track.live later r) later := by
  intro lasts
  have valid := (lasts "s" Call.plain (.inl earlier) rfl).2
  cases valid

example : Tracked Call.row (track.live later) "s" Call.plain :=
  .inr ⟨⟨.writes, ⟨"p", []⟩⟩, by simp [Call.row], rfl, rfl⟩

/-- The measured invariant and the visit it saved keep their valuations
when the next edge stops following the formal. -/
example {c : SrcCode stSetting} {derive : St → Obligation → Bool} {p : SPt}
    {v : SValuation} {s : St} {visit : Visit stSetting} {prior : SValuation → Prop}
    (record : StateProof.ArrivalRecord c derive [] (track.live Call.before) [visit] p Call.before prior s v) :
    StateProof.Extend.MeasuresTyped stSetting s v ∧ visit.Held c derive [] (track.live later) s v := by
  have back : track.before Call.before later := by
    intro r d fixed found valid
    obtain rfl : r = "s" := fixed
    change some Call.plain = some d at found
    cases found
    cases valid
  have next := record.fewer (track.sub back)
  exact ⟨next.measured.typed, next.visits visit (by simp)⟩

end Narrow
end VersionCutsTesting

#print axioms Kernel.ReferentVersions.referentVersionsHeld
#print axioms Kernel.ReferentVersions.referentContentsHeld
#print axioms Kernel.ReferentVersions.parametersValid
#print axioms Kernel.ReferentVersions.evaluatingParametersValid
