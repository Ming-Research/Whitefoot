import Fixtures.OwnWrites
import Fixtures.RowPrefixes
import Whitefoot.DescribeProof.Forms.Simple

/-!
# What the premises of a function's own write admit, and what they refuse

`WritesTakeActs` rests on what the views list of a parameter's regions
(`RegionsListed`, `AllSelectionsEnd`), on one node and one value for a point in the
two views (`RunsAgree`), on where an arrival has its roots (`RootsPlaced`), on what a
write has beside its place (`WriteStands`), on what a declaration gives a new binding
(`WrittenAt`), and on the change the row makes (`RowMakes`, `KeepsReferences`). Each
has an instance here that meets it and one that does not. `Fixtures/OwnWrites.lean`, `Fixtures/RangesBelow.lean` and
`Fixtures/WriteActs.lean` have those of the other premises.
-/

namespace WritePremises

open Kernel Probe.Calls RelProbe StateProbe OwnWrites
open RegionReads

/-- Equality decided at a type that a setting's names unfold to. -/
theorem same_of {α : Type} [DecidableEq α] {a b : α} (h : decide (a = b) = true) : a = b := of_decide_eq_true h

/-- Whether two types of the setting are one. -/
def sameTy (a b : Option T) : Bool := decide (a = b)

/-! ## The regions of a parameter, and chapter 9's paths

`f(b: &Pair)` has the row `writes(b.hi)`. -/
namespace Regions

def hi : RowRegion := { path := [.field "hi"] }

/-- The probes' setting with this row, where a pair carries no invariant. -/
abbrev fields : StateSetting :=
  { rows [] [("b", hi)] with
    toRelSetting := { (rows [] [("b", hi)]).toRelSetting with carries := fun _ => [] } }

/-- A function of one reference, to `t`, in a setting. -/
def one (σ : StateSetting) (t : σ.Ty) : EntrySig σ :=
  { fn := "grow", params := [("b", t, true)], ctx := { params := [("b", t)] },
    contract := { params := ["b"], result := "out", requires := [], ensures := [] } }

def entered : State fields := entryRoots fields (one fields (T.ref T.pair))

def point : SourcePt := { fn := "grow", pos := [] }
def edges : List (SPt × Option (State fields) × List (Act fields)) := [(SPt.of point, some entered, [])]

/-- What the states know of `b`: one region, which the function writes. -/
theorem known {r ver : String} {d : FormalReads} {ty : fields.Ty} (root : (r, ver) ∈ entered.roots)
    (formal : entered.formal? r = some d) (type : entered.tyOf ver = some ty) :
    d.parameter = "b" ∧ d.mode = none ∧ d.reads = [] ∧ d.writes = [hi] ∧ d.requirements = [] ∧
      d.postconditions = [] ∧ T.pair = ty := by
  have all : (entered.roots.all fun x => (entered.formal? x.1).all fun d =>
      decide (d.parameter = "b") && (d.mode.isNone && (decide (d.reads = []) && (decide (d.writes = [hi]) &&
        (d.requirements.isEmpty && (d.postconditions.isEmpty &&
          sameTy (entered.tyOf x.2) (some T.pair))))))) = true := by decide +kernel
  have at_ := List.all_eq_true.mp all _ root
  simp only [formal, Option.all_some, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at at_
  obtain ⟨name, mode, reads, writes, requirements, postconditions, same⟩ := at_
  exact ⟨name, mode, reads, writes, requirements, postconditions, (Option.some.inj (type.symm.trans (same_of same))).symm⟩

/-- Chapter 7's type of `b` has two fields, and chapter 9's answers find a field by its place. -/
def cells : TypeCells FTy :=
  { callCells with fields := fun t => match t with | .record => [.u64, .u64] | _ => [] }

def placeOf (f : String) : Nat := if f == "lo" then 0 else 1

def answers : OverlapAt FTy :=
  { overlapAt [] with
    tc := cells
    resolve := fun p => some (.path ⟨p.root, p.steps.map fun s => match s with
      | .field f => .field (placeOf f)
      | s => stepOf s⟩) }

/-- Chapter 9's function, with the row `writes(b.f)`. -/
def grow (f : String) : Fn FTy Clause :=
  { name := "grow", boundary := bnd [refP "b"] [ent .writes "b" [.field f]], body := some (oneNode []) }

def path (f : String) : CodePath := ⟨.refParam "b", [.field f]⟩

def owned : Body FTy := { params := [("b", .record, .ref)] }
def names : ViewMap := { name := fun _ => "grow", node := fun _ j => j }

/-- The regions are listed where chapter 9's row is `writes(b.f)`. -/
def Listed (f : String) : Prop :=
  RegionsListed fields cells edges (fun _ => some (0, 0)) [owned] [grow f] (fun _ _ => answers) names

theorem viewed (f : String) :
    viewAt [grow f] (fun _ _ => answers) names 0 0 = some (grow f, oneNode [], 0, answers) := by
  simp [viewAt, Prog.fn?, grow, names]

theorem covers_hi : comparedCovers (grow "hi").boundary = [(true, path "hi")] := by decide +kernel
theorem covers_lo : comparedCovers (grow "lo").boundary = [(true, path "lo")] := by decide +kernel

theorem resolved_hi : answers.resolve (path "hi") = some (.path ⟨.refParam "b", [.field 1]⟩) := by
  simp [answers, path, placeOf]

theorem resolved_lo : answers.resolve (path "lo") = some (.path ⟨.refParam "b", [.field 0]⟩) := by
  simp [answers, path, placeOf]

theorem field_hi : fields.field T.pair "hi" = some (1, u64) :=
  same_of (α := Option (Nat × T)) (by decide +kernel)

theorem goes {d : FormalReads} (mode : d.mode = none) (idx : String → Option Int) (val : Valuation) :
    Goes fields cells d idx val T.pair .record [.field "hi"] [.field 1] := by
  unfold RegionReads.Goes
  rw [mode]
  exact And.intro (.field field_hi (.cut _ _)) (.field rfl rfl rfl rfl (.nil FTy.u64))

/-- The empty prefix of a write to `b.lo` goes the way of `b.hi`, but
there is no compared write to the whole pair. -/
theorem sibling (d : FormalReads) (mode : d.mode = none) (eval : Term → Option Int) (val : Valuation) :
    Goes fields cells d (fun x => eval (.name x)) val T.pair .record (hi.region eval) [] ∧
    ¬ CallEntryMatches fields cells [(true, path "lo")] (fun _ => some (.path ⟨.refParam "b", [.field 0]⟩))
      d eval val T.pair .record hi [] := by
  constructor
  · unfold RegionReads.Goes
    rw [mode]
    exact And.intro (.cut _ _) (.nil _)
  · simp [CallEntryMatches]

/-- The region `b.hi` is the path `b.hi`, and the path that region. -/
theorem listed : Listed "hi" := by
  intro p st pre post edge pt _ fn j node body f b n o isBody view r ver d ty root formal type _
  obtain ⟨_, rfl, rfl, rfl⟩ : p = SPt.of point ∧ st = entered ∧ pre = [] ∧ post = [] := by simpa [edges] using edge
  cases node
  cases isBody
  rw [viewed] at view
  cases view
  obtain ⟨name, mode, reads, writes, requirements, postconditions, rfl⟩ := known root formal type
  have way : answers.resolve (path "hi") = some (.path ⟨.refParam d.parameter, [.field 1]⟩) := by
    rw [name]
    exact resolved_hi
  have compared : (true, path "hi") ∈ comparedCovers (grow "hi").boundary := by
    rw [covers_hi]
    exact List.mem_singleton_self _
  refine ⟨.record, by rw [name]; exact List.mem_singleton_self _, ?_, ?_, ?_, ?_, ?_⟩
  · intro eval val _ region mem
    obtain rfl : region = [.field "hi"] := by
      simpa [FormalReads.regions, FormalReads.rows, reads, writes, requirements, postconditions, RowRegion.region, hi]
        using mem
    exact .inr ⟨true, path "hi", _, compared, way, goes mode _ _⟩
  · intro eval val _ row mem
    rw [writes] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨path "hi", _, compared, way, goes mode _ _⟩
  · intro eval val _ c ts mem way'
    rw [covers_hi] at mem
    obtain rfl : c = path "hi" := by simpa using mem
    rw [way] at way'
    obtain rfl : [StepR.field 1] = ts := by simpa using way'
    refine ⟨hi, by rw [writes]; exact List.mem_singleton_self _, goes mode _ _, fun _ => ?_, fun no => by cases no⟩
    unfold Whole
    refine ⟨rfl, by simp, by simp [RowRegion.region, hi], ?_⟩
    intro i z b s step
    have step : ([.field "hi"] : ObservationPath)[i]? = some (.index z) := step
    cases i <;> simp at step
  · intro row mem
    obtain rfl : row = hi := by simpa [FormalReads.rows, reads, writes] using mem
    exact RowRegion.selects_plain rfl rfl rfl _
  · intro w c ts k r mem way' at_ byLength
    rw [covers_hi] at mem
    obtain ⟨-, rfl⟩ : w = true ∧ c = path "hi" := by simpa using mem
    rw [way] at way'
    obtain rfl : [StepR.field 1] = ts := by simpa using way'
    cases k with
    | zero =>
      cases at_
      cases byLength
    | succ k => cases at_

theorem seen_field {σ : StateSetting} {Ty : Type} {tc : TypeCells Ty} {Fit : Ty → Owned → Prop}
    {idx : String → Option Int} {val : Valuation} {t : σ.Ty} {f : String} {i : Nat} {o : ObservationPath}
    {ts : List (StepR Ty)} (h : Seen σ tc Fit idx val t (.field f :: o) (.field i :: ts)) :
    ∃ u, σ.field t f = some (i, u) := by
  cases h with
  | field at_ _ => exact ⟨_, at_⟩

/-- With `writes(b.lo)` in chapter 9's row the region the state counts as written is
the way of no written path. -/
theorem refused : ¬ Listed "lo" := by
  intro h
  obtain ⟨d, formal⟩ : ∃ d, entered.formal? "b^" = some d := Option.isSome_iff_exists.mp (by decide +kernel)
  have root : ("b^", entryVerName "b^") ∈ entered.roots := by decide +kernel
  have type : entered.tyOf (entryVerName "b^") = some T.pair :=
    same_of (α := Option T) (by decide +kernel)
  obtain ⟨_, mode, reads, writes, _, _, _⟩ := known root formal type
  obtain ⟨_, _, listed⟩ := h (SPt.of point) entered [] [] (List.mem_singleton_self _) point rfl 0 0 rfl owned
    (grow "lo") (oneNode []) 0 answers rfl (viewed "lo") "b^" (entryVerName "b^") d T.pair root formal type
    (by simp [SelectionsEnd, FormalReads.rows, reads, writes, hi])
  have noPositions : CoversRead (grow "lo").boundary answers (positionTerms fields d) (fun _ => none)
      (fun _ => 0) := by
    intro w c p mem way i r t n s _ at_ pair
    rw [covers_lo] at mem
    obtain ⟨_, rfl⟩ : w = true ∧ c = path "lo" := by simpa using mem
    rw [resolved_lo] at way
    cases way
    cases i with
    | zero =>
      obtain rfl : StepR.field 0 = t := by simpa using at_
      cases pair
    | succ i => simp at at_
  obtain ⟨c, ts, mem, way, goes⟩ := listed.written _ _ noPositions hi (by rw [writes]; exact List.mem_singleton_self _)
  rw [covers_lo] at mem
  obtain rfl : c = path "lo" := by simpa using mem
  rw [resolved_lo] at way
  obtain ⟨_, rfl⟩ : "b" = d.parameter ∧ [StepR.field 0] = ts := by simpa using way
  unfold RegionReads.Goes at goes
  rw [mode] at goes
  have seen : Seen fields cells (Shaped cells) (fun _ => none) (fun _ => 0) T.pair [.field "hi"] [.field 0] :=
    goes.1
  obtain ⟨u, at_⟩ := seen_field seen
  have index : some 0 = some 1 := congrArg (Option.map Prod.fst) (at_.symm.trans field_hi)
  exact absurd index (by decide)

/-! ### An entry that goes on after a selection of many elements -/

theorem mem_known {σ : StateSetting} {st : State σ} {r : String} {d : FormalReads} (h : st.formal? r = some d) :
    (r, d) ∈ st.known := by
  unfold State.formal? at h
  split at h
  · cases h
  · exact StateProof.mem_of_lookup _ h

theorem ends : AllSelectionsEnd fields edges := by
  intro p st pre post edge r d formal
  obtain ⟨_, rfl, rfl, rfl⟩ : p = SPt.of point ∧ st = entered ∧ pre = [] ∧ post = [] := by simpa [edges] using edge
  have all : (entered.known.all fun x => SelectionsEnd x.2) = true := by decide +kernel
  exact List.all_eq_true.mp all _ (mem_known formal)

/-- `writes(b[i..j].lo)`, where `b` is an array of pairs. -/
abbrev below : StateSetting :=
  rows [] [("b", { path := [], selection := .interval "i" "j", suffix := [.field "lo"] })]

def enteredBelow : State below := entryRoots below (one below (T.ref (T.arr T.pair)))

theorem ends_refused : ¬ AllSelectionsEnd below [(SPt.of point, some enteredBelow, [])] := by
  intro h
  obtain ⟨d, formal⟩ : ∃ d, enteredBelow.formal? "b^" = some d := Option.isSome_iff_exists.mp (by decide +kernel)
  have ends := h (SPt.of point) enteredBelow [] [] (List.mem_singleton_self _) "b^" d formal
  have not : ((enteredBelow.formal? "b^").all fun d => !SelectionsEnd d) = true := by decide +kernel
  rw [formal, Option.all_some, ends] at not
  cases not

/-! A part is compared along with the length it selects by. -/

def lastPath : CodePath := ⟨.refParam "w", [.part .last]⟩
def lengthPath : CodePath := ⟨.refParam "w", [.measure "len"]⟩

def removal (length : Bool) : Boundary FTy Clause :=
  bnd [refP "w"] (ent .writes "w" lastPath.steps ::
    if length then [ent .writes "w" lengthPath.steps] else [])

theorem with_length : LengthsListed (removal true) (ComparedCalls.answers false) "w" := by
  intro w c ts k r mem resolved at_ byLength
  change (w, c) ∈ [(true, lastPath), (true, lengthPath)] at mem
  rcases List.mem_cons.mp mem with eq | mem
  · cases eq
    change some (Loc.path ⟨.refParam "w", [.part FTy.u64 .last]⟩) = _ at resolved
    cases resolved
    cases k with
    | zero => exact ⟨true, lengthPath, [.measure Layout.len], by decide +kernel, rfl, .inl rfl⟩
    | succ => cases at_
  · cases List.mem_singleton.mp mem
    change some (Loc.path (Ty := FTy) ⟨.refParam "w", [.measure Layout.len]⟩) = _ at resolved
    cases resolved
    cases k with
    | zero =>
      cases at_
      cases byLength
    | succ => cases at_

theorem without_length : ¬ LengthsListed (removal false) (ComparedCalls.answers false) "w" := by
  intro listed
  obtain ⟨w, c, us, mem, resolved, covers⟩ :=
    listed true lastPath [.part .u64 .last] 0 (.part .u64 .last) (List.mem_singleton_self _) rfl rfl rfl
  change (w, c) ∈ [(true, lastPath)] at mem
  cases List.mem_singleton.mp mem
  change some (Loc.path ⟨.refParam "w", [.part FTy.u64 .last]⟩) = _ at resolved
  cases resolved
  rcases covers with eq | above
  · cases eq
  · cases List.prefix_nil.mp above

end Regions

/-! ## One node and one value for a point -/
namespace Runs

open ComparedCalls (realization)

def names : ViewMap := { name := fun _ => "main", node := fun _ j => j }

theorem agree : RunsAgree (Ty := FTy) names { node := fun _ => some (0, 0) } (realization true 0 1) (realization true 0 1).val :=
  ⟨(fun _ _ _ h => by cases h; rfl), fun _ _ _ _ => ⟨0, 0, rfl⟩, fun _ _ => rfl,
    (fun _ _ h => by cases h), fun _ _ h => by cases h⟩

/-- Another node for the point. -/
theorem other_node : ¬ RunsAgree (Ty := FTy) names { node := fun _ => some (0, 1) } (realization true 0 1) (realization true 0 1).val := by
  intro h
  have same : some ("main", 0) = some ("main", 1) := h.site 0 0 1 rfl
  cases same

/-- Another value for a position. -/
theorem other_value : ¬ RunsAgree (Ty := FTy) names { node := fun _ => some (0, 0) } (realization true 0 1) (realization true 2 1).val := by
  intro h
  have same := congrFun (h.values (ComparedCalls.machine (.owned .unit)) ComparedCalls.frame) (symIx "i")
  exact absurd same (by decide +kernel)

/-- A supplied point at the entry of the same definition in both views. -/
private def library : Realization FTy Nat :=
  { realization true 0 1 with
    site := fun _ => none
    supplied := fun _ => some "append"
    entry := fun _ => some 0 }

private def linkedNames : ViewMap :=
  { names with name := fun i => if i = 1 then "append" else "main" }

private def linked (fn : Nat) (entry : Bool) : NodeMap Nat FTy :=
  { node := fun _ => none, supplied := fun p => some ⟨fn, 0, entry && p == 0, none⟩ }

theorem linked_agree : RunsAgree linkedNames (linked 1 true) library library.val := by
  refine ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h), fun _ _ => rfl, ?_,
    fun _ _ _ => ⟨_, rfl⟩⟩
  intro p a found
  cases found
  refine ⟨rfl, rfl, ?_⟩
  change (true && p == 0) = true ↔ some 0 = some p
  simp only [Bool.true_and, beq_iff_eq, Option.some.injEq]
  exact eq_comm

theorem wrong_function : ¬ RunsAgree linkedNames (linked 0 true) library library.val := by
  intro h
  have wrong : some "append" = some "main" := (h.supplied 0 ⟨0, 0, true, none⟩ rfl).2.1
  exact absurd wrong (by decide +kernel)

theorem continuation : ¬ RunsAgree linkedNames (linked 1 false) library library.val := by
  intro h
  have wrong : false = true := (h.supplied 0 ⟨1, 0, false, none⟩ rfl).2.2.mpr rfl
  cases wrong

theorem missing_point : ¬ RunsAgree (Ty := FTy) linkedNames { node := fun _ => none } library library.val := by
  intro h
  obtain ⟨_, found⟩ := h.marked 0 "append" rfl
  cases found

end Runs

/-! ## Where an arrival has its roots -/
namespace Roots

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt}

theorem read : RootsPlaced R src m prior s f (R.reading src m prior s f) := fun _ => .inl rfl

/-- An arrival with no place for the function's own bindings. -/
theorem nowhere : ¬ RootsPlaced R src m prior s f { R.reading src m prior s f with place := fun _ => none } := by
  intro h
  have own : referentBinding "x" = none := by decide +kernel
  rcases h "x" with same | ⟨referent, _⟩
  · rw [FormsProof.reading_place own] at same
    cases same
  · exact referent own

end Roots

/-! ## What a write has beside its place and content -/
namespace Stands

/-- A state in which `x` names a value of type `u64` that an evaluation made. -/
def st : State onRing := ({} : State onRing).addValue "x" .own u64

/-- The valuation that gives `x` this value. -/
def gives (w : Owned) : SValuation :=
  { base := fun _ => none, own := fun _ => some (.owned w), took := fun _ => none, place := fun _ => none }

theorem value_typed : ValueTyped st (gives (u 9)) "x" := by
  intro h t content type
  have holds : contentIn (evalAll onRing (gives (u 9)) st) (st.canon "x") = some (.owned (u 9)) := by decide +kernel
  have typed : st.tyOf (st.canon "x") = some u64 :=
    same_of (α := Option T) (by decide +kernel)
  rw [holds] at content
  rw [typed] at type
  cases content
  cases type
  decide +kernel

/-- A state in which `x` names a value of the type of a pair. -/
def other : State onRing := ({} : State onRing).addValue "x" .own T.pair

theorem value_refused : ¬ ValueTyped other (gives (u 9)) "x" := by
  intro h
  have type : other.tyOf (other.canon "x") = some T.pair :=
    same_of (α := Option T) (by decide +kernel)
  exact absurd (h (.owned (u 9)) T.pair (by decide +kernel) type) (by decide +kernel)

variable (a : ArrivalAt onRing)

theorem writes : WriteStands st (gives (u 9)) a (.write "c" [] (.value "x") "c1") :=
  And.intro (by decide +kernel) (And.intro (fun h => nomatch h) fun _ e => by cases e; exact value_typed)

theorem consumes : WriteStands st (gives (u 9)) a (.write "c" [] .consumed "c1") :=
  And.intro (by decide +kernel) (And.intro (fun _ => rfl) fun _ e => nomatch e)

/-- A referent is no binding of the function's own. -/
theorem referent_refused : ¬ WriteStands st (gives (u 9)) a (.write "c^" [] (.value "x") "c1") :=
  fun h => absurd h.1 (by decide +kernel)

/-- A part is no whole binding. -/
theorem part_refused : ¬ WriteStands st (gives (u 9)) a (.write "c" [.field "lo"] .consumed "c1") :=
  fun h => nomatch h.2.1 rfl

theorem other_type_refused : ¬ WriteStands other (gives (u 9)) a (.write "c" [] (.value "x") "c1") :=
  fun h => value_refused (h.2.2 "x" rfl)

/-- What a reference refers to is not taken through it. -/
theorem through_refused : ¬ WriteStands st (gives (u 9)) a (.through "x" [] .consumed "c1") :=
  fun h => h.1 rfl

/-- An arrival that has a place for each name. -/
def anywhere : ArrivalAt onRing :=
  { store := {}, entry := {}, history := ([] : List Root), took := fun _ => none, place := fun r => some (pl r) }

/-- A new binding `c` is given the content of `x`. -/
theorem declares : WrittenAt st (gives (u 9)) anywhere (pl "c") (some (.owned (u 9))) (.declare "c" "c" "x" "c1") :=
  And.intro (by decide +kernel) (And.intro rfl (And.intro (by decide +kernel) rfl))

/-- The same act with a parameter's referent for its root, of whatever content. -/
theorem declared_referent_refused (h : Option Held) :
    ¬ WrittenAt st (gives (u 9)) anywhere (pl "c^") h (.declare "c" "c^" "x" "c1") :=
  fun is => absurd is.1 (by decide +kernel)

/-- A valuation that gives `x` no content. -/
def without : SValuation := { gives (u 9) with own := fun _ => none }

/-- The same act where `x` has no content. -/
theorem declared_empty_refused (h : Option Held) :
    ¬ WrittenAt st without anywhere (pl "c") h (.declare "c" "c" "x" "c1") := by
  intro ⟨_, _, same, some_⟩
  rw [same] at some_
  exact absurd some_ (by decide +kernel)

end Stands

/-! ## The change a row makes -/
namespace Makes

open RowPrefixes (after_ firstStore place)

/-- `after_` writes `x` next. -/
theorem written : ∃ t, RowMakes {} after_ firstStore [] (place "x") (some (.owned .unit)) t := by
  obtain ⟨t, put⟩ : ∃ t, firstStore.put (place "x") (some (.owned .unit)) = some t :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  exact ⟨t, Or.inl ⟨after_, firstStore, _, _, .entry, .write rfl (by decide +kernel) put⟩⟩

theorem adds {P : Type} {r : StrandReach} {row next : Row P} {s t : Store} {a : Access} {added : List RowEvent}
    (step : RowAdvance r row s a added next t) : added ≠ [] := by
  cases step with
  | write =>
    unfold RowEvent.ofWrite
    split <;> exact fun h => nomatch h
  | _ => exact fun h => nomatch h

/-- It makes no other change next. -/
theorem written_only {p : Place} {h : Option Held} {t : Store} (makes : RowMakes {} after_ firstStore [] p h t) :
    (RowEvent.accesses (changeRecords p h)).map (fun a => (a.kind, a.place)) = [(.write, place "x")] := by
  rcases makes with ⟨row, s, x, next, before, step⟩ | ⟨⟨_, _, _, _, _, _, _, run, _⟩, _⟩
  · generalize records : ([] : List RowEvent) = acc at before
    cases before with
    | entry =>
      generalize changeRecords p h = added at step ⊢
      unfold after_ at step
      cases step with
      | write ha _ _ =>
        rw [ha]
        decide +kernel
    | step _ last => exact absurd (List.append_eq_nil_iff.mp records.symm).2 (adds last)
  · have stops : (match execRow {} after_ firstStore [] with | .ok .. => false | .stuck _ => true) = true := by
      decide +kernel
    rw [run] at stops
    cases stops

/-- The row's change is a write, and an act that consumes `x` is not made by it. -/
theorem consumption_refused (t : Store) : ¬ RowMakes {} after_ firstStore [] (place "x") none t :=
  fun h => absurd (written_only h) (by decide +kernel)

theorem other_place_refused (t : Store) : ¬ RowMakes {} after_ firstStore [] (place "i") (some (.owned .unit)) t :=
  fun h => absurd (written_only h) (by decide +kernel)

/-- A state with the binding `x`. -/
def st : State onRing := { roots := [("x", "x1")] }

/-- A store in which `x` holds a reference. -/
def refers : Store := ({} : Store).setRoot (place "x").root (some (.ref (place "i") []))

/-- The row's store has a reference the arrival's lacks. -/
theorem keeps : KeepsReferences st ([], 0) refers {} := fun _ _ _ there => nomatch there

/-- The arrival's has one the row's lacks. -/
theorem keeps_refused : ¬ KeepsReferences st ([], 0) {} refers := by
  intro h
  have there := h ("x", "x1") (List.mem_singleton_self _) (.ref (place "i") []) (Store.root?_setRoot_self _ _ _) rfl
  cases there

end Makes

/-! ## What a window holds in its slots

`StateLaws.slots_typed` of a setting whose windows are of integers. -/
namespace Slots

open StateCounter.IndexSupport (layout)

def SlotsTyped (σ : StateSetting) : Prop :=
  ∀ (ty el : σ.Ty) (a c : Owned) (k : Nat), σ.typed a ty = true → σ.element ty = some el →
    a.at? (σ.toRelSetting.slotPath ty k) = some c → σ.typed c el = true

def every (f : Owned → Bool) : Parts → Bool
  | .nil => true
  | .vacant r => every f r
  | .full v r => f v && every f r

theorem every_get {f : Owned → Bool} : ∀ (ps : Parts) (k : Nat) (w : Owned), every f ps = true →
    ps.get? k = some (some w) → f w = true
  | .nil, _, _, _, h => by cases h
  | .vacant _, 0, _, _, h => by cases h
  | .vacant r, k + 1, w, all, h => every_get r k w all h
  | .full v _, 0, w, all, h => by
    cases h
    exact (Bool.and_eq_true_iff.mp all).1
  | .full _ r, k + 1, w, all, h => every_get r k w (Bool.and_eq_true_iff.mp all).2 h

/-- `layout`, with each part of a window an integer. -/
def checked : StateSetting :=
  { layout with
    listedLayout := fun _ => none
    toRelSetting := { layout.toRelSetting with element := fun t => match t with | .arr _ => some u64 | _ => none }
    typed := fun w ty => match ty, w with
      | .arr _, .agg _ _ ps => every (tTyped · u64) ps
      | .arr _, _ => false
      | _, _ => tTyped w ty }

theorem typed : SlotsTyped checked := by
  intro (ty : T) (el : T) a c k whole element at_
  cases ty with
  | arr e =>
    obtain rfl : u64 = el := Option.some.inj element
    cases a with
    | agg heap tag ps =>
      have found : (Owned.agg heap tag ps).at? [k] = some c := at_
      cases part : ps.get? k with
      | none => simp [Owned.at?, part] at found
      | some x =>
        cases x with
        | none => simp [Owned.at?, part] at found
        | some w =>
          obtain rfl : w = c := by simpa [Owned.at?, part] using found
          exact every_get ps k w whole part
    | _ => cases whole
  | _ => cases element

/-- `layout` asks of a window its tag alone. -/
theorem refused : ¬ SlotsTyped layout := by
  intro h
  have element : layout.element (T.arr u64) = some u64 :=
    same_of (α := Option T) (by decide +kernel)
  have typed := h (T.arr u64) u64 (.agg false 0 (Parts.ofList [some (Owned.bool true)])) (Owned.bool true) 0
    (by decide +kernel) element (by decide +kernel)
  exact absurd typed (by decide +kernel)

end Slots

end WritePremises
