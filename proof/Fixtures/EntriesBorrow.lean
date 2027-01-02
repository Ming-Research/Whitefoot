import Fixtures.ChapterSetting
import Fixtures.RowActsInstances
import Fixtures.MapMeasures
import Fixtures.NumberChecks
import Whitefoot.StateReadingProof
import Whitefoot.ChapterSettingProof.CountWords
import Whitefoot.ChapterSettingProof.Rows

/-!
# Borrowing the length of selected entries [PRE-1, MSR-1, REF-2]

The entries are selected already when the borrow starts, and only their length is
observed. The first part takes the borrow from the source: what the row gives and the
acts the reading gives, at the declared entry type, with a known referent and without.
The second applies the state's own theorems (`entries_formed`, `number_place_read`) to
selections of no, one and two keys, and to one of as many keys of another set.
-/

namespace EntriesBorrow

open Kernel Fixture

private def setting : StateSetting :=
  { ChapterSettingCases.input.chapterSetting with
    rowPaths := fun _ _ => [{ path := [], selection := .measure "len" }] }

private def scalar : MT := .ref (.one Ty.u64)
private def entriesTy : MT := .ref (.one (Ty.prelude "Entries" [Ty.u8]))

/-! ## From the source -/

private def walkLines : List String := [
  "fn walk(before: &Entries<u8>) -> result: u64 reads(before.len) {",
  "  let length = &before^.len;",
  "  return length^;",
  "}"]

private def text : String := String.join (walkLines.map (· ++ "\n"))

/-- The borrow is the second statement and its holder a local, as in
`share2-pos-entries-length-reference-across-loop-rounds-one-object`. -/
private def second : String :=
  "fn walk(m: &ConcurrentHashMap<u8>, first: &KeySet) -> result: u64 reads(m), reads(first) {\n" ++
  "  let before = &m^[first^];\n  let length = &before^.len;\n  return length^;\n}\n"

private def act : ActId := ([], 0)
private def table := Place.binding act "table"
private def keySet := Place.binding act "keys"

/-! ## The transfers of the entire function -/

private def walkSetting : StateSetting :=
  { ChapterSettingCases.input.chapterSetting with
    constant := fun _ => none
    theorySup := ObligationProblem.sup { ChapterSettingCases.input.relSetting with constant := fun _ => none }
    rowPaths := fun fn x =>
      if fn == "walk" && x == "before" then [{ path := [], selection := .measure "len" }] else [] }

local instance : DecidableEq Ty := Ty.decEq
local instance : DecidableEq walkSetting.Ty := inferInstanceAs (DecidableEq MT)

private def walkRows : RowParams :=
  { Fixture.params with
    operation := tableOperation
    callee := fun _ path => .unresolved ("::".intercalate path)
    remaining := fun _ _ _ => none
    step := fun _ _ => none
    measure := fun _ s => if s.tokens.map (·.text) == [".", "len"] then some .entries else none }

private def walkSig : EntrySig walkSetting :=
  { fn := "walk", params := [("before", entriesTy, true)], ranges := [("before", .run)],
    contract := { params := ["before"], result := "result", requires := [], ensures := [] },
    ctx := { params := [("before", entriesTy)], results := [("result", .owned Ty.u64)] } }

private def walkParams : SourceStateParams walkSetting where
  entry f := if f.name == "walk" then some walkSig else none
  declared x :=
    if x == "walk" then
      some { params := ["before"], resultTy := .owned Ty.u64, ctx := walkSig.ctx, contract := walkSig.contract }
    else none
  litTy := firstCaseLitTy
  exprTy _ _ e := match e.tokens.map (·.text) with
    | ["&", "before", "^", ".", "len"] | ["length"] => some scalar
    | ["before"] => some entriesTy
    | ["before", "^", ".", "len"] | ["length", "^"] | ["0_u64"] => some (.owned Ty.u64)
    | _ => none
  refOf := firstCaseRefOf
  stateOf _ := none
  headerInvariants _ _ := []
  localInvariant _ _ := none
  separation _ _ := none
  rowReading _ _ _ := none

private def walkBytes : Bytes := nats% linesBytes walkLines
private def walkItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes walkLines))
private def walkTree : Tree := .node "program" (CTree.toTreeList walkItems)
private def walkSource := readSource walkTree

private theorem walkParses : ∃ toks, judgeRecord .source walkBytes = .derived walkTree toks := by
  have facts : LitFacts walkBytes walkItems fnWords [0, walkBytes.length] [(0, 1)] (fun _ => [0, 1]) :=
    ⟨rfl, fnWords_own, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  exact ⟨_, literal_derives recognitionExact grammarUnambiguous facts⟩

private def walkType (n : Tree) : Option MT :=
  match n.tokens.map (·.text) with
  | ["Entries", "<", "u8", ">"] => some (.owned (Ty.prelude "Entries" [Ty.u8]))
  | ["u64"] => some (.owned Ty.u64)
  | _ => none

private def walkRoot (_ : SourceFn) (b : String) : Option MT :=
  if b == "before" then some entriesTy else if b == binderName "length" [0] then some scalar else none

private theorem walkTyping :
    TypingFacts walkSource walkRows walkParams walkType walkRoot [] where
  pages := PageTypes.none
  signatures := by decide +kernel
  expressions := by decide +kernel
  borrows := by decide +kernel
  passed := by decide +kernel
  rows := by decide +kernel
  objects := by decide +kernel
  noOther := by decide +kernel
  single := by decide +kernel

private theorem integerAt {b : Nat} {s : Bool} {z : Int} {t : MT}
    (h : walkSetting.typed (.int b s z) t = true) :
    t = .owned (.int b s) ∧ inRange b s z = true := by
  cases t with
  | owned ty =>
    have fit : (ty == Ty.int b s && inRange b s z) = true :=
      ChapterInput.proper_of_typed (I := ChapterSettingCases.input) (t := ty) (w := .int b s z) h
    obtain ⟨same, range⟩ := Bool.and_eq_true_iff.mp fit
    exact ⟨congrArg MT.owned ((Ty.beq_iff _ _).mp same), range⟩
  | _ => exact (Bool.false_ne_true h).elim

private theorem walkWord {w : Owned} :
    walkSetting.typed w wordMT = true ↔ mtTyped w wordMT = true := by
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := ChapterInput.typed_integer (I := ChapterSettingCases.input) h
    exact mtTyped_u64 (integerAt h).2
  · intro h
    obtain ⟨z, rfl⟩ := mtTyped_int h
    exact ChapterSettingCases.input.count_words.whole z (mtTyped_inRange h)

private theorem walkTypes : TypesRead walkSource walkRows walkParams := by
  refine TypesRead.of_facts walkTyping (fun _ => rfl) (fun _ h => (List.not_mem_nil h).elim)
    (fun _ u h => by change none = some u at h; cases h) ?_ ?_ ?_
  · intro ty h
    have eq : some (MT.owned .unit) = some ty := h
    cases eq
    decide +kernel
  · intro ty h
    rw [litTy_word (z := 1) h]
    exact walkWord.mpr word_one
  · intro ty w z h hw applied
    rw [litTy_word (z := 1) h] at hw ⊢
    exact walkWord.mpr (wordRow_typed rows_add Values.exact2_typed.1 (by decide +kernel)
      (walkWord.mp hw) word_one (table_applies spelled_add applied))

/-- The only step below a referent in this source is the entries length. -/
private def walkStep (t : MT) (s : Tree) : Bool :=
  match s.kids with
  | [.leaf _, .leaf f] => !pageStep walkSetting t s && f.text == "len" &&
      (walkSetting.field t f.text).isNone && s.tokens.map (·.text) == [".", "len"]
  | _ => false

private def walkPlace (f : SourceFn) (x : SPos × Tree) : Bool :=
  match x.2.kids with
  | [.node "atom" [p]] => (placeBase? f x.1 p).all fun (b, held, steps) =>
      (baseTy walkSetting (walkRoot f) b held).any fun t =>
        match steps with
        | [] => true
        | [s] => walkStep t s
        | _ => false
  | _ => true

private theorem noSteps (σ : StateSetting) (t : σ.Ty) : StepsSelect walkRows walkSource σ t [] := by
  rw [StepsSelect]
  trivial

private theorem walkPlaces : PlacesRead walkSource walkRows walkParams := by
  refine PlacesRead.of_places (rootTy := walkRoot) (fun _ => rfl) PageTypes.none
    (fun f hf => gives_of_givesB (List.all_eq_true.mp walkTyping.expressions f hf))
    ?_ (fun _ _ _ => rfl) (by decide +kernel) (by decide +kernel) walkTyping.single
    ?_ (fun _ _ _ => rfl) (fun _ _ => rfl) (noDescriptors (fun _ => rfl))
  · intro f hf x hx p hp b held steps base
    have all : (walkSource.fns.all fun g => (typedExprs g).all (walkPlace g)) = true := by decide +kernel
    have one := List.all_eq_true.mp (List.all_eq_true.mp all f hf) x hx
    unfold walkPlace at one
    rw [hp] at one
    simp only [placeExpr, Tree.kids, base, Option.all_some] at one
    obtain ⟨t, ht, good⟩ := StatementInstances.any_some one
    refine ⟨t, ht, ?_⟩
    rcases steps with _ | ⟨s, _ | ⟨_, _⟩⟩
    · exact noSteps walkSetting t
    · change walkStep t s = true at good
      unfold walkStep at good
      split at good
      · rename_i tok field kids
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at good
        obtain ⟨⟨⟨plain, _⟩, absent⟩, tokens⟩ := good
        have measured : walkRows.measure walkSource s = some .entries := ite_eq_left tokens
        rw [stepsSelect_cons plain]
        refine ⟨?_, fun _ => noSteps walkSetting t, fun _ h => (h rfl).elim⟩
        simp [StepSelects, kids, measured, absent, MeasureSelects]
      · cases good
    · cases good
  · intro pt
    refine ⟨fun _ => none, fun _ gone => ?_⟩
    change [] = gone.filterMap (fun _ => (none : Option (Place × (Owned → List ObjId))))
    induction gone with
    | nil => rfl
    | cons _ _ ih => exact ih

private theorem walkListed : walkSig.ListsRuns := by
  intro x t ty mem _ refers ordinary
  have eq : (x, t, true) = ("before", entriesTy, true) := List.mem_singleton.mp mem
  cases eq
  have view : some (MT.owned (Ty.prelude "Entries" [Ty.u8])) = some ty := refers
  cases view
  have selected : (walkSetting.entryElement (.owned (Ty.prelude "Entries" [Ty.u8]))).isSome = true :=
    by decide +kernel
  rw [ordinary] at selected
  cases selected

private theorem enteredWalk {f : SourceFn} {sig : EntrySig walkSetting}
    (h : walkParams.entry f = some sig) : f.name = "walk" ∧ sig = walkSig := by
  change (if f.name == "walk" then some walkSig else none) = some sig at h
  split at h
  · rename_i eq
    exact ⟨eq_of_beq eq, (Option.some.inj h).symm⟩
  · cases h

private theorem noSubscripts (σ : StateSetting) (t : σ.Ty) : SubscriptsElements σ t [] := by
  rw [SubscriptsElements]
  trivial

private theorem walkRowFacts :
    RowReadFacts walkSource walkRows walkParams ["before"] ["walk"] where
  writes := by decide +kernel
  reads := by decide +kernel
  known := by decide +kernel
  placed := by
    intro f _ sig entered x r h
    obtain ⟨name, rfl⟩ := enteredWalk entered
    rcases h with written | ⟨hx, read⟩
    · exact absurd written List.not_mem_nil
    obtain rfl := List.mem_singleton.mp hx
    rw [name] at read
    have eq : r = { path := [], selection := .measure "len" } := List.mem_singleton.mp read
    subst r
    let view := MT.owned (Ty.prelude "Entries" [Ty.u8])
    refine ⟨("before", entriesTy, true), List.mem_cons_self, rfl, rfl, view, rfl,
      by decide +kernel, ?_⟩
    refine ⟨noSubscripts walkSetting view, fun base hb => ?_⟩
    have same : some view = some base := hb
    cases same
    exact ⟨by change walkSetting.field view "len" = none; decide +kernel,
      noSubscripts walkSetting view⟩
  ranges := by decide +kernel
  operands := by decide +kernel
  calls := by decide +kernel

private theorem walkRowsRead : RowsRead walkSource walkRows walkParams := by
  refine RowsRead.of_facts walkRowFacts ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro fn x hx
    have ne : x ≠ "before" := by simpa using hx
    change (if fn == "walk" && x == "before" then _ else _) = _
    simp [ne]
  · intro name d hd _
    simp only [walkParams] at hd
    split at hd <;> cases hd
    rfl
  · intro call row d resolved
    unfold resolveCall at resolved
    split at resolved <;> cases resolved

private theorem walkFacts : ReadingFacts walkSource walkRows walkParams where
  names := by decide +kernel
  roots := by decide +kernel
  entries := by decide +kernel
  calls := by decide +kernel
  listed := by
    intro f _ sig he _
    rw [(enteredWalk he).2]
    exact walkListed
  literals := by decide +kernel
  rowKeys := by decide +kernel
  borrows := by decide +kernel
  nullary := by decide +kernel
  parts := by decide +kernel
  copied := by decide +kernel
  stored := by decide +kernel
  noHeader := by decide +kernel
  noLocal := by decide +kernel
  noSeparation := by decide +kernel
  noCarried := by decide +kernel
  arguments := by decide +kernel
  returned := by decide +kernel

private theorem walkQueries : QueriesRead walkSetting.toRelSetting MT.ownedTy? where
  ints _ _ := rfl
  named := by
    intro n t u h own
    cases ownedTy_some own
    change (numTyNamed? n).map MT.owned = some (.owned u) at h
    cases hn : numTyNamed? n with
    | none => rw [hn] at h; cases h
    | some v => rw [hn] at h; cases h; rfl
  value h := rowValue_back h

/-- The source reading includes the actual range parameter and the declared
read of its length. Neither is inferred from a successful machine run. -/
theorem walkReading : StateReading walkSource walkRows walkParams [] := by
  refine StateReading.of_facts (tree := walkTree) walkFacts
    (noInstances (fun _ _ => rfl)) (noInstanceResults (fun _ _ => rfl)) ?_
    (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_
    walkTypes walkPlaces walkRowsRead ?_ ?_ (fun _ _ h => by cases h)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    ChapterSettingCases.input.count_words.whole
    (fun _ h => (integerAt h).2) rfl (fun _ _ _ _ h => (integerAt h).1) ?_
    ⟨(StateProof.chapterCells ChapterSettingCases.input).rows,
      (StateProof.chapterCells ChapterSettingCases.input).measures⟩ rfl
  · obtain ⟨toks, h⟩ := walkParses
    exact ⟨_, _, toks, h⟩
  · intro path row h
    cases h
  · refine ⟨MT.ownedTy?, ?_, walkQueries, fun _ _ _ _ _ _ h => by cases h⟩
    intro t b s w ht hw
    cases ownedTy_some ht
    exact ChapterInput.typed_integer (I := ChapterSettingCases.input) hw
  · intro st r args h
    cases h
  · intro n z t h hn
    have hw := mtTyped_count (mtTyped_u64 (integerAt h).2) hn
    exact Bool.and_eq_true_iff.mpr ⟨hw, walkWord.mpr hw⟩
  · intro d hd _ _
    have singleton : walkSource.decls = [walkSource.decls.headD (.node "" [])] := rfl
    change d ∈ walkSource.decls at hd
    rw [singleton] at hd
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨rfl, rfl, rfl⟩
  · intro f _ d sig hd he _
    obtain ⟨name, rfl⟩ := enteredWalk he
    rw [name] at hd
    cases hd
    rfl
  · intro f _ pt gone _ r h
    exact absurd h List.not_mem_nil
  · intro t u h
    cases t <;> cases h
    rfl
  · intro b s m w
    have none_ : measuresOf ChapterSettingCases.input.inv (.int b s) = [] := by
      unfold measuresOf rowOf
      split <;> first | rfl | (rename_i no; cases no)
    change (ChapterSettingCases.input.measureNat (.owned (.int b s)) m w).map Int.ofNat = none
    unfold ChapterInput.measureNat ChapterInput.measureCell
    dsimp only
    rw [none_]
    rfl

private def walkFormation (source : String) : Option (Bool × Bool × Bool × Bool) := do
  let .derived tree _ := judgeRecord .source (bytesOf source) | none
  let src := readSource tree
  let code := Kernel.srcCode walkRows walkParams src
  let transfers := code.transfers ObligationProblem.derives
  let steps := transfers.flatMap fun (_, st, acts) => (st.map (·.walkActs acts)).getD []
  let borrowed := steps.any fun (st, a) => match a with
    | .refPart _ _ [.field "len"] _ => a.formedIn st
    | _ => false
  let read := steps.any fun (st, a) => match a with
    | .readThrough _ ref [] => a.formedIn st && (st.targetsOf st.nodes.length ref).any (·.entriesLength)
    | _ => false
  let refused := steps.any fun (st, a) => match a with
    | .through ref [] _ _ => !a.formedIn st && (st.targetsOf st.nodes.length ref).any (·.entriesLength)
    | _ => false
  return (borrowed, read, refused, transfers.all fun (_, st, acts) => st.any (·.actsFormed acts))

#eval OwnFixture.expectEq "read through the borrowed length in walk"
  (walkFormation text) (some (true, true, false, true))
#eval OwnFixture.expectEq "write through the borrowed length in walk"
  (walkFormation (text.replace "return length^;" "set length^ = 0_u64;\n  return length^;") |>.map
    (fun (borrowed, _, refused, formed) => (borrowed, refused, formed))) (some (true, true, false))

/-- Compare the row with the map's number word and check the generated acts
at the declared entry type, both with and without a known referent root. -/
private def observed (program : String) (n : Nat) (known : Bool) : Option (Bool × Bool × Bool × Bool × Bool) := do
  let .derived tree _ := judgeRecord .source (bytesOf program) | none
  let src := readSource tree
  let f ← src.fn? "walk"
  let (_, e) ← (typedExprs f).find? fun x => x.1 == [n] && (borrowedOutright x.2).isSome
  let [atom] := e.kids | none
  let names := scopeAt f [n]
  let r ← names.lookup "before"
  let prm : RowParams := { Fixture.params with measure := fun _ _ => some .entries }
  let rd : ActReads setting :=
    { names, referent := if known then referentAt f [n] else fun _ => none,
      place := if known then referentPlaceAt f [n] else fun _ => none,
      litTy := fun _ => none, exprTy := fun _ => some scalar, measure := measured? prm src }
  let selection := Held.range table.keyedBase [table.entry [], table.entry [0, 255]] [keySet]
  let store : Store := { acts := [act], roots := [(table.root, .owned (.emptyMap 0)),
    (keySet.root, .owned MapMeasures.twoKeys.owned), (.binding act r, selection)] }
  let row : Row Unit := withAtom prm src act names 60 atom fun h =>
    .write (.binding act "result") h (.finish (.goto ()))
  let .ok result _ _ := execRow {} row store [] | none
  let expected := Held.ref (table.below [Layout.lengths, 2]) [keySet]
  let (acts, _) ← atomActs rd "length" 60 atom
  let sig : EntrySig setting :=
    { fn := "walk", params := [(r, entriesTy, true)], ranges := [(r, .run)],
      contract := { params := [r], result := "result", requires := [], ensures := [] }, ctx := {} }
  let projected := match acts with
    | [.read x b [], .refPart _ y [.field "len"] _] => b == r && x == y
    | _ => false
  let later := scopeAt f [n + 1]
  let holder ← later.lookup "length"
  let (_, read) ← (typedExprs f).find? fun x =>
    x.1 == [n + 1] && x.2.tokens.map (·.text) == ["length", "^"]
  let [use_] := read.kids | none
  let useRd : ActReads setting :=
    { names := later, referent := referentAt f [n + 1], place := referentPlaceAt f [n + 1],
      litTy := fun _ => none, exprTy := fun _ => some (.owned Ty.u64) }
  let (uses, _) ← atomActs useRd "count" 60 use_
  let useRow : Row Unit := withAtom Fixture.params src act later 60 use_ fun h =>
    .write (.binding act "answer") h (.finish (.goto ()))
  let some word := result.root? (.binding act "result") | none
  let saved := { result with roots := (.binding act holder, word) :: result.roots }
  let .ok finish _ _ := execRow {} useRow saved [] | none
  let all := acts ++ [.declare holder holder "length" "bound length"] ++ uses
  return (result.root? (.binding act "result") == some expected, sig.formed && borrowsPlain prm src e, projected,
    finish.root? (.binding act "answer") == some (.owned (.int 64 false 2)),
    (stateAtEntry setting sig).actsFormed all)

#eval OwnFixture.expectEq "known Entries length (row, entry, projection, read, acts)"
  (observed text 0 true) (some (true, true, true, true, true))
#eval OwnFixture.expectEq "indirect Entries length (row, entry, projection, read, acts)"
  (observed text 0 false) (some (true, true, true, true, true))
#eval OwnFixture.expectEq "second borrow of an Entries length (row, entry, projection, read, acts)"
  ([true, false].map (observed second 1)) (List.replicate 2 (some (true, true, true, true, true)))

/-- The source counterpart of the call in SelectedLength. The entry
parameter supplies the selection. The borrow precedes the call and the
read follows it. -/
private def paused : Option (Bool × Bool × Bool) := do
  let program := "fn pause() -> result: u64 pure {\n  return 0_u64;\n}\n\n" ++
    "fn walk(before: &Entries<u8>) -> result: u64 reads(before.len) {\n" ++
    "  let length = &before^.len;\n  pause();\n  return length^;\n}\n"
  let .derived tree _ := judgeRecord .source (bytesOf program) | none
  let src := readSource tree
  let f ← src.fn? "walk"
  let _ ← src.fn? "pause"
  let (_, e) ← (typedExprs f).find? fun x => x.1 == [0] && (borrowedOutright x.2).isSome
  let [atom] := e.kids | none
  let names := scopeAt f [0]
  let r ← names.lookup "before"
  let prm : RowParams := { Fixture.params with measure := fun _ _ => some .entries }
  let rd : ActReads setting :=
    { names, referent := referentAt f [0], place := referentPlaceAt f [0],
      litTy := fun _ => none, exprTy := fun _ => some scalar, measure := measured? prm src }
  let (acts, _) ← atomActs rd "length" 60 atom
  let sig : EntrySig setting :=
    { fn := "walk", params := [(r, entriesTy, true)], ranges := [(r, .run)],
      contract := { params := [r], result := "result", requires := [], ensures := [] }, ctx := {} }
  let holder ← (scopeAt f [2]).lookup "length"
  let (_, use_) ← (typedExprs f).find? fun x => x.1 == [2] && x.2.tokens.map (·.text) == ["length", "^"]
  let [read] := use_.kids | none
  let (uses, _) ← atomActs { rd with
    names := scopeAt f [2], referent := referentAt f [2],
    place := referentPlaceAt f [2], exprTy := fun _ => some (.owned Ty.u64) } "count" 60 read
  let pre := acts ++ [.declare holder holder "length" "bound length"]
  let st := stateAtEntry setting sig
  let info : CallInfo setting :=
    { callee := "pause", refs := [], values := [], result := "answer", resultTy := .owned Ty.u64,
      site := "pause", ctx := {},
      contract := { params := [], result := "result", requires := [], ensures := [] } }
  let atCall := st.applyAll pre
  return (st.actsFormed pre && info.formedIn atCall && (callContinuation setting atCall info).actsFormed uses,
    (pre ++ uses).any Act.selectsEntries, st.formsNoLength pre)

#eval OwnFixture.expectEq "call with live count (formed, selects entries, excludes length)"
  paused (some (true, false, false))

/-- What a borrow of the first statement gives by the row and by the acts, where the
rows read its last step as `how`. -/
private def shaped (program : String) (how : Option MeasureRead) (known : Bool) : Option (String × String) := do
  let .derived tree _ := judgeRecord .source (bytesOf program) | none
  let src := readSource tree
  let f ← src.fn? "walk"
  let e ← ((typedExprs f).find? (·.1 == [0])).map (·.2)
  let [atom] := e.kids | none
  let names := scopeAt f [0]
  let r ← names.lookup "before"
  let prm : RowParams := { Fixture.params with measure := fun _ _ => how, step := fun _ _ => some 0 }
  let rd : ActReads setting :=
    { names, referent := if known then referentAt f [0] else fun _ => none,
      place := if known then referentPlaceAt f [0] else fun _ => none,
      litTy := fun _ => none, exprTy := fun _ => some scalar, measure := measured? prm src }
  let selection := Held.range table.keyedBase [table.entry [], table.entry [0, 255]] [keySet]
  let held := if how.isSome then selection else .ref table [keySet]
  let store : Store := { acts := [act], roots := [(table.root, .owned (.emptyMap 0)), (.binding act r, held)] }
  let q := Place.binding act r
  let row : Row Unit := withAtom prm src act names 60 atom fun h =>
    .outside (if h == Held.ref (table.below [0]) [keySet] then "the field below the referent"
      else if h == .ref (q.below [0]) [] then "the field below the binding"
      else if h == .owned (.int 64 false 2) then "two" else "another value")
  let .stuck why := execRow {} row store [] | none
  let acts := match (atomActs rd "length" 60 atom).map (·.1) with
    | none => "none"
    | some [.form _ _ [.field "len"] _ _] => "form"
    | some [.read _ _ [], .form _ _ [.field "len"] _ _] => "read, form"
    | some [.read _ _ [], .refPart _ _ [.field "len"] _] => "read, refPart"
    | some [.read _ _ [], .lengthOf _ _] => "read, lengthOf"
    | some _ => "others"
  return (why, acts)

private def walkOf (e : String) : String :=
  "fn walk(before: &Entries<u8>) -> result: u64 reads(before.len) {\n  let length = " ++ e ++ ";\n  return 0_u64;\n}\n"

-- A length below no referent step has no holder, so it has no act.
#eval OwnFixture.expectEq "missing holder" ([true, false].map (shaped (walkOf "&before.len") (some .entries)))
  (List.replicate 2 (some ("a length of a place that selects no entries", "none")))
-- An ordinary field named `len` keeps its route, by the known root or through the reference.
#eval OwnFixture.expectEq "ordinary field" ([true, false].map (shaped (walkOf "&before^.len") none))
  [some ("the field below the referent", "read, form"), some ("the field below the referent", "read, refPart")]
#eval OwnFixture.expectEq "field of a binding" (shaped (walkOf "&before.len") none true)
  (some ("the field below the binding", "form"))
-- The length read by value stays the length of the run.
#eval OwnFixture.expectEq "by value" ([true, false].map (shaped (walkOf "before^.len") (some .entries)))
  (List.replicate 2 (some ("two", "read, lengthOf")))

/-! ## In the state -/

namespace Taken

open FormsProof

private def m := Place.binding act "m"
private def other := Place.binding act "other"
private def ones := Place.binding act "ones"
private def twos := Place.binding act "twos"

/-- `es` and `fs` select entries of one map by two key sets. -/
private def signature : EntrySig setting :=
  { fn := "walk", params := [("es", entriesTy, true), ("fs", entriesTy, true)], ranges := [("es", .run), ("fs", .run)],
    contract := { params := ["es", "fs"], result := "result", requires := [], ensures := [] }, ctx := {} }

private def selection (ks : Prelude.KeySet) (keys : Place) : Held := (Sel.entries m ks).capture [keys]
private def places (ks : Prelude.KeySet) : List Place := (Sel.entries m ks).places
private def word (ks : Prelude.KeySet) (keys : Place) : EntriesWord := ⟨m, ks.keys.length, [keys]⟩

/-- The two selections are of `ks` and `ls`. -/
private def values (ks ls : Prelude.KeySet) : SValuation :=
  let mapStore : Store := { acts := [act], roots := [(m.root, .owned (.emptyMap 0))] }
  { base := fun x => if x == entryVerName "es^" then some (projectRange mapStore (places ks))
      else if x == entryVerName "fs^" then some (projectRange mapStore (places ls)) else none
    own := fun x => if x == "&es" then some (selection ks ones) else if x == "&fs" then some (selection ls twos) else none
    place := fun x => if x == "es^" || x == "fs^" then some m else some (.binding act x)
    took := fun _ => none }

/-- An arrival where the bindings `held` hold these references. -/
private def arrival (ks ls : Prelude.KeySet) (held : List (String × Held)) (valid : Bool := true) :
    ArrivalAt setting :=
  let all := [("es", selection ks ones), ("fs", selection ls twos)] ++ held
  let store : Store := { acts := [act], roots := (m.root, .owned (.emptyMap 0)) ::
    (all.map fun (x, h) => ((Place.binding act x).root, h)) }
  { store, entry := store, place := (values ks ls).place, took := fun _ => none
    history := all.map fun (x, h) => ⟨(Place.binding act x).root, h.targets.getD [], h.support, valid⟩ }

private def lengthOf (x ref name : String) : List (Act setting) :=
  [.read ref x [], .refPart name ref [.field "len"] scalar]

private def start : State setting := stateAtEntry setting signature

/-- Direct slot lookup at zero misses the first projected entry. The capture
selects that entry and its position in the version. -/
private def projectedEntry : Bool := Id.run do
  let v := values MapMeasures.twoKeys MapMeasures.oneKey
  let some version := v.base (entryVerName "es^") | return false
  let some capture := v.own "&es" | return false
  let some ty := setting.referent entriesTy | return false
  let some p := (places MapMeasures.twoKeys).head? | return false
  let source := start.rangeSource "es^" "&es"
  return signature.formed && (setting.entryElement ty).isSome && version.partCount == 2 &&
    (setting.slot ty version 0).map (setting.toRelSetting.slotPath ty) != some [0] &&
    source.projection == some "&es" &&
    source.address setting (fun _ => some 0) (some m) (some capture) (some capture)
      (some entriesTy) (some version) [.index "zero"] == some (p, [0])

#guard projectedEntry

theorem entries_listed : signature.ListsRuns := by
  intro x t ty mem _ refers ordinary
  change (x, t, true) ∈ [("es", entriesTy, true), ("fs", entriesTy, true)] at mem
  have same : t = entriesTy := by
    rcases List.mem_cons.mp mem with first | second
    · exact congrArg (fun a => a.2.1) first
    · exact congrArg (fun a => a.2.1) (List.mem_singleton.mp second)
  subst t
  have view : some (MT.owned (Ty.prelude "Entries" [Ty.u8])) = some ty := refers
  cases view
  have selected : (setting.entryElement (.owned (Ty.prelude "Entries" [Ty.u8]))).isSome = true := by decide +kernel
  rw [ordinary] at selected
  cases selected

/-! ### The borrow -/

private def before (x : String) : State setting := start.applyAll [.read "base" x []]
private def form : Act setting := .refPart "length" "base" [.field "len"] scalar

private def ready (ks ls : Prelude.KeySet) (x : String) (ls' : Prelude.KeySet) (keys : Place) : Bool :=
  (before x).WellFormed && form.formedIn (before x) &&
    decide (contentIn (evalAll setting (values ks ls) (before x)) ((before x).canon "base") =
      some (.range ⟨m, none⟩ (places ls') [keys])) &&
    NumberChecks.facts (before x) (arrival ks ls []) (values ks ls) "base" m (places ls') [keys]

/-- The borrow proof on these selections: the act is taken from the facts of the state
before it, and names the number the row gives. The number is reached by no ordinary
path (`run_immutable`). -/
theorem borrowed (laws : StateLaws setting) {ks ls ls' : Prelude.KeySet} {x : String} {keys : Place}
    (h : ready ks ls x ls' keys = true) :
    (∃ last, ActsTaken setting (before x) [form] (arrival ks ls []) (arrival ks ls []) (· = values ks ls) last ∧
      ∀ w, last w → contentIn (evalAll setting w ((before x).perform form)) (((before x).perform form).canon "length") =
        some (.ref (m.below [Layout.lengths, (places ls').length]) [keys])) ∧
      ∀ t s, throughPlace setting (before x) (values ks ls) s "base" t [.field "len"] = none := by
  unfold ready at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨well, formed⟩, content⟩, facts⟩ := h
  exact ⟨entries_formed laws well formed fun v is _ => by
    cases is
    exact ⟨rfl, content, NumberChecks.facts_sound facts⟩, fun t s => run_immutable content _ _⟩

private def sets : List Prelude.KeySet := [{}, MapMeasures.oneKey, MapMeasures.twoKeys]
private def twoOthers : Prelude.KeySet := ⟨2, 18, [[1], [2]]⟩

#guard sets.all fun ks => ready ks twoOthers "es" ks ones
#guard sets.all fun ks => ready ks twoOthers "fs" twoOthers twos
-- Another count, other key sets and another map are no facts of the selection.
#guard sets.all fun ks =>
  let holds := NumberChecks.facts (before "es") (arrival ks twoOthers []) (values ks twoOthers) "base"
  holds m (places ks) [ones] && !holds other (places ks) [ones] &&
    !NumberChecks.facts (before "es") (arrival ks twoOthers [] false) (values ks twoOthers) "base" m (places ks) [ones]

/-! ### The read through what was saved -/

/-- `r` holds the length of `es` and `s` the same reference, taken from `r`; then `r` is
bound to the length of `fs`. -/
private def saved : State setting :=
  start.applyAll (lengthOf "es" "base" "length" ++ [.declare "r" "r" "length" "r first", .read "again" "r" [],
    .declare "s" "s" "again" "s first"])
private def rebound : State setting :=
  saved.applyAll (lengthOf "fs" "base2" "length2" ++ [.write "r" [] (.value "length2") "r next"])

private def afterRead (st : State setting) (x : String) : State setting := st.applyAll [.read "held" x []]
private def dereference : Act setting := .readThrough "count" "held" []

private def readable (st : State setting) (a : ArrivalAt setting) (v : SValuation) (w : EntriesWord) : Bool :=
  st.WellFormed && dereference.formedIn st && NumberChecks.found st a v "held" [] w &&
    decide (a.store.get? w.place = some (.owned w.value)) &&
    ((st.tyOf (st.canon "held")).bind setting.referent).all (setting.typed w.value)

/-- The place of `length^`, which the state has no ordinary place for, gives its read:
the producer's evidence (`PlaceAt.Reads`) and the consumer (`number_place_read`)
together, with the number the store has. -/
theorem read_through (laws : StateLaws setting) {st : State setting} {a : ArrivalAt setting} {v : SValuation}
    {w : EntriesWord} (h : readable st a v w = true) :
    let q : PlaceAt := { root := none, path := [], through := some "held" }
    q.Reads st a v { place := w.place, keys := w.keys } ∧ (∀ t, t.entriesLength = true → t.capture ≠ .plain →
        throughPlace setting st v a.store "held" t [] = none) ∧
      ∃ last, ActsTaken setting st [dereference] a a (· = v) last ∧
        ∀ u, last u → contentIn (evalAll setting u (st.perform dereference)) ((st.perform dereference).canon "count") =
          some (.owned w.value) := by
  unfold readable at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨well, formed⟩, found⟩, got⟩, fits⟩ := h
  obtain ⟨kept, t, ver, number, found⟩ := NumberChecks.found_sound found
  have is : PlaceAt.IsNumber { root := none, path := [], through := some "held" } st a v w :=
    ⟨rfl, rfl, "held", rfl, t, ver, number, found⟩
  refine ⟨.inr ⟨w, rfl, rfl, is⟩, fun t number other => scalar_immutable number other, ?_⟩
  refine number_place_read laws (q := { root := none, path := [], through := some "held" }) (name := "count") well rfl
    formed got fun u eq _ => ?_
  cases eq
  refine ⟨w, rfl, rfl, is, fun ref through => ?_⟩
  cases through
  refine ⟨kept, fun ty refers => ?_⟩
  rw [refers] at fits
  exact fits

/-- The saved reference and its alias read the selection they were formed of. After
`r` is bound again, `s` still does, and `r` has the other set's word: the same place
where the counts are equal, with other key sets. -/
private def remembered (ks ls : Prelude.KeySet) : Bool :=
  let v := values ks ls
  let old := word ks ones
  let new := word ls twos
  let first := arrival ks ls [("r", old.held), ("s", old.held)]
  let next := arrival ks ls [("r", new.held), ("s", old.held)]
  readable (afterRead saved "r") first v old && readable (afterRead saved "s") first v old &&
    readable (afterRead rebound "r") next v new && readable (afterRead rebound "s") next v old &&
    !readable (afterRead rebound "r") next v old && !readable (afterRead rebound "s") next v new &&
    !readable (afterRead saved "r") first v new &&
    !readable (afterRead saved "r") { first with history := [] } v old

#guard sets.all fun ks => remembered ks twoOthers
#guard (word MapMeasures.twoKeys ones).place == (word twoOthers twos).place &&
  (word MapMeasures.twoKeys ones).held != (word twoOthers twos).held

/-- The reference before a binding holds it is a temporary of the statement. -/
private def temporary (ks : Prelude.KeySet) : Bool :=
  let st := start.applyAll (lengthOf "es" "base" "held")
  (st.holdersOf "held").isEmpty && readable st (arrival ks twoOthers []) (values ks twoOthers) (word ks ones)

#guard sets.all temporary

/-- `DescribeProof.TargetsNumbers` of the reference `held` with no step below it, decided:
none where it does not hold the number `w` or its target is plain. -/
private def numbered (st : State setting) (v : SValuation) (s : Store) (w : EntriesWord) : Option Bool := do
  guard (contentIn (evalAll setting v st) (st.canon "held") == some w.held && (ownedAt s w.map).any w.inMap)
  let t ← NumberChecks.target st v "held"
  guard (t.capture != .plain)
  let source := t.capture.source (st.canon "held")
  return (heldWithin setting st v t source &&
      (rangeAddress setting st v (st.rangeSource t.root source) t.capture.below).map Prod.fst == some w.place) ||
    (!t.writable && (t.capture.isRun || t.capture.isSaved || decide (t.projection = st.projectionOf t.root)) &&
      (st.rootVer t.root).any fun ver => NumberChecks.at_ st v s "held" t [] ver w)

/-- The state where no target says that it may be such a number. -/
private def unmarked (st : State setting) : State setting :=
  let bare := fun (t : RefTarget) => { t with entriesLength := false, lengths := false }
  { st with nodes := st.nodes.map fun n => match n.kind with
    | .val (.ref ts) => { n with kind := .val (.ref (ts.map bare)) }
    | _ => n }

/-- A saved and a temporary reference to the number meet it. Without the mark the reference
holds the same number and its target names it in neither way. -/
private def numbers (ks : Prelude.KeySet) : List (Option Bool) :=
  let v := values ks twoOthers
  let w := word ks ones
  let s := (arrival ks twoOthers [("r", w.held), ("s", w.held)]).store
  let temporary := start.applyAll (lengthOf "es" "base" "held")
  [numbered (afterRead saved "r") v s w, numbered temporary v s w, numbered (unmarked (afterRead saved "r")) v s w,
    numbered (unmarked temporary) v s w]

#guard sets.all fun ks => numbers ks == [some true, some true, some false, some false]

/-- No write goes through the reference to the number. One to an ordinary word is written. -/
private def writes : Bool × Bool :=
  let st := (afterRead saved "r").applyAll [.lit "k" (.int 64 false 7) (.owned Ty.u64), .declare "x" "x" "k" "x first",
    .form "word" "x" [] scalar none]
  ((Act.through "held" [] (.value "k") "written" : Act setting).formedIn st,
    (Act.through "word" [] (.value "k") "written" : Act setting).formedIn st)

#guard writes == (false, true)

end Taken
end EntriesBorrow
