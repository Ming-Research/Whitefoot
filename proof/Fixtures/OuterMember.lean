import Fixtures.PrefixDescription
import Whitefoot.FormedRows
import Whitefoot.StateReadingProof
import Whitefoot.SafetyProof.LocalRows
import Whitefoot.WalkTests

/-!
# Members in order that use an outer reference variable [PAR-1]

`LocalRows.local_before` at the executions of one source program, from its
bytes. The run's two members use the reference variable `l` declared before
them: the call reads it in the caller's activation, and the `let` reads through
the copy its launch gave it. The first is what `OuterReads.member` is for: the
call's row takes a reference from a variable of another activation
(`takes_outside`), so the condition asked outside members does not hold of it.

The source's reading, acceptance and sites are proved, and what each step is
supplied with is decided over every execution (`nodes`): none has an object, so
no route is asked for.
-/

namespace OuterMember

open Kernel PrefixDescription Probe.ReaderConditions
open LocalRows FrozenBorrow FittingRows

/-! ## The program -/

def lines : List String := [
  "fn look(slot: &u64) -> result: unit pure {",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let x = 1_u64;",
  "  let l = &x;",
  "  look(slot: l);",
  "  let v = l^;",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

def bytes : Bytes := nats% linesBytes lines

def items : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes lines))

def tree : Tree := .node "program" (CTree.toTreeList items)

def source : Source := readSource tree

/-- The run of the call and the `let` after it. -/
def sites : List SourceSite := [{ fn := "main", first := [2], count := 2 }]

def code : SiteCode := ⟨{ source, params := listedParams }, sites⟩

def program : Started SiteCode := ⟨code, {}, EntryStart.formed_empty⟩

private theorem parses : ∃ toks, judgeRecord .source bytes = .derived tree toks := by
  have facts : LitFacts bytes items fnWords [0, 61, 226] fnRanges fnCut :=
    ⟨rfl, fnWords_own, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact ⟨_, literal_derives recognitionExact grammarUnambiguous facts⟩

private theorem derived : ∀ s ∈ sites, s ∈ sitesOf listedParams source := by decide +kernel

private theorem formed : SitesFormed code := formed_of (source := source) (sites := sites) derived

private theorem accepts : sourceRejections listedParams source firstCaseTyping = [] := by decide +kernel

private theorem once : firstCaseTyping.SettlesAsRows listedParams source := by
  intro pt k b h
  have h : some false = some b := h
  exact Option.some.inj h

private theorem names : SourceNames.Fns source := by
  intro f hf
  have all : source.fns.all namesPlain = true := by decide +kernel
  exact fnNames_of (List.all_eq_true.mp all f hf)

private theorem stays : MembersStayInRegion code := by
  intro s hs f found m hm
  have all : (sites.all fun s => (source.fn? s.fn).all fun f => s.solo.all fun m => !m.leaves f) = true := by
    decide +kernel
  have here := List.all_eq_true.mp all s hs
  have found : source.fn? s.fn = some f := found
  rw [found] at here
  have here : (s.solo.all fun m => !m.leaves f) = true := here
  simpa using List.all_eq_true.mp here m hm

/-! ## Its reading -/

abbrev reading : SourceStateParams firstCaseStateSetting := stateParamsOf listedParams source

private theorem listed_operation {c : Callee} {row : String} (h : listed c = .operation row) : c = .operation row := by
  cases c <;> simp only [listed, Callee.operation.injEq, reduceCtorEq] at h
  rw [h]

/-- The one operation a name resolves to is the host function's. -/
private theorem called_exit {src : Source} {path : List String} {row : String}
    (h : listedParams.callee src path = .operation row) : row = "std::process::exit_status" := by
  have h : firstCaseParams.callee src path = .operation row := listed_operation h
  unfold firstCaseParams at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · split at h <;> cases h
  · cases h
    rfl
  · cases h

private theorem resolves {call : Tree} {row : String} (h : resolveCall listedParams source call = .operation row) :
    row = "std::process::exit_status" := by
  unfold resolveCall at h
  split at h
  · exact called_exit h
  · cases h

private theorem facts : ReadingFacts source listedParams reading where
  names := by decide +kernel
  roots := by decide +kernel
  entries := by decide +kernel
  calls := by decide +kernel
  listed := fun _ hf _ entered _ => listsRuns_of_empty (src := source) (sp := reading) (by decide +kernel) hf entered
  literals := by decide +kernel
  rowKeys := by decide +kernel
  borrows := by decide +kernel
  returned := by decide +kernel
  nullary := by decide +kernel
  parts := by decide +kernel
  copied := by decide +kernel
  noHeader := by decide +kernel
  noLocal := by decide +kernel
  noSeparation := by decide +kernel
  noCarried := by decide +kernel
  arguments := by decide +kernel

private theorem typing : TypingFacts source listedParams reading firstTypeAt
    (fun f b => List.lookup b (firstCaseBindings listedParams source f)) firstRows where
  pages := PageTypes.none
  signatures := by decide +kernel
  expressions := by decide +kernel
  borrows := by decide +kernel
  passed := by decide +kernel
  rows := by decide +kernel
  objects := by decide +kernel
  noOther := by decide +kernel
  single := by decide +kernel

local instance : DecidableEq Ty := Ty.decEq

private theorem types : TypesRead source listedParams reading := by
  refine TypesRead.of_facts typing (fun _ => rfl) firstRows_typed (fun _ _ h o => firstCaseStateOf_handles h o)
    (fun _ h => litTy_unit h) ?_ ?_
  · intro ty h
    rw [litTy_word (z := 1) h]
    exact word_one
  · intro ty w z h hw applied
    rw [litTy_word (z := 1) h] at hw ⊢
    exact wordRow_typed rows_add Values.exact2_typed.1 (by decide +kernel) hw word_one
      (firstCase_applies (row := "+") (by decide +kernel) spelled_add applied)

private theorem placeFacts : PlaceFacts (σ := firstCaseStateSetting) source listedParams
    (fun f b => List.lookup b (firstCaseBindings listedParams source f)) (fun _ => true) where
  places := by decide +kernel
  noConstruction := by decide +kernel
  noParts := by decide +kernel
  single := by decide +kernel

private theorem places : PlacesRead source listedParams reading := by
  refine PlacesRead.of_facts placeFacts (fun _ => rfl)
    (fun f hf => gives_of_givesB (List.all_eq_true.mp typing.expressions f hf))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ h => ?_) (fun _ => ?_) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (noDescriptors (fun _ => rfl))
  · have h' : (none : Option Subscript) = some _ := h
    cases h'
  · refine ⟨fun _ => none, fun _ gone => ?_⟩
    change [] = gone.filterMap (fun _ => (none : Option (Place × (Owned → List ObjId))))
    induction gone with
    | nil => rfl
    | cons _ _ ih => exact ih

private theorem rowFacts : RowReadFacts source listedParams reading [] (source.fns.map (·.name)) where
  writes := by decide +kernel
  reads := by decide +kernel
  known := by decide +kernel
  placed := placed_of_plain (by decide +kernel)
  ranges := by decide +kernel
  operands := by decide +kernel
  calls := by decide +kernel

private theorem exit_formed : ((firstCaseDeclared source "std::process::exit_status").all fun d =>
    (d.sig "std::process::exit_status").formed) = true := by decide +kernel

private theorem rowsRead : RowsRead source listedParams reading := by
  refine RowsRead.of_facts rowFacts (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro name d hd hn
    have hd' : firstCaseDeclared source name = some d := hd
    unfold firstCaseDeclared at hd'
    by_cases h : (name == "std::process::exit_status") = true
    · rw [ite_eq_left h] at hd'
      cases hd'
      rfl
    · rw [ite_eq_right h, hn] at hd'
      exact absurd hd' (by simp)
  · intro call row d resolved hd
    cases resolves resolved
    have hd' : firstCaseDeclared source "std::process::exit_status" = some d := hd
    have formed := exit_formed
    rw [hd'] at formed
    refine ⟨by decide +kernel, formed, fun targs ws r operands h => ?_⟩
    cases hd'
    obtain ⟨a, rfl, ha⟩ := typedAs_one (σ := firstCaseStateSetting) (t := MT.owned (.int 8 false)) operands
    obtain ⟨z, rfl⟩ := mtTyped_int (bits := 8) (signed := false) ha
    cases targs with
    | nil =>
      have e : (Except.ok (exitStatusValue z) : Except String Owned) = .ok r := h
      cases e
      exact exitStatus_typed z
    | cons t ts => exact absurd h (table_exit (t :: ts) [.int 8 false z] r)

private theorem total (path : List String) (row : String) (hc : listedParams.callee source path = .operation row)
    (targs : List String) (ws : List Owned) (why : String) (h : listedParams.operation row targs ws = .error why) :
    stuckOwner why ≠ some .operations := by
  cases called_exit hc
  have h : firstCaseParams.operation "std::process::exit_status" targs ws = .error why := h
  unfold firstCaseParams at h
  dsimp only at h
  split at h <;> first | exact exitStatus_total h | cases h

/-- No function writes a contract, and each has the one result its entry names. -/
private theorem noContract : ∀ d ∈ source.decls, d.prod = "fn_decl" →
    (d.kids.find? (·.prod == "contract_block")).isNone = true ∧
      (readFn d).results = [((firstCaseResult source (readFn d).name).map Prod.fst).getD ""] := by
  decide +kernel

private theorem noHostName : ∀ f ∈ source.fns, f.name ≠ "std::process::exit_status" := by
  decide +kernel

private theorem called : ∀ d ∈ source.decls, d.prod = "fn_decl" →
    (firstCaseDeclared source (readFn d).name).isSome = true := by
  decide +kernel

theorem reads : StateReading source listedParams reading [] := by
  refine StateReading.of_facts (tree := tree) facts
    (noInstances (fun _ _ => rfl)) (noInstanceResults (fun _ _ => rfl)) ?_ firstCase_table (fun _ _ => rfl)
    (fun path row hc _ => total path row hc) ?_ ?_ firstCase_lengths ?_ ?_ types places rowsRead ?_ ?_ ?_
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => mtTyped_u64) (fun _ => mtTyped_inRange) rfl
    (fun _ _ _ _ => mtTyped_integer) (fun _ _ _ _ => rfl) StateProof.firstCaseCells rfl
  · obtain ⟨toks, h⟩ := parses
    exact ⟨_, _, toks, h⟩
  · refine ⟨MT.ownedTy?, ?_, firstCaseQueries, fun _ _ _ _ _ occ h => ⟨occ, occurrence_of_map h, .inl rfl⟩⟩
    intro t bits signed w ht hw
    cases ownedTy_some ht
    exact mtTyped_int hw
  · exact fun _ _ _ h => (not_always_of_map h).elim
  · intro d hd hp _
    obtain ⟨hn, hr⟩ := noContract d hd hp
    have hw : writtenContract d = some
        { params := (readFn d).params,
          result := ((firstCaseResult source (readFn d).name).map Prod.fst).getD "",
          requires := [], ensures := [] } := by
      unfold writtenContract
      rw [Option.isNone_iff_eq_none.mp hn]
      simp [hr]
    exact ⟨by unfold readContract; rw [hw]; rfl, by rw [hw]; rfl, called d hd hp⟩
  · intro f hf d sig hd he hp
    have hd' : firstCaseDeclared source f.name = some d := hd
    unfold firstCaseDeclared at hd'
    rw [ite_eq_right (by simpa using noHostName f hf)] at hd'
    split at hd'
    · rename_i g r t _ hres
      cases hd'
      cases he
      have hp' : g.params = f.params := hp
      show ({ params := g.params, result := r, requires := [], ensures := [] } : Contract) =
        { params := f.params, result := ((firstCaseResult source f.name).map Prod.fst).getD "",
          requires := [], ensures := [] }
      rw [hres, hp']
      rfl
    · exact absurd hd' (by simp)
  · intro f _ pt gone _ r hr
    obtain ⟨act, w, hp⟩ := released_place hr
    have hp : (Place.binding act r, w) ∈ ([] : List (Place × (Owned → List ObjId))) := hp
    cases hp
  · intro t u h
    obtain ⟨s, rfl, rfl⟩ := firstCaseRefOf_some h
    rfl
  · intro t u h w hw
    exact firstCaseStateOf_handle h hw

private theorem tame : CallProof.TamePlaces.HoldsTame (Machine.start program : Machine SourcePt) := by
  intro r h found q hq
  have all : ((Machine.start program : Machine SourcePt).store.roots.all fun x => x.2.places.isEmpty) = true := by
    decide +kernel
  have none_ := List.isEmpty_iff.mp (List.all_eq_true.mp all _ (mem_roots_of_root? found))
  rw [none_] at hq
  cases hq

theorem given : LocalRows.Program program firstCaseTyping reading [] where
  inputs := ⟨accepts, formed, listed_texts _, once⟩
  reads := reads
  releases :=
    ⟨(fun _ _ _ e he => by
        have he : e ∈ ([] : List (Place × (Owned → List ObjId))) := he
        cases he),
      fun _ _ _ rest left => by
        have left : (none : Option (List (Place × (Owned → List ObjId)))) = some rest := left
        cases left⟩
  names := names
  stays := stays
  entry := program.formed
  tame := tame

/-! ## Each row of its executions -/

/-- A row a strand is at: the strand, its frame, the row's records and its control. -/
abbrev RowHere := Strand SourcePt × Frame SourcePt × List RowEvent × Control SourcePt

def rowsOf (m : Machine SourcePt) : List RowHere :=
  m.strands.flatMap fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt program f.point f.act) m.store [] with
      | .ok _ evs ctl => [(st, f, evs, ctl)]
      | .stuck _ => []
    | _, _, _ => []

private theorem rowsOf_mem {z m : Machine SourcePt} {st : Strand SourcePt} {f : Frame SourcePt} {evs : List RowEvent}
    {ctl : Control SourcePt} (row : RowTaken program {} z m st f evs ctl) : (st, f, evs, ctl) ∈ rowsOf m := by
  refine List.mem_flatMap.mpr ⟨st, row.mem, ?_⟩
  obtain ⟨callers, frames⟩ := row.frames
  obtain ⟨store, ran⟩ := row.ran
  simp only [row.running, row.idle, frames, ran]
  exact List.mem_singleton.mpr rfl

private theorem of_rowsOf {m : Machine SourcePt} {x : RowHere} (h : x ∈ rowsOf m) :
    x.1 ∈ m.strands ∧ x.1.mode = .run ∧ x.1.pending = [] ∧ (∃ callers, x.1.frames = x.2.1 :: callers) ∧
      ∃ store, execRow x.1.reach (Code.rowAt program x.2.1.point x.2.1.act) m.store [] = .ok store x.2.2.1 x.2.2.2 := by
  obtain ⟨st, mem, h⟩ := List.mem_flatMap.mp h
  cases mode : st.mode with
  | run =>
    cases idle : st.pending with
    | nil =>
      cases frames : st.frames with
      | nil => simp [mode, idle, frames] at h
      | cons f callers =>
        cases ran : execRow st.reach (Code.rowAt program f.point f.act) m.store [] with
        | stuck why => simp [mode, idle, frames, ran] at h
        | ok store evs ctl =>
          simp only [mode, idle, frames, ran] at h
          obtain rfl := List.mem_singleton.mp h
          exact ⟨mem, mode, idle, ⟨callers, frames⟩, store, ran⟩
    | cons p ps => simp [mode, idle] at h
  | _ => simp [mode] at h

/-- Of a whole variable of another activation that holds a reference: whether the
row is a member's and the frame's own variable of that name holds the same. -/
def alike (m : Machine SourcePt) (f : Frame SourcePt) (p : Place) : Bool :=
  match p with
  | ⟨.binding a n, []⟩ => decide (a = f.act) || (m.store.root? (.binding a n)).all fun h =>
      decide (h.places = []) || (f.point.caller.isSome && decide (m.store.root? (.binding f.act n) = some h))
  | _ => true

def bindsHere (m : Machine SourcePt) (f : Frame SourcePt) : RowEvent → Bool
  | .refBind (.binding a _) ts b => decide (a = f.act) || (ts ++ b.places).all (localB [m.store] a [])
  | .refBind _ _ _ => false
  | .access _ _ => true

def ofFrozen : Root → Bool
  | .frozen _ => true
  | _ => false

def rowGood (m : Machine SourcePt) (x : RowHere) : Bool :=
  x.2.2.2.receivesValue {} m x.2.1.origin && ((match x.2.2.2 with | .atomicBegin _ _ _ => false | _ => true) &&
    (x.2.2.1.all (bindsHere m x.2.1) && ((RowEvent.accesses x.2.2.1).all (fun a => !ofFrozen a.place.root) &&
      ((RowEvent.accesses x.2.2.1).all (fun a => decide (a.kind = .write) || alike m x.2.1 a.place) &&
        x.2.1.point.refs.all fun e =>
          alike m x.2.1 (Place.binding (homeIn x.2.1.point.inside x.2.1.act e.1) e.1)))))

/-- A strand that waits neither at an atomic statement nor for the host. -/
def modePlain : Mode SourcePt → Bool
  | .atomic _ _ _ _ | .host _ _ _ _ _ => false
  | _ => true

def ofConstant : Root → Bool
  | .constant _ => true
  | _ => false

def node (m : Machine SourcePt) : Bool :=
  inOrder m && (m.strands.all (fun st => modePlain st.mode) &&
    (m.store.roots.all (fun x => !ofConstant x.1) && (rowsOf m).all (rowGood m)))

private theorem walked : walk program {} node (fun _ _ => ()) (fun _ _ => true) 60 () (Machine.start program) = true := by
  decide +kernel

private theorem nodes {m : Machine SourcePt} (reach : Reaches program {} (Machine.start program) m) :
    NoneTaken m ∧ (∀ st ∈ m.strands, (∀ o h seen next, st.mode ≠ .atomic o h seen next) ∧
        ∀ k d w next p, st.mode ≠ .host k d w next p) ∧
      (∀ n h, m.store.root? (.constant n) ≠ some h) ∧ ∀ x ∈ rowsOf m, rowGood m x = true := by
  obtain ⟨order, rest⟩ := Bool.and_eq_true_iff.mp (walk_reaches walked reach)
  obtain ⟨modes, rest⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨roots, rows⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨inOrder_iff.mp order, fun st mem => ⟨fun o h seen next mode => ?_, fun k d w next p mode => ?_⟩,
    fun n h found => ?_, List.all_eq_true.mp rows⟩
  · have ok : modePlain st.mode = true := List.all_eq_true.mp modes st mem
    rw [mode] at ok
    cases ok
  · have ok : modePlain st.mode = true := List.all_eq_true.mp modes st mem
    rw [mode] at ok
    cases ok
  · have ok : (!ofConstant (.constant n)) = true := List.all_eq_true.mp roots _ (mem_roots_of_root? found)
    cases ok

private theorem alike_spec {m : Machine SourcePt} {f : Frame SourcePt} {a : ActId} {n : String} {h : Held}
    (ok : alike m f ⟨.binding a n, []⟩ = true) (other : a ≠ f.act) (found : m.store.root? (.binding a n) = some h) :
    h.places = [] ∨ f.point.caller ≠ none ∧ m.store.root? (.binding f.act n) = some h := by
  simp only [alike, other, decide_false, Bool.false_or, found, Option.all_some, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at ok
  rcases ok with none_ | ⟨member, same⟩
  · exact .inl none_
  · exact .inr ⟨(fun no => by rw [no] at member; cases member), same⟩

/-- What `rowGood` decides, for a step of an execution. -/
private theorem row_good {z m : Machine SourcePt} {st : Strand SourcePt} {f : Frame SourcePt} {evs : List RowEvent}
    {ctl : Control SourcePt} (row : RowTaken program {} z m st f evs ctl) :
    ctl.receivesValue {} m f.origin = true ∧ (∀ o h next, ctl ≠ .atomicBegin o h next) ∧
      (∀ e ∈ evs, bindsHere m f e = true) ∧ (∀ a ∈ RowEvent.accesses evs, ∀ o, a.place.root ≠ .frozen o) ∧
      ∀ p, TakenAt f evs p → alike m f p = true := by
  have ok := (nodes row.taken.1).2.2.2 _ (rowsOf_mem row)
  obtain ⟨value, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨plain, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨binds, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨thawed, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨taken, refs⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨value, fun o h next is => ?_, List.all_eq_true.mp binds, fun a mem o root => ?_, fun p took => ?_⟩
  · subst is
    cases plain
  · have here : (!ofFrozen a.place.root) = true := List.all_eq_true.mp thawed a mem
    rw [root] at here
    cases here
  · rcases took with ⟨a, mem, rfl, kind⟩ | ⟨e, mem, rfl⟩
    · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp taken a mem) with write | ok
      · exact absurd (of_decide_eq_true write) kind
      · exact ok
    · exact List.all_eq_true.mp refs e mem

theorem supplies (z : Machine SourcePt) : LocalRows.Supplies program {} z where
  delivered :=
    { immediate := fun _ _ _ callers store _ _ taken mem mode idle frames ran =>
        (row_good ⟨taken, mem, mode, idle, ⟨callers, frames⟩, store, ran⟩).1
      waiting := fun _ _ st k dest writes next reach _ _ look mode =>
        absurd mode (((nodes reach).2.1 st (List.mem_of_find?_eq_some look)).2 k dest writes next none) }
  handed := by
    intro u st f evs ctl row r ts b mem
    have ok := (row_good row).2.2.1 _ mem
    cases r with
    | binding a n =>
      refine ⟨a, n, rfl, ?_⟩
      rcases Bool.or_eq_true_iff.mp ok with own | near
      · exact .inl (of_decide_eq_true own)
      · exact .inr (List.all_eq_true.mp near)
    | _ => cases ok
  constants := by
    intro u st f evs ctl row n p o root found
    obtain ⟨r, path⟩ := p
    obtain rfl : r = .constant n := root
    obtain ⟨v, held, _⟩ := rel_get?_owned found
    exact (nodes row.taken.1).2.2.1 n _ held
  shared := fun _ _ _ _ o h next row => ((row_good row).2.1 o h next rfl).elim
  rowRoutes := fun _ _ _ _ _ row _ _ _ _ _ a o _ _ _ mem _ root => absurd root ((row_good row).2.2.2.1 a mem o)
  testRoutes := by
    intro u st f reads test
    obtain ⟨x, h, seen, next, _, mode, _⟩ := test.evaluates
    exact absurd mode (((nodes test.taken.1).2.1 st test.mem).1 x h seen next)
  rowFrozen := fun _ _ _ _ _ row _ a _ split o root _ =>
    absurd root ((row_good row).2.2.2.1 a (by rw [split]; simp) o)
  testFrozen := fun _ st _ _ test o h seen next mode =>
    absurd mode (((nodes test.taken.1).2.1 st test.mem).1 o h seen next)
  outer :=
    { member := fun _ _ _ _ _ row _ _ _ _ took other found some_ =>
        (alike_spec ((row_good row).2.2.2.2 _ took) other found).elim (fun no => absurd no some_) (·.2)
      plain := fun _ _ _ _ _ row plain _ _ _ took other found =>
        (alike_spec ((row_good row).2.2.2.2 _ (Or.inl took)) other found).elim id fun member => absurd plain member.1
      test := fun _ st _ _ o h seen next _ _ on mem mode _ _ _ =>
        absurd mode (((nodes on.1).2.1 st mem).1 o h seen next) }

/-- **Each step of every execution of the program names only places its frame may
name**, those of the two members among them. -/
theorem stays_local {z : Machine SourcePt} (reach : Reaches program {} (Machine.start program) z) :
    RowsStayLocalIn program {} z :=
  LocalRows.local_before given (supplies z) (fun _ _ _ first _ _ => (nodes first).1) reach

/-! ## The member that reads outside its activation -/

private def readsOutside (m : Machine SourcePt) (x : RowHere) : Bool :=
  decide (x.1.id = []) && (x.2.1.point.caller.isSome && (RowEvent.accesses x.2.2.1).any fun a =>
    decide (a.kind ≠ .write) && match a.place with
      | ⟨.binding b n, []⟩ => decide (b ≠ x.2.1.act) && (m.store.root? (.binding b n)).any fun h => decide (h.places ≠ [])
      | _ => false)

/-- The call's row takes a reference from the caller's variable `l`: what is asked
outside members does not hold of it, and what is asked of a member does. -/
theorem takes_outside : ∃ z u st f evs ctl, RowTaken program {} z u st f evs ctl ∧ f.point.caller ≠ none ∧
    ¬ NoneOutside u f (RowReaches.Took evs) ∧ OuterAlike u f (TakenAt f evs) := by
  obtain ⟨u, z, reach, step, ok⟩ := edge_of (c := program) (env := {})
    (test := fun a _ => (rowsOf a).any (readsOutside a)) (by decide +kernel)
  obtain ⟨⟨st, f, evs, ctl⟩, mem, ok⟩ := List.any_eq_true.mp ok
  obtain ⟨entry, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨member, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a, accessed, ok⟩ := List.any_eq_true.mp ok
  obtain ⟨kind, ok⟩ := Bool.and_eq_true_iff.mp ok
  have entry : st.id = [] := of_decide_eq_true entry
  have member : f.point.caller ≠ none := fun no => by
    have member : f.point.caller.isSome = true := member
    rw [no] at member
    cases member
  obtain ⟨there, mode, idle, frames, ran⟩ := of_rowsOf mem
  have row : RowTaken program {} z u st f evs ctl :=
    ⟨⟨reach, z, by rw [entry]; exact step, .refl z⟩, there, mode, idle, frames, ran⟩
  refine ⟨z, u, st, f, evs, ctl, row, member, fun none_ => ?_, (supplies z).outer.member u st f evs ctl row member⟩
  split at ok
  · rename_i b n place
    obtain ⟨other, ok⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨h, found, some_⟩ := PrefixDescription.any_some ok
    exact of_decide_eq_true some_
      (none_ b n h ⟨a, accessed, place, of_decide_eq_true kind⟩ (of_decide_eq_true other) found)
  · cases ok

#print axioms stays_local
#print axioms takes_outside

end OuterMember
