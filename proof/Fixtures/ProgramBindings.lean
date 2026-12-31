import Fixtures.ProgramCalls
import Fixtures.ProgramStates
import Whitefoot.ReadProgram.Bindings

/-!
# Bindings judged on the data read from a program (FN-4, REL-6)

Each program is read from its text alone. What a binding is refused for is
given with the line it is written at. The expected verdicts are those of the
conformance manifest, or are worked out by hand from the draft's rules.
-/

namespace Kernel.ReadProgram.Fixtures

open Kernel.Modules.Fixtures.Forms (demand)

/-- What a binding is refused for: the clause and its place in its list. -/
def faultText : SiteFault → String
  | .obligation (.holds k i _ _) => s!"{reprStr k} {i}"
  | .obligation (.routed i _ _) => s!"postcondition {i} on its route"
  | .obligation (.defined k i _) | .obligation (.scopedDefined k i _ _) => s!"a read of {reprStr k} {i}"
  | .obligation (.entails ..) => "a premise"
  | .unread what => "unread " ++ what
  | _ => "another fault"

def boundIn (src : SourceProgram) : BindingReading :=
  let b := builtOf given src
  let o := outerOf b
  bindingsOf b o (rowInputs b o (selectedOf b)) src

/-- Each refused binding, with the line it is written at. -/
def bindingRefusals (src : SourceProgram) : List (String × String) :=
  let sites := (bindingsWritten (builtOf given src) src).map (·.site)
  (boundIn src).rejections.map fun (at_, fault) =>
    (faultText fault, ((sites.find? (siteName · == at_)).map (lineAt src)).getD "nowhere")

/-- A program whose bindings are `count`, of which these are refused. -/
def binds (name : String) (src : SourceProgram) (count : Nat) (expected : List (String × String)) : IO Unit :=
  let n := (boundIn src).bound.length
  let got := bindingRefusals src
  demand (if n == count && got == expected && (typingRefusals src).isEmpty then [] else
    [s!"{name}: {n} bindings, {got}, not {count} and {expected}; chapter 6 refuses {typingRefusals src}\n"])

/-! ## Contracts [FN-4, REL-6] -/

/-- A function bound at an entry that nothing uses. -/
def entry (member actual : String) : SourceProgram := bundle
  ("interface Stage {\n  fn op" ++ member ++ ";\n}\n\nfn act" ++ actual ++
    " {\n  return n;\n}\n\nbinding Acting : Stage {\n  op = act;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")

/-- The same function bound at a raw argument of an application. -/
def raw (member actual : String) : SourceProgram := bundle
  ("fn act" ++ actual ++ " {\n  return n;\n}\n\nfn apply<fn op" ++ member ++
    ">() -> result: unit pure {\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  let x = apply::<fn act>();\n  return unit;\n}\n")

def wide : String := "(n: u64) -> r: u64 pure contract {\n  requires n <= 9_u64;\n  ensures r <= 9_u64;\n}"
def tight : String := "(n: u64) -> r: u64 pure contract {\n  requires n <= 5_u64;\n  ensures r <= 5_u64;\n}"
def loose : String := "(n: u64) -> r: u64 pure contract {\n  requires n <= 20_u64;\n  ensures r <= 5_u64;\n  ensures r <= 20_u64;\n}"

#eval binds "an entry of the same contract" (entry wide wide) 1 []
#eval binds "an entry that requires less and promises more" (entry wide loose) 1 []
#eval binds "an entry that requires more" (entry wide tight) 1 [("Kernel.PlaceKind.requirement 0", "op = act;")]
#eval binds "an entry that promises less" (entry tight wide) 1 [("Kernel.PlaceKind.postcondition 0", "op = act;")]
#eval binds "an argument of the same contract" (raw wide wide) 1 []
#eval binds "an argument that requires more" (raw wide tight) 1 [("Kernel.PlaceKind.requirement 0", "fn act>();")]
#eval binds "an argument that promises less" (raw tight wide) 1 [("Kernel.PlaceKind.postcondition 0", "fn act>();")]

/-! ## A formal passed on, and a binding nothing instantiates -/

/-- `middle` passes its own formal on to `inner`. The formal it passes is
judged by its own contract, whatever the call in `main` binds to it. -/
def passed (own next : String) : SourceProgram := bundle
  ("fn act" ++ tight ++ " {\n  return n;\n}\n\nfn inner<fn op" ++ next ++
    ">() -> result: unit pure {\n  return unit;\n}\n\nfn middle<fn op" ++ own ++
    ">() -> result: unit pure {\n  let x = inner::<fn op>();\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  let x = middle::<fn act>();\n  return unit;\n}\n")

def under (promise : String) : String := "(n: u64) -> r: u64 pure contract {\n  requires n <= 5_u64;\n  ensures r <= " ++ promise ++ "_u64;\n}"

#eval binds "a formal passed on under the same contract" (passed (under "7") (under "7")) 2 []
#eval binds "a formal that promises less than the next, though the function meets it" (passed (under "7") (under "5")) 2
  [("Kernel.PlaceKind.postcondition 0", "fn op>();")]
-- the gap of generic bodies without an instance (#2449)
#eval binds "a formal passed on by a function without an instance"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-a-parameter-passes-on-an-unbounded-read.wf")) 0 []

/-! ## Type invariants [REL-3] -/

def small : String := "struct Small {\n  n: u64;\n  invariant low(s): s.n <= 15_u64;\n}\n\n"

def usesSmall (formal actual more : String) : SourceProgram := bundle
  (small ++ more ++ "fn apply<fn op" ++ formal ++ ">() -> result: unit pure {\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  let x = apply::<fn " ++
    actual ++ ">();\n  return unit;\n}\n")

#eval binds "a function with a body gives its result's invariant"
  (usesSmall "() -> r: Small pure" "make" "fn make() -> r: Small pure {\n  return Small(n: 3_u64);\n}\n\n") 1 []

def lastOf : String := "(w: &Slots<Small, 4>) -> r: Small writes(w.last), writes(w.len) contract {\n  requires 1_u64 <= w^.len;\n}"

#eval binds "a window operation gives no invariant of the element it hands over"
  (usesSmall lastOf "take_back::<Slots<Small, 4>, Small>" "") 1
  [("Kernel.PlaceKind.typeInvariant 0", "fn take_back::<Slots<Small, 4>, Small>>();")]

def closing (promise : String) : String :=
  "(cell: Shared<Small>) -> r: Option<Small> pure waits contract {\n  ensures when Some(value: s): s.n " ++ promise ++ ";\n}"

#eval binds "a close gives the state's invariant" (usesSmall (closing "< 16_u64") "shared_close::<Small>" "") 1 []
#eval binds "a close gives no more than the state's invariant" (usesSmall (closing "<= 14_u64") "shared_close::<Small>" "") 1
  [("postcondition 0 on its route", "fn shared_close::<Small>>();")]

/-! ## The conformance cases

Each case is refused exactly where the manifest gives a rejection under REL-6. -/

/-- Whether a binding of a program is refused, all of them being read. -/
def verdict (name : String) (src : SourceProgram) (refusedThere : Bool) : IO Unit :=
  let r := boundIn src
  let got := bindingRefusals src
  let unread := got.any fun x => "unread".isPrefixOf x.1
  demand (if !r.bound.isEmpty && !unread && got.isEmpty != refusedThere then [] else
    [s!"{name}: {r.bound.length} bindings, {got}, which should be {if refusedThere then "refused" else "accepted"}\n"])

#eval verdict "fn4-neg-weaker-ensures-does-not-refine"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-weaker-ensures-does-not-refine.wf")) true
#eval verdict "fn4-neg-enum-different-variant-route"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-enum-different-variant-route.wf")) true
#eval verdict "fn4-neg-enum-missing-route-promise"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-enum-missing-route-promise.wf")) true
#eval verdict "fn4-pos-routed-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-routed-frame-binding.wf")) false
#eval verdict "fn4-pos-cross-parameter-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-cross-parameter-frame-binding.wf")) false
#eval verdict "fn4-neg-written-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-written-frame-binding.wf")) true
#eval verdict "fn4-neg-descendant-write-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-descendant-write-frame-binding.wf")) true
#eval verdict "fn4-neg-different-place-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-different-place-frame-binding.wf")) true
#eval verdict "fn4-pos-indexed-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-indexed-frame-binding.wf")) false
#eval verdict "fn4-pos-indexed-field-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-indexed-field-frame-binding.wf")) false
#eval verdict "fn4-neg-index-alias-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-index-alias-frame-binding.wf")) true
#eval verdict "fn4-pos-append-gives-the-sum-of-the-lengths"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-append-gives-the-sum-of-the-lengths.wf")) false
#eval verdict "fn4-neg-append-gives-one-more-than-the-sum"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-append-gives-one-more-than-the-sum.wf")) true
#eval verdict "fn4-neg-a-promise-reads-an-unbounded-element"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-a-promise-reads-an-unbounded-element.wf")) true
#eval verdict "fn4-pos-a-promise-reads-a-required-element"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-a-promise-reads-a-required-element.wf")) false
#eval verdict "fn4-pos-a-promise-reads-an-element-on-its-route"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-a-promise-reads-an-element-on-its-route.wf")) false
#eval verdict "fn4-neg-a-promise-without-that-requirement"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-a-promise-without-that-requirement.wf")) true
#eval verdict "fn4-pos-a-promise-under-the-members-requirement"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-a-promise-under-the-members-requirement.wf")) false
#eval verdict "fn4-pos-an-unwritten-struct-is-unchanged"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-an-unwritten-struct-is-unchanged.wf")) false
#eval verdict "fn4-neg-a-written-struct-is-not-unchanged"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-a-written-struct-is-not-unchanged.wf")) true
#eval verdict "fn4-pos-two-elements-of-one-argument"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-two-elements-of-one-argument.wf")) false
#eval verdict "fn4-pos-a-range-guarantee-bound-to-a-function-formal"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-a-range-guarantee-bound-to-a-function-formal.wf")) false
#eval verdict "fn4-neg-an-actual-guaranteeing-less-than-the-formal"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-an-actual-guaranteeing-less-than-the-formal.wf")) true
#eval verdict "fn4-neg-an-actual-requiring-more-than-the-formal"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-an-actual-requiring-more-than-the-formal.wf")) true

/-- PROBE -/
partial def showT : Term → String
  | .lit _ _ z => toString z
  | .name x => "‹" ++ x ++ "›"
  | .entry t => "entry(" ++ showT t ++ ")"
  | .field t f => showT t ++ "." ++ f
  | .payload t v f => showT t ++ "." ++ v ++ "." ++ f
  | .deref t => showT t ++ "^"
  | .index t i => showT t ++ "[" ++ showT i ++ "]"
  | .measure t m => showT t ++ "#" ++ m
  | .add a b => "(" ++ showT a ++ " + " ++ showT b ++ ")"
  | .sub a b => "(" ++ showT a ++ " - " ++ showT b ++ ")"
  | _ => "?"
def showR : Rel → String
  | .cmp op a b => s!"{showT a} {reprStr op} {showT b}"
  | .paired a b => s!"{showT a} paired {showT b}"
  | .isV t _ v => s!"{showT t} is {v}"
  | _ => "?"
def showA (e : Der.Affine) : String := s!"{e.const}+{e.coeffs}"
partial def showL : Der.Lit → String
  | .le e => showA e ++ "<=0"
  | .eq e => showA e ++ "=0"
  | .ne e => showA e ++ "!=0"
  | .band a b => "(" ++ showL a ++ " & " ++ showL b ++ ")"
  | _ => "?"
def showS : Stated → String
  | .rel r => showR r
  | .range _ => "range"

def probeState {σ : StateSetting} (st : State σ) (o : Obligation) (more : List Rel) : List String :=
  let clause := match o with
    | .holds _ _ s _ | .routed _ _ s => s
    | _ => .rel (.bare (.name "?"))
  let us := clause.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (ObligationProblem.entryVersion st) (some us)
  [s!"goal {showS clause} formed {st.WellFormed}",
   s!"names {st.names} roots {st.roots} formal {us.map fun u => (u.root, st.selectsFormal u.root)}",
   s!"mapped {(clause.checkedValues σ m []).map showS}",
   s!"nodes {t.nodes.map (·.name)}",
   s!"facts {t.facts.map fun f => showS f.stated}",
   s!"known {t.known.map fun k => (k.1, k.2.reads.length, k.2.writes.length, k.2.requirements.length, k.2.postconditions.length)}",
   match (clause.checkedValues σ m []).bind fun g => ObligationProblem.problemOf t (ObligationProblem.mappedTyped st t m us) [] false g [] (ObligationProblem.mappedMade m us) with
   | some p => s!"problem goal {match p.goal with | .rel l => showL l | _ => "clause"} facts {p.facts.map fun f => (f.1.map showL, showL f.2)} ranges {p.ranges} reads {p.reads.length} vers {p.vers.length} wf {decide p.WellFormed}"
   | none => "no problem"] ++
   more.map fun r => s!"derives {showR r}: {ObligationProblem.derives st (.holds .postcondition 0 (.rel r) none)}"

def probe (src : SourceProgram) (more : List Rel := []) : List String :=
  let r := boundIn src
  r.bound.flatMap fun
    | (_, none) => ["none"]
    | (_, some b) =>
      let st := stateAtEntry r.setting b.formal
      let (view, args) := callArgView b.called b.call
      (match (b.call.owed args).head? with
        | some o => "ENTRY" :: probeState view o []
        | none => ["no requirement"]) ++
      (match (b.owedAfter.reverse.find? fun o => !r.derives (exitState b.formal b.left (b.left.canon b.call.result) o) o) with
        | some o => "EXIT" :: probeState (exitState b.formal b.left (b.left.canon b.call.result) o) o more
        | none => [s!"nothing at the exit {st.nodes.length}"])

def say (name : String) (xs : List String) : IO Unit := demand [name ++ "\n" ++ "\n".intercalate xs ++ "\n"]

def plain (text : String) : SourceProgram :=
  bundle (small ++ text ++ "\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")
#eval say "P1" ((refused (plain "fn width(rows: &[Slots<u8, 8>], i: u64) -> result: u64 reads(rows) contract {\n  requires i < rows^.len;\n  ensures result <= rows^[i].len;\n} {\n  return 0_u64;\n}")).map toString)
#eval say "P2" ((refused (plain "fn last(w: &Slots<Small, 4>) -> result: Small writes(w.last), writes(w.len) contract {\n  requires 1_u64 <= w^.len;\n} {\n  let x = take_back(window: w);\n  return x;\n}")).map toString)
#eval say "P3" ((refused (plain "fn last(w: &Slots<Small, 4>) -> result: Small writes(w.last), writes(w.len) contract {\n  requires w^.len > 0_u64;\n} {\n  let x = take_back(window: w);\n  return x;\n}")).map toString)
#eval say "P4" ((refused (plain "fn join(to: &Slots<u64, 8>, from: &Slots<u64, 8>) -> result: unit writes(to), writes(from) contract {\n  requires from^.len <= to^.cap - to^.len;\n  ensures to^.len == entry(to)^.len + entry(from)^.len;\n} {\n  append(source: from, destination: to);\n  return unit;\n}")).map toString)
#eval say "P5" ((refused (plain "fn act(w: &Slots<u8, 4>) -> result: u64 reads(w) contract {\n  ensures result <= w^.len;\n} {\n  return 0_u64;\n}")).map toString)
#eval say "P6" ((refused (plain "fn act(n: u64) -> result: unit pure contract {\n  requires 1_u64 <= n;\n  ensures n > 0_u64;\n} {\n  return unit;\n}")).map toString)

/-- The entry of an ordinary function, and relations asked there. -/
def probeEntry (src : SourceProgram) (rs : List Rel) : List String :=
  let b := builtOf given src
  let o := outerOf b
  let I := chapterInput b o (rowInputs b o (selectedOf b))
  let toTy : MT → Option I.chapterSetting.Ty := some
  b.callables.filter (·.name.endsWith "act") |>.flatMap fun c =>
    match signatureOf b o I.chapterSetting toTy c with
    | none => ["no signature"]
    | some sig =>
      let st := stateAtEntry I.chapterSetting sig
      sig.params.map (fun (x, ty, isRef) =>
        let t := (I.chapterSetting.referent ty).getD ty
        s!"{x} {isRef} has {I.chapterSetting.hasMeasure t "len"} facts {(I.chapterSetting.measureFacts t "len" (.name "y") (.measure (.name "y") "len")).map showR} default {(defaultHeld I.chapterSetting t).isSome} referent-held {(ObligationProblem.heldReferent false st [⟨[], x, .deref (.name x), some false⟩] x false).isSome}") ++
      rs.flatMap fun r => s!"derives {showR r}: {ObligationProblem.derives st (.holds .requirement 0 (.rel r) none)} defined {r.reads.map fun t => ObligationProblem.derives st (.defined .requirement 0 t)}" :: probeState st (.holds .requirement 0 (.rel r) none) []

#eval say "E" (probeEntry (plain "fn act(w: &Slots<u8, 4>, n: u64) -> result: u64 reads(w) contract {\n  requires 1_u64 <= w^.len;\n} {\n  return 0_u64;\n}")
  (let l := Term.measure (.deref (.name "w")) "len"
   [.cmp .le (.lit 64 false 0) l, .cmp .le (.lit 64 false 1) l, .cmp .gt l (.lit 64 false 0), .cmp .le l l]))
#eval say "B-take_back" (probe (usesSmall lastOf "take_back::<Slots<Small, 4>, Small>" ""))
#eval say "B-required" (probe (processBundle (include_str "../../tests/conformance/cases/fn4-pos-a-promise-reads-a-required-element.wf"))
  [.cmp .ge (.measure (.index (.deref (.name "rows")) (.name "i")) "len") (.lit 64 false 0), .cmp .le (.name "result") (.lit 64 false 0),
   .cmp .ge (.measure (.deref (.name "rows")) "len") (.lit 64 false 1), .paired (.measure (.index (.deref (.name "rows")) (.name "i")) "len") (.measure (.index (.deref (.name "rows")) (.name "i")) "len")])
#eval say "B-field" (probe (processBundle (include_str "../../tests/conformance/cases/fn4-pos-indexed-field-frame-binding.wf")))
#eval say "B-append" (probe (processBundle (include_str "../../tests/conformance/cases/fn4-pos-append-gives-the-sum-of-the-lengths.wf")))

end Kernel.ReadProgram.Fixtures
