import Fixtures.ReadingLaws
import Fixtures.ProgramRows
import Fixtures.ProgramStates
import Whitefoot.StateReadingProof

namespace Kernel.ReadProgram.Probes
open Fixtures ReadingExample
def nested := small "let xs = array_filled::<u64, 2>(value: 1_u64);\n  let r = &xs[0_u64..2_u64];\n  let s = &r^[1_u64];"
def dispatch (field : String) := bundle ("enum Choice {\n  First(x: u64);\n  Last();\n}\n\nfn main() -> result: unit pure {\n  let c = Choice::First(x: 1_u64);\n  match c {\n    First(" ++ field ++ ": a) => {\n      return unit;\n    }\n    Last() => {\n      return unit;\n    }\n  }\n}\n")
def splitField (name : String) := bundle ("struct Cell {\n  x: u64;\n}\n\nfn main() -> result: unit pure {\n  let c = Cell(x: 1_u64);\n  let Cell(" ++ name ++ ": a) = move c;\n  return unit;\n}\n")
def spaced := Kernel.Modules.Fixtures.Forms.inputOf (.graph ["my dir"]) [["my dir"]]
  [((["my dir"],"modules.wfg"), "pkg: [];\n\nentry main = pkg::run;\n"),
   ((["my dir"],"module.wfm"),"public fn run() -> result: unit pure doc \"Runs.\";\n"),
   ((["my dir"],"main.wf"),"struct Foo {\n  value: u64;\n}\n\nfn run() -> result: unit pure {\n  let x = cvt::<Foo, u64>(1_u64);\n  return unit;\n}\n")]

def samples : List SourceProgram := [pair,times,echo,parts,failing "True()",failing "False()",many,wrapped "1_u64",nested,
  small "let x = cvt::<u8, u64>(255_u8);",small "let x = 256_u8;",wrapped "1_u8",
  small "let x = False(value: 1_u64);",small "let x = array_filled::<u64, 2>();",
  small "let x = 1_u64;\n  let y = propagate x;",small "let x = 1_u64;\n  let y = &x + &x;",
  small "let x = shared_new::<u64>(value: 1_u64);",small "let x = 18446744073709551615_u64;",segments,paged,dispatch "x",dispatch "y",splitField "x",splitField "y",
  small "let x = 1_u64;\n  let y = &x;\n  let z = &y;",
  small "let x = 1_u64;\n  let y = &x[0_u64..1_u64];",
  small "let x = array_filled::<u64, 2>(value: 1_u64, extra: 2_u64);",
  small "let x = cvt::<u8, u64>(1_u64);",
  small "let x = Ok<u64, Overflow>(value: 1_u8);",
  bundle "fn main() -> result: u64 pure {\n  return 1_u8;\n}\n",
  bundle "fn main() -> (a: u8, a: u64) pure {\n  return 1_u8, 2_u64;\n}\n",
  small "let x = 1_u8;\n  let x = 2_u64;",
  small "let x = 1_u64;\n  let y = x + 1_u8;",
  small "let x = 1_u64;\n  let y = &x;\n  let z = y^;",
  small "let x = 1_u64;\n  let z = x^;",spaced,
  bundle "fn walk(m: &ConcurrentHashMap<u8>, first: &KeySet) -> result: u64 reads(m), reads(first) {\n  let before = &m^[first^];\n  let length = &before^.len;\n  return length^;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n",
  small "let xs = array_filled::<u64, 2>(value: 1_u64);\n  let r = &xs[0_u64..2_u64];\n  let s = &r^[0_u64..1_u64];",
  small "let xs = array_filled::<u64, 2>(value: 1_u64);\n  let s = &xs[0_u64..2_u64][0_u64..1_u64];",
  small "let xs = array_filled::<u64, 2>(value: 1_u64);\n  let s = &xs[0_u64..2_u64][1_u64];",
  small "let xs = array_filled::<u64, 2>(value: 1_u64);\n  let s = &xs.len;",
  small "let y = 1_u64;\n  let r = &y;\n  let s = &r^;",
  small "let y = True();\n  let r = &y;\n  let s = &r^;",
  small "let x = 1_u8;\n  let s = &x;\n  let b = array_filled::<u64, 2>(value: s);"]

def val64 (n : Int) := Owned.int 64 false n
def fine {α} (r : Except String α) := match r with
  | .ok _ => false
  | .error why => (stuckOwner why).isSome && stuckOwner why != some StopOwner.contexts

def fitsList (σ : StateSetting) (ts : List σ.Ty) (ws : List Owned) : Bool :=
  ws.length == ts.length && (ws.zip ts).all fun (w,t) => σ.typed w t

theorem fitsList_typed {σ : StateSetting} {ts : List σ.Ty} {ws : List Owned}
    (test : fitsList σ ts ws = true) : TypedAs σ ts ws := by
  obtain ⟨size,each⟩ := Bool.and_eq_true_iff.mp test
  exact ⟨eq_of_beq size,fun pair mem => List.all_eq_true.mp each pair mem⟩

def probe (p : SourceProgram) : List String := Id.run do
  let b := builtOf given p
  let src := b.source
  let o := outerOf b
  let prm := rowInputs b o (selectedOf b)
  let I := chapterInput b o prm
  let σ := I.chapterSetting
  let sp := stateParams b o prm I
  let _ : DecidableEq I.chapterSetting.Ty := inferInstanceAs (DecidableEq MT)
  let page := fun (ty : MT) => match ty with
    | .owned base => if I.cells.pageSize base == 0 then none else
        (I.cells.elem base).map fun el => MT.owned (.run false el)
    | _ => none
  let mut bad := typingRefusals p
  if !(unreadData given p).isEmpty then bad := "unread" :: bad
  if (readParallel given p).toOption.all (!·.unread.isEmpty) then bad := "partial" :: bad
  if src.fns.isEmpty then bad := "empty" :: bad
  let t := MT.owned Ty.u64
  let max : Int := 18446744073709551615
  if !(σ.typed (val64 max) t && !σ.typed (val64 (max+1)) t && !σ.typed (val64 (-1)) t &&
    typedHeld σ (.owned (val64 2)) (σ.int 64 false) && (σ.measure t "len" (val64 1)).isNone &&
    (sp.refOf t).bind σ.referent == some t && (sp.litTy .unit).any (σ.typed .unit) &&
    (sp.litTy (val64 1)).any (σ.typed (val64 1)) && (σ.apply "+" [val64 1,val64 1]).any (σ.typed · t) &&
    (σ.apply "+" [val64 max,val64 1]).isNone && (prm.operation "+" [] [val64 1,val64 1]).toOption.isSome &&
    fine (prm.operation "cvt" ["?"] []) && fine (prm.operation "+" [] []) && fine (prm.outcome src .unit)) then
    bad := "scalar" :: bad
  if let .unresolved why := prm.callee src ["?","?"] then
    if !fine (α := Unit) (.error why) then bad := "callee" :: bad
  if let .operation row := prm.callee src ["+"] then
    if (sp.declared row).isSome then bad := "total" :: bad
  if let some .always := sp.rowReading {} "+" [] then bad := "always" :: bad
  if !(src.decls.all fun d => d.tokens.all (literalRead sp)) then bad := "literal" :: bad
  for f in src.fns do
    let root := fun x => ((bindingTypes src prm sp f).lookup x).join
    if !givesB (typeEquations prm sp src f root page) then bad := "expressions" :: bad
    if !fixesB (passedEquations prm sp src f) then bad := "passed" :: bad
    if f.results.length != 1 then
      if let some d := sp.declared f.name then
        let types := f.results.map (@fieldTyOf σ (some d.resultTy))
        let values := types.zipIdx.map fun (t,i) => match (show Option MT from t) with
          | some (.owned (.int bits signed)) => Owned.int bits signed (i+1)
          | _ => Owned.unit
        if let some ts := types.mapM id then
          if fitsList σ ts values && !σ.typed (packResults values) d.resultTy then bad := "packing" :: bad
        if !f.results.zipIdx.all (fun (r,k) => (σ.field d.resultTy r).map Prod.fst == some k) then bad := "list" :: bad
    for (pos,e) in typedExprs f do
      if !rowKeyRead prm src e then bad := "key" :: bad
      if !nullaryRead prm src e then bad := "nullary" :: bad
      if !borrowsPlain prm src e then bad := "plain" :: bad
      if !borrowRead prm src sp f (pos,e) then bad := "borrow" :: bad
      if !objectRead prm sp src f (pos,e) then bad := "object" :: bad
      if let some (target,as) := instanceOf? prm src f.name none e then
        if as.length != target.params.length then bad := "arity" :: bad
      if let some ty := sp.exprTy f pos e then
        if let some run := borrowedRun e then
          let el := (σ.referent ty).bind σ.element
          if el.isNone || el != (sp.exprTy f pos (placeExpr run.base)).bind σ.element then bad := "run" :: bad
        if let some (row,as) := rowApplied prm src e then
          let ws := as.map fun a => if operandTy sp f pos a == some (MT.owned (.int 8 false)) then Owned.int 8 false 1 else val64 1
          if (as.zip ws).all (fun (a,w) => (operandTy sp f pos a).any (σ.typed w)) then
            if let some w := σ.apply row ws then
              if !σ.typed w ty then bad := "row" :: bad
        if let [.node "call" ck] := e.kids then
          if let .construction tag fs := resolveCall prm src (.node "call" ck) then
            let v := calleeVariant ck
            let structureOK := (σ.variants ty).isNone && tag == 0 &&
              fs.zipIdx.all fun (g,k) => (σ.field ty g).map Prod.fst == some k
            let variantOK := (σ.variants ty).bind (indexIn v) == some tag &&
              fs.zipIdx.all fun (g,k) => (σ.field ty g).isNone && (σ.payloadField ty v g).map Prod.fst == some k
            if !(structureOK || variantOK) then bad := "fields" :: bad
        if let some (tag,as) := constructionOf prm src e then
          if σ.typed (.int 8 false 1) (MT.owned Ty.u8) &&
              as.all (fun a => operandTy sp f pos a == some (MT.owned Ty.u8)) &&
              !σ.typed (.agg false tag (Parts.ofList (as.map fun _ => some (.int 8 false 1)))) ty then bad := "byteConstruct" :: bad
          if as.all (fun a => operandTy sp f pos a == some t) &&
              !σ.typed (.agg false tag (Parts.ofList (as.map fun _ => some (val64 1)))) ty then bad := "construct" :: bad
        if let some _ := sp.stateOf ty then
          if σ.typed .unit ty then bad := "state" :: bad
    for (pos,s) in statementsOf f do
      if let some e := propagated? s.stmt then
        if let some ty := sp.exprTy f pos e then
          if (σ.variants ty).isNone then bad := "propagate" :: bad
          for (tag,y) in [(Prelude.okTag,val64 1),(Prelude.errTag,Owned.agg false 0 .nil)] do
            let w := Owned.agg false tag (.full y .nil)
            if σ.typed w ty then
              if let .error _ := prm.outcome src w then bad := "outcome" :: bad
              if tag == Prelude.errTag && (σ.variants ty).bind (indexIn "Err") == some tag &&
                  ((sp.declared f.name).bind fun d =>
                  (σ.variants d.resultTy).bind (indexIn "Err")) != some tag then bad := "failure" :: bad
      for a in armsOf s do
        if let some (tag,fs) := prm.arm src a then
          if let some e := ((valueForm? s.stmt).getD s.stmt).kids.find? (·.prod == "expr") then
            if let some ty := sp.exprTy f pos (dispatchedExpr e) then
              if let some n := firstLeaf? a.kids then
                if (σ.variants ty).bind (indexIn n.text) != some tag ||
                   !fs.zipIdx.all (fun (g,k) => (σ.payloadField ty n.text g).map Prod.fst == some k) then bad := "variant" :: bad
                if n.shape == .upper && !(armBinders a).all (fun x => fs.contains x.1) then bad := "arm" :: bad
      for a in ownNodes true ((s.tokens.length+1)*128) s do
        if (prm.measure src a).isSome && (prm.step src a).isSome then bad := "measure" :: bad
        if a.prod == "place" then
          if let some (x,h,_) := placeBase? f pos a then
            if (baseTy σ root x h).isNone then bad := "place" :: bad
      if let some p := s.stmt.kids.find? (·.prod == "place") then
        if let some ty := sp.exprTy f pos (placeExpr p) then
          if s.stmt.prod == "let_stmt" && hasNode s.stmt.kids "fieldbind_list" then
            if let .construction tag fields := prm.callee src (destructuredPath s.stmt) then
              if tag != 0 || !(fields.zipIdx.all fun (g,k) => (σ.field ty g).map Prod.fst == some k) then bad := "split" :: bad
              if !(fieldsBound s.stmt.kids).all (fun x => fields.contains x.1) then bad := "destructure" :: bad
  return bad.eraseDups
-- Keep typing failures and unsuccessful readings visible beside the
-- projections they exercise. Each position corresponds to one program.
-- What takes `Unit` here is computed only by the checks below. Every file that
-- imports this one would compute a plain value again as it loads.
def observations (_ : Unit) := samples.map probe
-- The length of a fixed array is a stored word [TYPE-12], so `&xs.len` is read.
#guard (observations ()).all (!·.contains "callee")
private def expectedObservations : List (List String) := [
  [], [], [], ["partial"], [], [], [], [], [], [],
  ["empty","partial","unread"], ["byteConstruct","TYPE-5"], ["nullary","partial"],
  ["arity","partial"], ["propagate","expressions","partial"],
  ["plain","expressions","partial","TYPE-5"], [], [], [], ["partial"], [],
  ["arm","expressions","partial","TYPE-5"], [], ["destructure","expressions","partial"],
  ["borrow"], ["expressions","partial"], ["arity","partial"], ["expressions","partial"],
  ["byteConstruct","TYPE-5"], ["passed"], ["list","packing","passed","TYPE-6"], ["TYPE-6"],
  ["expressions","partial"], [], ["place","expressions","partial","TYPE-7"],
  ["key","expressions","partial","unread"], [], [], [], [], [],
  [], [], ["passed","TYPE-5"]]

#eval Kernel.Modules.Fixtures.Forms.demand <| Id.run do
  let actual := observations ()
  if actual.length != expectedObservations.length then return ["reading probe count"]
  return (actual.zip expectedObservations).zipIdx.filterMap fun ((got, want), i) =>
    if got == want then none else some s!"sample {i} expected {reprStr want}, got {reprStr got}"

-- Choose the step of the actual segment borrow. Its subscript is absent,
-- but no offset in the nonempty value has an ordinary slot.
def segmentSlot (_ : Unit) : Bool := Id.run do
  let .ok r := readParallel given segments | return false
  let σ := r.input.chapterSetting
  let src := r.built.source
  let t := MT.owned (Ty.prelude "Segments" [Ty.u64])
  let w := L3.segmentsMake [2] (val64 7)
  return r.unread.isEmpty && σ.typed w t && σ.measure t "len" w != some 0 && (σ.slot t w 0).isNone &&
    src.fns.any fun f => (typedExprs f).any fun (pos,e) =>
      match e.kids with
      | [.node "atom" [.node "place" pk]] =>
        match placeBase? f pos (.node "place" pk) with
        | some (x,true,[step]) =>
          (r.params.entry f).any (fun sig => sig.params.any fun (y,ty,_) =>
            y == x && (show Option MT from σ.referent ty) == some t) &&
          !pageStep σ t step && step.kids.length > 2 && (r.code.base.params.subscript src step).isNone && !hasNode step.kids "range_tail"
        | _ => false
      | _ => false
#guard segmentSlot ()

end Kernel.ReadProgram.Probes

namespace Kernel.ReadProgram.Probes

-- The old empty-path message was unowned. The actual reader now
-- retains the path inside the owned scope diagnostic.
#guard stuckOwner " names nothing" == none
#guard [[],["?"],["?","?"],["a","b","c"]].all fun path =>
  match calleeAt [] (builtOf Fixtures.given ReadingExample.pair).source path with
  | .unresolved why => fine (α := Unit) (.error why)
  | _ => false

-- The ordinary let at phase zero is RowCall.bound. Check the actual
-- position, scope, statement and arguments before counting a mismatch.
def arityAtLet (p : SourceProgram) (i : Nat := 0) : Bool := Id.run do
  let b := builtOf Fixtures.given p
  let src := b.source
  let prm := rowInputs b (outerOf b) (selectedOf b)
  let some f := src.fn? "main" | return false
  let some pi := posInfo f [i] | return false
  let s := pi.stmt
  let some rhs := s.kids.find? (·.prod == "ordinary_let_rhs") | return false
  let some e := rhs.kids.find? (·.prod == "expr") | return false
  let some (t,as) := instanceOf? prm src "main" none e | return false
  return (listStage? prm src "main" s 0).isNone && (partMove? pi.scope s).isNone &&
    s.prod == "let_stmt" && (valueForm? s).isNone && as.length != t.params.length
#guard arityAtLet (small "let x = array_filled::<u64, 2>();")
#guard !arityAtLet (small "let x = array_filled::<u64, 2>(value: 1_u64);")

end Kernel.ReadProgram.Probes
