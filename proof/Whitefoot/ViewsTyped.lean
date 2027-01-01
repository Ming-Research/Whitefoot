module

public import Whitefoot.Forms
public import Whitefoot.OpJudgments
public import Whitefoot.Realizes
public import Whitefoot.Sharing
public import Whitefoot.Typing
public import Whitefoot.ViewsAgree

/-!
# What the earlier chapters' judgments read of a call

Chapter 7's premise that a program's events are typed (`callsTyped`) speaks of
its own types and places. The judgments that give it read the written call:
[GRAM-8] its arguments' names (`namesFailures`), [TYPE-5] each argument's mode
and type against its parameter's (`checkArgs`), [OP-12] an update's place
against its callee's result (`InPlace`) and [WAIT-3] a starting call
(`startingCall`). `CallsRead` says that each call of chapter 7's program is a
written one those judgments accept, of the types and places chapter 7 has.
`FormationsRead` says the same of each formation of a reference and each
selection through one, which [TYPE-8] and [OWN-13] type. The reading of a
program (#762) proves both. What is left of the premise, `otherEventsTyped`,
speaks of no call's signature and no reference variable's type.
-/

@[expose] public section


namespace Kernel

variable {T : Type}

/-! ## Types -/

/-- Whether a mode and type is the one chapter 7 declares a binding with, `ty`
giving chapter 7's type of each source type. -/
def MT.declares (ty : Ty → T) (m : MT) (t : T) (mode : BindMode) : Prop :=
  m.reads = true ∧
    match m, mode with
    | .owned u, .own | .ref (.one u), .ref => t = ty u
    | .ref (.run paged u), .ref => t = ty (.run paged u)
    | _, _ => False

variable [DecidableEq T]

/-- Whether a mode and type is the one of the argument chapter 7 has: a value,
its place, where it is a use of one with a type, of that type; or a reference
to a place of that type, a place that forms a range giving its element
type [REF-4]. -/
def MT.passes (ty : Ty → T) (tc : TypeCells T) (b : Body T) (m : MT) (a : Arg T) : Prop :=
  m.reads = true ∧
    match m, a with
    | .owned u, .own l => ∀ p sp t, l = .use p sp → b.placeTy tc p = some t → t = ty u
    | .ref (.one u), .ref p => p.formsRange = false ∧
      if p.formsEntries then ∃ t e, b.placeTy tc p = some t ∧ tc.keyed t = true ∧
        tc.elem t = some e ∧ tc.entryView (ty u) = some e ∧ tc.rangeElem? (ty u) = some e
      else b.placeTy tc p = some (ty u)
    | .ref (.run paged u), .ref p =>
      if p.formsRange then ∃ t, b.placeTy tc p = some t ∧ tc.elem t = some (ty u)
      else p.formsEntries = false ∧ b.placeTy tc p = some (ty (.run paged u))
    | _, _ => False

/-- The cells of the referent of a run reference [TYPE-8, REF-4]: its elements
are the run's, and it is no map entry. -/
structure RunCells (tc : TypeCells T) (ty : Ty → T) : Prop where
  element : ∀ paged u, tc.rangeElem? (ty (.run paged u)) = some (ty u)
  entry : ∀ paged u, tc.entryView (ty (.run paged u)) = none

/-! ## A written call -/

/-- Whether a written call of a function with parameters `names` passes
`count` arguments and [GRAM-8] accepts it. -/
def NamedCall (names : List String) (count : Nat) : Prop :=
  ∃ (ctx : Context) (kids : List Tree) (head : Tree),
    kids.find? (·.prod == "callee") = some head ∧
    ctx.declared (calleePath (head.tokens.length * 4 + 8) head) = some (.function names) ∧
    (callArgs kids).length = count ∧ namesFailures ctx (.node "call" kids) = []

/-- Whether arguments `args`, passed in body `b` to a function that declares
`params`, are those of a written call [GRAM-8] and [TYPE-5] accept. The
types are compared as [CONST-1] evaluates them. -/
def TypedCall (ty : Ty → T) (tc : TypeCells T) (b : Body T) (params : List (String × T × BindMode))
    (args : List (Arg T)) : Prop :=
  ∃ (cx : TCtx) (pt : Point) (formals : List (String × MT)) (row : List Modules.STok)
    (written : List (String × Modules.AtomW)) (s : TState),
    NamedCall (formals.map (·.1)) written.length ∧
    ((checkArgs cx pt formals row written).run s).2.staged = [] ∧
    formals.length = params.length ∧ written.length = args.length ∧
    (∀ (i : Nat) x p, formals[i]? = some x → params[i]? = some p →
      (x.2.subst [] [] []).declares ty p.2.1 p.2.2) ∧
    ∀ (i : Nat) w a, written[i]? = some w → args[i]? = some a →
      ∃ m, ((atomTy cx pt w.2).run {}).1 = some m ∧ (m.subst [] [] []).passes ty tc b a

/-- Whether a binding of a call's result has the mode and type its callee
declares of that result, `r`: a binder takes the pair of its initializer
[TYPE-5], and a result is a value [FN-1]. -/
def BoundResult (ty : Ty → T) (b : Body T) (d : String) (r : T) : Prop :=
  ∃ (m : MT) (t : T) (mode : BindMode), m.declares ty r .own ∧ b.decl? d = some (t, mode) ∧ m.declares ty t mode

/-- Whether a call's bindings take its callee's results: distinct names, one
for each result in order (`BoundResult`), of a binding statement or of a
destructuring one [FN-1, GRAM-8]. -/
def BoundResults (ty : Ty → T) (b : Body T) (ds : List String) (results : List T) : Prop :=
  ds.Nodup ∧ ds.length = results.length ∧
    ∀ (i : Nat) d r, ds[i]? = some d → results[i]? = some r → BoundResult ty b d r

/-- Whether a call that updates place `p` is one [OP-12] judges as an in-place
update: its callee, of result types `results`, has no failure exit. An
assignment takes one value, so the callee has one result [FN-1]. -/
def UpdatesInPlace (ty : Ty → T) (tc : TypeCells T) (b : Body T) (p : RPlace T) (results : List T) : Prop :=
  results.length = 1 ∧
    ∃ u : InPlace, u.noFailureExit = true ∧ b.placeTy tc p = some (ty u.ty) ∧ u.results.map ty = results

/-- Whether a starting call is one [WAIT-3] accepts, a whole statement where it
binds nothing. A callee with several results stands only in a destructuring
statement [FN-1], where no starting call does. -/
def StartsStrand (tc : TypeCells T) (dest : Option String) (results : List T) : Prop :=
  results.length ≤ 1 ∧ ∃ s : StartingCall, startingCall s = none ∧ (dest = none → s.place = .statement) ∧
    ∀ r ∈ results, s.resultDrops = tc.drop r

/-! ## The program -/

/-- Whether an event of body `b` that calls a function of the program is a
written call the judgments accept. -/
def Ev.readCall (ty : Ty → T) (tc : TypeCells T) (bodies : OwnProgram T) (b : Body T) (e : Ev T) : Prop :=
  ∀ f cb, e.callee? = some f → bodies[f]? = some cb →
    match e with
    | .call _ args _ ds _ =>
      TypedCall ty tc b cb.params args ∧ (ds ≠ [] → BoundResults ty b ds cb.results)
    | .update p _ args _ =>
      UpdatesInPlace ty tc b p cb.results ∧ ∃ sp, TypedCall ty tc b cb.params (.own (.use p sp) :: args)
    | .start _ args dest =>
      TypedCall ty tc b cb.params (args.map .own) ∧ (∀ d, dest = some d → ∃ r, cb.results = [r] ∧ BoundResult ty b d r) ∧
        StartsStrand tc dest cb.results
    | _ => True

/-- Each call of chapter 7's program is a written call [GRAM-8], [TYPE-5],
[OP-12] and [WAIT-3] accept (`Ev.readCall`), with one type of chapter 7 for
each source type. -/
def CallsRead (tc : TypeCells T) (bodies : OwnProgram T) : Prop :=
  ∃ ty : Ty → T, RunCells tc ty ∧
    ∀ b ∈ bodies, ∀ node ∈ b.nodes, ∀ e ∈ node.evs, e.readCall ty tc bodies b

/-! ## A written formation -/

/-- Whether reference variable `r` is bound to a borrow [TYPE-8] types, whose
place is chapter 7's `p`, and declared with the mode and type of a binding the
borrow agrees with: its initializer's own, or, for a rebinding, the variable's
[TYPE-5]. The types are compared as [CONST-1] evaluates them. -/
def BoundBorrow (ty : Ty → T) (tc : TypeCells T) (b : Body T) (r : String) (p : RPlace T) : Prop :=
  ∃ (cx : TCtx) (pt : Point) (w : Modules.PlaceW) (declared formed : MT) (t : T),
    ((atomTy cx pt (.borrow w)).run {}).1 = some formed ∧
      (declared.subst [] [] []).agrees (formed.subst [] [] []) = true ∧
      (formed.subst [] [] []).passes ty tc b (.ref p) ∧ b.decl? r = some (t, .ref) ∧
      (declared.subst [] [] []).declares ty t .ref

/-- Whether an arm for variant `v` binds `bs` by a selection through a reference
[OWN-13] of chapter 7's place `p`: the match's scrutinee selects by a type `u`
through a reference (`selection`), and each binder has the mode and type its
arm gives the payload field it names (`armMode`), the one chapter 7's cells
number as the event does. `matchTy_binds` (`ViewsProof/Formed.lean`) says that
every binder typing gives a match is of this form. -/
def BoundSelection (ty : Ty → T) (tc : TypeCells T) (b : Body T) (p : RPlace T) (v : Nat)
    (bs : List (String × Nat)) : Prop :=
  ∃ (cx : TCtx) (pt : Point) (e : Modules.ExprW) (u : Ty),
    ((exprTy cx pt e).run {}).1.bind (selection cx.inv e) = some (u, true) ∧ b.placeTy tc p = some (ty u) ∧
      ∀ x i, (x, i) ∈ bs → ∃ (variant field : String) (found : Ty × Bool × DeclId) (t : T),
        fieldOf cx.inv u field (some variant) = some found ∧
          ((tc.variants (ty u))[v]?).bind (·[i]?) = some (ty found.1) ∧ b.decl? x = some (t, .ref) ∧
          (armMode true (fieldMode cx.inv u field (some variant) found.1)).declares ty t .ref

/-- Whether an event of body `b` that forms a reference or selects through one
is written so that typing accepts it. -/
def Ev.readFormation (ty : Ty → T) (tc : TypeCells T) (b : Body T) : Ev T → Prop
  | .formRef r p => BoundBorrow ty tc b r p
  | .formRange r base lo hi =>
    ∃ t, b.placeTy tc base = some t ∧ BoundBorrow ty tc b r (base.extend [.range t lo hi])
  | .selectRef p v bs => BoundSelection ty tc b p v bs
  | _ => True

/-- Each formation of a reference and each selection through one of chapter 7's
program is a written one [TYPE-8] and [OWN-13] type (`Ev.readFormation`), with
one type of chapter 7 for each source type. -/
def FormationsRead (tc : TypeCells T) (bodies : OwnProgram T) : Prop :=
  ∃ ty : Ty → T, RunCells tc ty ∧ ∀ b ∈ bodies, ∀ node ∈ b.nodes, ∀ e ∈ node.evs, e.readFormation ty tc b

/-! ## What is left -/

/-- Whether a reference argument is a well formed path of body `b`, whatever
its callee declares: the part of `argsTyped` that speaks of no parameter. -/
def Arg.formed (tc : TypeCells T) (b : Body T) : Arg T → Bool
  | .ref p => argumentReferentTyped b p && stepsTyped tc b p && argumentMeasuresTyped tc b p && argumentLayoutTyped tc b p
  | .own _ => true

/-- The part of `evTyped` that no judgment of a call, a return, a formation or a
selection through a reference gives: the form of a call's reference arguments
and of an update's target; the types of the values a return gives; the roots
and steps of a formation's and a selection's place, and the form of the
selection's binders; and every other event. -/
def otherTyped (tc : TypeCells T) (bodies : OwnProgram T) (fn : Nat) (b : Body T) (e : Ev T) : Bool :=
  match e with
  | .call _ args .. => args.all (Arg.formed tc b)
  | .update p _ args _ => argumentLayoutTyped tc b p && args.all (Arg.formed tc b)
  | .ret ss _ => (ss.zip b.results).all fun (s, t) => srcTyped tc b t s
  | .start .. => true
  | .formRef _ p => slotRootTyped b p
  | .formRange _ base lo hi => (b.placeTy tc base).all fun t => stepsTyped tc b (base.extend [.range t lo hi])
  | .selectRef p _ bs => fieldBindersFormed bs && slotRootTyped b p
  | e => evTyped tc bodies fn b e

/-- What `callsTyped` says beyond the callees' signatures, the counts of the
returns and the types of reference variables: each event is `otherTyped`, and
each place it names has steps of its bases' types and takes a map's key from a
reference to bytes [OP-4]. Chapter 6's typing of the source gives it, which
#762 reads. -/
def otherEventsTyped (tc : TypeCells T) (bodies : OwnProgram T) : Bool :=
  (List.range bodies.length).all fun fn =>
    match bodies[fn]? with
    | some b => b.nodes.all fun node => node.evs.all fun e =>
        otherTyped tc bodies fn b e && e.places.all (stepsTyped tc b) && e.places.all (layoutTyped tc b) &&
          (e.places ++ e.guardPlaces).all (eventKeysTyped tc b e)
    | none => true

end Kernel
