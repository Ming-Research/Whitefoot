import Whitefoot.CallProof.MemberWriteTypes
import Whitefoot.CallProof.WriteContributions
import Fixtures.SourceHandles

/-! # External writes of parallel members [PAR-1, PAR-4] -/

namespace MemberWriteTypes

open Kernel Kernel.CallProof

/-- An external program write cannot use an immutable root.
The only fact about decision cells needed here concerns this access. -/
example {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
    {ms : Nat → Machine SourcePt} {p t n : Nat} {y s : StrandId} {x : ActId} {a : Access}
    (R : RowPremises prog c r env ms p) (lt : t < p) (made : MadeAt ms t n s x a)
    (program : ¬ OwnRelease (ms t) s a) (from_ : BegunFrom c env ms p (y, 0) x)
    (external : ¬ OwnRoot y a.place.root)
    (origin : ∀ o, a.place.root = .word o → a.shared = true → OwnRoot y a.place.root)
    (writes : a.writes = true) :
    (∃ d name, a.place.root = .binding d name ∧ ¬ BegunFrom c env ms p (y, 0) d) ∨
      ∃ o, a.place.root = .state o := by
  rcases external_kind_of_origin R lt made program from_ external origin with ⟨_, read⟩ | mutable
  · cases writes.symm.trans read
  · exact mutable

/-- Both accesses are in the same step. Only the lower index is prior. -/
example : Precedes 3 1 3 2 ∧ ¬ Precedes 3 2 3 1 := by unfold Precedes; omega

example {ms : Nat → Machine SourcePt} {j p : Nat} {y : StrandId} {r : Root} {v : Held}
    (occupied : (ms j).store.root? r = some v) : ¬ DefinesAt ms j p y r := by
  intro defn
  cases occupied.symm.trans defn.1

example {m : Machine SourcePt} {key : String} {q : Place} :
    ¬ LaunchPlace (fun _ _ => none) (fun t : String => some t) (fun _ _ _ => True) m key q := by
  rintro ⟨_, _, eq, _⟩
  cases eq

private def tagged : TypeCells String :=
  { Probe.SourceHandles.handleCells with word := "word", variants := fun _ => [["u64"], ["shared"]] }

#guard typeAtPath tagged "choice" (.agg false 0 .nil) [0] == some "u64"
#guard typeAtPath tagged "choice" (.agg false 1 .nil) [0] == some "shared"

/-- A vacant leaf has a field type. Descending through that same
vacancy loses the parent, even if the reader also lost the type. -/
private def vacant : Owned := .agg false 0 (.vacant .nil)

example : ConcretePath tagged "choice" vacant [0] (some "u64") :=
  ⟨"u64", rfl, .inl rfl⟩

example : ¬ ConcretePath tagged "choice" vacant [0, 0] none := by
  rintro ⟨_, eq, _⟩
  cases eq

example : ¬ ConcretePath tagged "choice" vacant [0, 0] (some "u64") := by
  rintro ⟨u, eq, hit⟩
  obtain rfl := Option.some.inj eq
  rcases hit with part | ⟨word, _⟩
  · cases part
  · exact (by decide : ("u64" : String) ≠ "word") word

example : ¬ ConcretePath tagged "choice" (.agg false 1 (.vacant .nil)) [0] (some "u64") := by
  rintro ⟨u, eq, hit⟩
  obtain rfl := Option.some.inj eq
  rcases hit with part | ⟨word, _⟩
  · exact (by decide : ("shared" : String) ≠ "u64") (Option.some.inj part)
  · exact (by decide : ("u64" : String) ≠ "word") word

example (r : Root) : RowKept.Protected ⟨r, [1]⟩ ⟨r, [0, 0]⟩ :=
  RowKept.protect (by simp [Place.covers])

example (r : Root) : ¬ RowKept.Protected ⟨r, [0]⟩ ⟨r, [0, 0]⟩ := by
  intro safe
  exact safe ⟨r, [0]⟩ (by simp [Place.covers]) (by decide) (ov_covers_refl _)

/-- Check that the reduced input can discharge the actual handle-view
boundary, with the same physical reading and type table. -/
example {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
    {J : Judges Q} {view : LaunchReading SourcePt Q T}
    {tc : TypeCells T} {typeOf : Q → Option T} {outside : T → Prop}
    {rootTy : Machine SourcePt → Root → Option T} {declared : Machine SourcePt → Root → T → Prop}
    {external : Machine SourcePt → Root → Prop} {listed : Machine SourcePt → Q → Place → Prop}
    (D : RedirectRows c env J view)
    (unordered : RowsNameTheirPlaces (P := SourcePt) c env.unordered)
    (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes tc typeOf outside rootTy external listed)
    (places : RowsNameTheirPlaces (P := SourcePt) c env)
    (counted : HandlesAreCounted (P := SourcePt) c env)
    (tails : FirstFramesMakeNoTail c env view.views)
    (grounds : ∀ m g, LaunchingAt c env m g → LaunchGroundsAt J view m g)
    (spared : WritesSpareWords c env view)
    (localFacts : ∀ ms p, RunTo c env ms p → MemberRows c env J view (ms p) →
      ∀ before last, TraceCut (ms p) before last → MemberLocals prog c env r view ms p ∧
        LaunchDeclarations c env view rootTy typeOf listed ms p ∧ WriteSources c env r external ms p)
    (answers : AnswersFollowTypes J tc typeOf outside)
    (handles : HandlesLieAtHandleTypes c env tc rootTy)
    (formed : SitesFormed c.code) (read : ViewsHaveTheirMembers c.code J view.views)
    (cells : CellsStandForThemselves c env view.views (physical c view.views (launchDenotes view)))
    (positions : LaunchWordsApart c env J view.views (physical c view.views (launchDenotes view)))
    {m : Machine SourcePt} (reach : Reaches c env (Machine.start c) m) (free : ¬ Race m.trace) :
    let V := viewsAt c view.views m
    let den := denotesAt c env (physical c view.views (launchDenotes view)) m
    ViewsTellHandles c env J V den m ∧ LaunchValuesCovered c env J V den m :=
  siteCode_handleViews answers
    (D.memberWritesTyped unordered live types places counted tails grounds spared localFacts)
    handles D.permitted formed read cells positions reach free

/-- A write in the same list cannot turn a declaration into an
ordinary contribution. -/
example (ctx : MemberCtx) (p : SPos) (q : ResolvedPlace) :
    ¬ OrdinaryContribution ctx p { ctx.access p .write q with defines := true } := by
  intro source
  cases source.nondefining

example (ctx : MemberCtx) (p : SPos) (entry : Bool) (fn : String)
    (args : List (String × Tree)) (a : FootAccess SitePlace)
    (hit : a ∈ ctx.calleeRow p entry fn args) : a.defines = false :=
  (OrdinaryContribution.call ctx p entry fn args a hit).nondefining

end MemberWriteTypes
