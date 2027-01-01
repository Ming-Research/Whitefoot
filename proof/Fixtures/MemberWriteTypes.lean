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

/-- A binding that holds a value where the walk starts has no installation as
its source, so only an ordinary statement remains. -/
example {ms : Nat → Machine SourcePt} {j : Nat} {b : Access} {v : Held} {A B C D : Prop}
    (occupied : (ms j).store.root? b.place.root = some v)
    (source : (A ∧ B ∧ C ∧ (ms j).store.root? b.place.root = none) ∨ D) : D := by
  refine source.resolve_left ?_
  rintro ⟨_, _, _, empty⟩
  cases occupied.symm.trans empty

/-- Neither a root with no declared type nor a place with no type passes,
even if the reader relates every key to every place. -/
example {m : Machine SourcePt} {key : SitePlace} {q : Place} :
    ¬ PositionBasis (T := String) (fun _ _ => none) (fun _ => none) (fun _ _ _ => True) m key q := by
  rintro ⟨_, _, _, eq, _⟩
  cases eq

example {m : Machine SourcePt} {key : SitePlace} {q : Place} :
    ¬ PositionBasis (T := String) (fun _ _ => some "u64") (fun _ => none) (fun _ _ _ => True) m key q := by
  rintro ⟨_, _, _, _, ⟨_, eq⟩ | ⟨_, _, _, _, eq⟩⟩ <;> cases eq

/-- A missing parent of the place refuses the walk before any type is read. -/
example {rootTy : Machine SourcePt → Root → Option String} {typeOf : SitePlace → Option String}
    {listed : Machine SourcePt → SitePlace → Place → Prop} {m : Machine SourcePt} {key : SitePlace}
    {q : Place} {i : Nat} (inside : i < q.path.length)
    (missing : m.store.holds ⟨q.root, q.path.take i⟩ = false) :
    ¬ PositionBasis rootTy typeOf listed m key q := by
  rintro ⟨parents, _⟩
  exact Bool.false_ne_true (missing.symm.trans (parents i inside))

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

/-- A descriptor word stands at no other type than that of a word. -/
example {T : Type} {tc : TypeCells T} {t u : T} {v : Owned} {path : Path}
    (word : typeAtPath tc t v path = none) (other : u ≠ tc.word) : ¬ ConcretePath tc t v path (some u) := by
  rintro ⟨w, eq, part | ⟨same, _⟩⟩
  · cases word.symm.trans part
  · exact other ((Option.some.inj eq).trans same)

/-- A copy that holds a contribution when the member starts is a start of
the walk like any other occupied root. -/
example {rootTy : Machine SourcePt → Root → Option String} {typeOf : SitePlace → Option String}
    {listed : Machine SourcePt → SitePlace → Place → Prop} {m : Machine SourcePt} {key : SitePlace}
    {owner : ActId} {i : Nat} {v : Owned} (held : m.store.root? (copyPlace owner i).root = some (.owned v))
    (read : rootTy m (copyPlace owner i).root = some "u64") (type : typeOf key = some "u64") :
    m.store.holds (copyPlace owner i) = true ∧ PositionBasis rootTy typeOf listed m key (copyPlace owner i) := by
  refine ⟨?_, fun l lt => absurd lt (Nat.not_lt_zero l), rfl, "u64", read, .inl ⟨rfl, type⟩⟩
  show (m.store.root? (copyPlace owner i).root).isSome = true
  rw [held]
  rfl

example (r : Root) : RowKept.Protected ⟨r, [1]⟩ ⟨r, [0, 0]⟩ :=
  RowKept.protect (by simp [Place.covers])

example (r : Root) : ¬ RowKept.Protected ⟨r, [0]⟩ ⟨r, [0, 0]⟩ := by
  intro safe
  exact safe ⟨r, [0]⟩ (by simp [Place.covers]) (by simp) (ov_covers_refl _)

/-- Check that the reduced input can discharge the actual handle-view
boundary, with the same physical reading and type table. -/
example {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
    {J : Judges SitePlace} {view : LaunchReading SourcePt SitePlace T}
    {tc : TypeCells T} {typeOf : SitePlace → Option T} {outside : T → Prop}
    {rootTy : Machine SourcePt → Root → Option T} {declared : Machine SourcePt → Root → T → Prop}
    {external : Machine SourcePt → Root → Prop} {listed : Machine SourcePt → SitePlace → Place → Prop}
    {H : Machine SourcePt → Prop} (D : RedirectRows c env J view) (ends : AfterRaceFree c env H)
    (unordered : RowsNameTheirPlaces (P := SourcePt) c env.unordered)
    (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes tc typeOf outside rootTy external listed)
    (places : RowsNameTheirPlaces (P := SourcePt) c env)
    (counted : HandlesAreCounted (P := SourcePt) c env)
    (creations : WordOrigins.WordInputs c env J view.views tc)
    (tails : FirstFramesMakeNoTail c env view.views)
    (launchFacts : LaunchFactsHold c env J view) (own7 : SeparatesAsOwn7 c.code J view)
    (grounds : ∀ m g, LaunchingAt c env m g → LaunchGroundsAt J view m g)
    (spared : WritesSpareWords c env view)
    (localFacts : ∀ ms p, RunTo c env ms p → H (ms p) →
      ∀ before last, TraceCut (ms p) before last → MemberLocals prog c env r J view ms p ∧
        WriteSources c env view typeOf rootTy declared external listed ms p)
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
    (D.memberWritesTyped ends unordered live types places counted creations tails launchFacts own7 grounds spared localFacts)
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
