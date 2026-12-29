import Whitefoot.ReferencePrefixes
import Whitefoot.ReferenceRecords

/-! # From the ledger's actual names to the requests for storage

A name can be required before crossing a header, or on its far side.
The path of a request is computed, not supplied by the caller. In
particular, a receiver cannot ask for an easier alternative of its
variable's static list.
-/

namespace Kernel.ReferenceSelection

structure Name where
  frame : Frame SourcePt
  variableName : String
  crossed : Bool
  bases : List Place

def Name.view (d : Name) (c : SiteCode) (L : Ledger) : Ledger :=
  if d.crossed then L.atLaunch c.base.params c.base.source d.frame else L

def Name.request (d : Name) (c : SiteCode) (L : Ledger) : Option Request := do
  let w ← flowOf c.base.params c.base.source d.frame.point
  let here := d.view c L
  let q ← (here.now w.reads d.frame.act d.variableName).target.place
  let p ← capture here d.frame.act q
  return ⟨.binding (owner d.frame d.variableName) d.variableName, owner d.frame, p, d.bases⟩

abbrev Watch := M → Ledger → Name → Prop

def needsOf (c : SiteCode) (watch : Watch) (m : M) (L : Ledger) : Needs where
  binding d := ∃ name, watch m L name ∧ name.request c L = some d
  descriptor p := ∃ name, watch m L name ∧ p ∈ name.bases

/-- A launch only needs the names and bases in use there. Waiting
copies can be tracked under their own frames and with their own records. -/
structure LocalInputs (c : Started SiteCode) (env : Env) (watch : Watch) : Prop where
  entry : ∀ name, watch (Machine.start c) {} name →
    ∃ d, name.request c.code {} = some d ∧ Argument (Machine.start c).store d
  edge : ∀ {m n L s}, Followed c env m L → stepAt c env m s = some n →
    let after := L.step c.code m s n
    ∀ name, watch n after name →
      (∃ d, name.request c.code after = some d ∧
        Change m.store n.store (needsOf c.code watch m L).binding d) ∧
      ∀ p ∈ name.bases, Words m.store n.store (needsOf c.code watch m L) p
  reference : ∀ {m L}, Followed c env m L → ∀ {f}, LaunchingAt c env m f →
    ∀ {s}, c.code.siteAt f.point = some s → ∀ x ∈ c.code.outerReferences s,
      ∃ h y, m.store.root? (.binding (owner f x.1) x.1) = some h ∧ Holds h y
  includeName : ∀ {m L}, Followed c env m L → ∀ {f}, LaunchingAt c env m f →
    ∀ {s}, c.code.siteAt f.point = some s → ∀ x ∈ c.code.outerReferences s, none ∉ x.2 →
    ∀ {h ps}, (launchStore m f).root? (.binding f.act x.1) = some h →
    h.targets = some ps → Present (launchStore m f) ps → ∃ bases, watch m L ⟨f, x.1, true, bases⟩

variable {c : Started SiteCode} {env : Env} {m : M} {L : Ledger} {watch : Watch}

theorem LocalInputs.inputs (local_ : LocalInputs c env watch) :
    Inputs c env (needsOf c.code watch) where
  start := by
    constructor
    · rintro d ⟨name, seen, eq⟩
      obtain ⟨d', eq', arg⟩ := local_.entry name seen
      cases Option.some.inj (eq.symm.trans eq')
      exact arg
    · rintro p ⟨name, seen, mem⟩
      obtain ⟨d, eq, arg⟩ := local_.entry name seen
      have bases : d.bases = name.bases := by
        unfold Name.request at eq
        obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp rest
        cases last
        rfl
      rw [← bases] at mem
      cases arg
      cases mem
  step := by
    intro m n L s history step
    constructor
    · rintro d ⟨name, seen, eq⟩
      obtain ⟨d', eq', change⟩ := (local_.edge history step name seen).1
      cases Option.some.inj (eq.symm.trans eq')
      exact change
    · rintro p ⟨name, seen, mem⟩
      exact (local_.edge history step name seen).2 p mem

theorem LocalInputs.decoded (local_ : LocalInputs c env watch) (history : Followed c env m L)
    (name : Name) (seen : watch m L name) : ∃ d, name.request c.code L = some d := by
  cases history with
  | start =>
    obtain ⟨d, eq, _⟩ := local_.entry name seen
    exact ⟨d, eq⟩
  | step earlier step =>
    obtain ⟨d, eq, _⟩ := (local_.edge earlier step name seen).1
    exact ⟨d, eq⟩

theorem required_of_request {f : Frame SourcePt} {r : String} {bases : List Place} {w : RefFlow}
    {q : TargetPlace} {code : SiteCode} {d : Request}
    (seen : watch m L ⟨f, r, true, bases⟩)
    (decoded : Name.request ⟨f, r, true, bases⟩ code L = some d)
    (flow : flowOf code.base.params code.base.source f.point = some w)
    (actual : ((L.atLaunch code.base.params code.base.source f).now w.reads f.act r).target.place = some q) :
    Required (L.atLaunch code.base.params code.base.source f) f r q (needsOf code watch m L) := by
  have eq := decoded
  simp only [Name.request, Name.view, flow, Option.bind_eq_bind, Option.bind_some, actual, ↓reduceIte] at eq
  obtain ⟨p, got, last⟩ := Option.bind_eq_some_iff.mp eq
  cases last
  exact ⟨p, bases, got, ⟨_, seen, decoded⟩, fun _ hp => ⟨_, seen, hp⟩⟩

theorem LocalInputs.uses (local_ : LocalInputs c env watch) : Uses c env (needsOf c.code watch) where
  reference := local_.reference
  known := by
    intro m L history f launch s site x mem known h ps read targets present w flow q actual
    obtain ⟨bases, seen⟩ := local_.includeName history launch site x mem known read targets present
    obtain ⟨d, decoded⟩ := local_.decoded history _ seen
    exact required_of_request seen decoded flow actual

theorem LocalInputs.formed (local_ : LocalInputs c env watch) (listed : Listed c env) :
    SiteReferencesFormed c env :=
  siteReferencesFormed local_.inputs listed local_.uses

/-- Only listing can be taken from the last running prefix. The storage
induction still processes the ending edge, including its row writes. -/
theorem listedFromInputs
    (inputs : ∀ {u L}, Followed c env u L → u.ended = none → ∀ {f}, LaunchingAt c env u f →
      ∀ {s}, c.code.siteAt f.point = some s → ∀ x ∈ c.code.outerReferences s,
        f.point.Rooted ∧ ∀ w, flowOf c.code.base.params c.code.base.source f.point = some w →
          w.closed = true → (L.now w.reads f.act x.1).target ∈ w.at_ (w.nodeAt f.point) x.1) :
    Listed c env := by
  intro m L history f launch s site x mem
  obtain ⟨u, past, runs, there⟩ := history.launchPrefix launch
  obtain ⟨rooted, input⟩ := inputs past runs there site x mem
  exact Ledger.outerListed (g := f) site rooted mem input

theorem listedOfReader (base : SourceCodeK) (texts : ReaderTexts base.params base.source)
    {start : EntryStart} {received : start.Formed} :
    Listed ⟨siteCodeOf base, start, received⟩ env := by
  intro m L history f launch s site x mem
  exact launchBoundIsListed base texts history launch site mem

#print axioms listedFromInputs
#print axioms listedOfReader
#print axioms LocalInputs.formed

end Kernel.ReferenceSelection
