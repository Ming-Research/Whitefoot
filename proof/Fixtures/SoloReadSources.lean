import Whitefoot.SoloReadSources
import Whitefoot.SoloHeader
import Whitefoot.SoloAgreement

/-! # A member reads the current header under its own activation. -/

namespace SoloReadSources
open Kernel CallProof

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {n j : Nat}
  {f : Frame SourcePt} {p q : SitePlace} {h : Ledger} {k l : Nat}

example (run : RunTo c env ms n) (lt : j < n)
    (a : SoloOffset.Visit c env (ms j) f k p h) (b : SoloOffset.Visit c env (ms j) f l q h)
    (first : a.first = ms (j+1)) (second : b.first = ms (j+1)) :
    ∃ (ka : MemberKey) (kb : MemberKey), ∃ sa sb es cs next es' cs' next', ka.index = k ∧ kb.index = l ∧
      MemberLaunch c env ms n j sa f es cs next a.strand ka ∧
      MemberLaunch c env ms n j sb f es' cs' next' b.strand kb := by
  obtain ⟨ka, sa, es, cs, next, i, _, left⟩ := a.indexed run lt first
  obtain ⟨kb, sb, es', cs', next', i', _, right⟩ := b.indexed run lt second
  exact ⟨ka, kb, sa, sb, es, cs, next, es', cs', next', i, i', left, right⟩

example (a : SoloOffset.Visit c env (ms j) f k p h) {i pos v : Nat}
    {loop : SPos} {holder : String} {root : SRoot}
    (inside : p.localHeader loop = true)
    (read : a.observed (h.atLaunch c.code.base.params c.code.base.source f) i
      (.header loop holder root pos) = some v)
    (absent : ∀ g, rowFrame? a.last (.strand a.strand) = some g →
      ∀ e, (a.ledger.atLaunch c.code.base.params c.code.base.source g).headers (a.strand, 0)
        (targetName loop holder) = some e → e.values[pos]?.join ≠ some v) : False := by
  obtain ⟨g, frame, e, lookup, _, got⟩ := a.local_header inside read
  exact absent g frame e lookup got

section Shared

variable {σ : StateSetting} {launch left right : State σ} {shared : Option (String × String)}
  {initial u v : SValuation}

/-- Joint numbering can compare stored contents before any merge is attempted. -/
example (a : SoloState.Agrees launch shared initial left u)
    (b : SoloState.Agrees launch shared initial right v)
    {x : String} (common : SitePair.shares (launch, shared) x = true) :
    contentIn (evalAll σ u left) x = contentIn (evalAll σ v right) x :=
  a.compare b common

example (b : Counted) :
    SitePair.shares (launch, some (b.value, b.ver)) b.value = false ∧
    SitePair.shares (launch, some (b.value, b.ver)) b.ver = false := by
  simp [SitePair.shares]

example (a : SoloState.Agrees launch shared initial left u)
    {j : String} (old : launch.namesJoin j = true) (different : initial.took j ≠ u.took j) : False :=
  different (a.choices j old)

end Shared

end SoloReadSources

namespace SoloReadSources
open Kernel CallProof

/-- The supplied history may end before the launch. Neither visit needs
to assume a transition at the next turn of that history. -/
example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {ss : Nat → StepSource} {j : Nat} {f : Frame SourcePt} {p q : SitePlace}
    {h : Ledger} {k l : Nat} (prior : SelectedPrefix c env ms ss j)
    (a : SoloOffset.Visit c env (ms j) f k p h) (b : SoloOffset.Visit c env (ms j) f l q h) :
    ∃ path choices, SelectedPrefix c env path choices (j+1) ∧
      (∀ i ≤ j, path i = ms i) ∧ (∀ i < j, choices i = ss i) ∧
      a.first = path (j+1) ∧ b.first = path (j+1) := by
  obtain ⟨path, choices, cut, old, taken, first, second, _⟩ := a.extend_pair prior b
  exact ⟨path, choices, cut, old, taken, first, second⟩

end SoloReadSources

namespace SoloReadSources
open Kernel CallProof MemberEntry

example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {permits : HostPermits} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
    {j : Nat} {f : Frame SourcePt} {p q : SitePlace} {h : Ledger} {k l : Nat}
    (w : Witness R) (accepted : R.Accepts src) (base : R.TrustedBase permits src env start)
    (prior : SelectedPrefix (R.started src start received) env ms ss j)
    (a : SoloOffset.Visit (R.started src start received) env (ms j) f k p h)
    (b : SoloOffset.Visit (R.started src start received) env (ms j) f l q h) :
    ∃ path choices, ∃ cut : SelectedPrefix (R.started src start received) env path choices (j+1),
      (∀ i ≤ j, path i = ms i) ∧ (∀ i < j, choices i = ss i) ∧
      a.first = path (j+1) ∧ b.first = path (j+1) ∧
      ∃ st es cs next ka kb,
        ∃ left : MemberLaunch (R.started src start received) env path (j+1) j st f es cs next a.strand ka,
        ∃ right : MemberLaunch (R.started src start received) env path (j+1) j st f es cs next b.strand kb,
        choices j = .strand st.id ∧
        ka.index = k ∧ kb.index = l ∧ MemberEntry.Entry a.first a.strand ka ∧ MemberEntry.Entry b.first b.strand kb ∧
        (LaunchInputs w src start received cut.run left → BirthValues w src start received cut.run left) ∧
        (LaunchInputs w src start received cut.run right → BirthValues w src start received cut.run right) :=
  a.paired prior b w accepted base

end SoloReadSources

/- A machine control for the source of the handoff. The outer group runs
in order on [], then its first frame launches the inner group. This tests
the ledger transition, without claiming source acceptance. -/
namespace SoloReadSources.OrderedOuter
open Kernel

inductive Rows where | outer

def point (i : Nat) : SourcePt := { fn := "probe", pos := [i] }

instance : Code Rows SourcePt where
  entry _ := point 0
  rowAt _ p _ := match p.pos with
    | [0] => .finish (.overlap [(point 1, []), (point 2, [])] [] (point 3))
    | [1] => .finish (.overlap [(point 4, []), (point 5, [])] [] (point 6))
    | _ => .finish (.ret [])

def env : Env := { overlap := fun origin _ => origin == [0] }
def start := Machine.start Rows.outer
def before := (stepBy Rows.outer env start []).getD start
def after := (stepBy Rows.outer env before []).getD before
def launcher : Frame SourcePt := { point := point 1, act := ([0], 0), origin := [0] }
def child : ActId := ([0, 0], 0)

theorem launch :
    stepBy Rows.outer env start [] = some before ∧
    stepBy Rows.outer env before [] = some after ∧
    rowFrame? before (.strand []) = some launcher ∧
    rowFrame? before (.strand launcher.act.1) = none ∧
    firstAmong (after.members.drop before.members.length) child = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem different (c : SiteCode) (w : RefFlow) (r : String) :
    (Ledger.stepIn c (fun _ => some w) before (.strand []) after {}).refs child r ≠
    (Ledger.stepIn c (fun _ => some w) before (.strand launcher.act.1) after {}).refs child r := by
  have fresh : child ∉ before.store.acts := by decide +kernel
  have live : after.ended = none := rfl
  simp only [Ledger.stepIn, live, launch.2.2.1, launch.2.2.2.1, fresh, ↓reduceIte,
    launch.2.2.2.2, Ledger.leave]
  simp

end SoloReadSources.OrderedOuter

namespace SoloReadSources.OrderedOuter
open Kernel

/-- The frame's origin is not the strand that runs it. -/
theorem runner : before.runner launcher = [] := rfl

example (c : SiteCode) (w : RefFlow) (L : Ledger) (holder key : String) (e : LastBound)
    (saved : (L.leave w launcher).headers launcher.act key = some e)
    (offset : e.values[0]? = some (some 7)) :
    let next := L.stepIn c (fun _ => some w) before (.strand (before.runner launcher)) after
    next.refs child holder = (L.leave w launcher).refs launcher.act holder ∧
      ((next.headers child key).bind fun record => record.values[0]?.join) = some 7 := by
  have fresh : child ∉ before.store.acts := by decide +kernel
  have live : after.ended = none := rfl
  dsimp only
  rw [runner]
  simp only [Ledger.stepIn, live, launch.2.2.1, fresh, ↓reduceIte, launch.2.2.2.2, saved, true_and]
  exact congrArg Option.join offset

end SoloReadSources.OrderedOuter

namespace SoloReadSources
open Kernel CallProof

example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {n j : Nat} {st f es cs next y k} (L : MemberLaunch c env ms n j st f es cs next y k)
    (h : Ledger) {w : RefFlow} (flow : flowOf c.code.base.params c.code.base.source f.point = some w) :
    let post := h.step c.code (ms j) (.strand st.id) (ms (j+1))
    post.refs (y, 0) = (h.leave w f).refs f.act ∧
      post.headers (y, 0) = (h.leave w f).headers f.act := by
  dsimp only
  rw [← L.handoff_eq h]
  exact L.inheritsLedger h flow

end SoloReadSources

namespace SoloReadSources
open Kernel CallProof

example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {ss : Nat → StepSource} {j : Nat} {st f es cs next ka kb p q h k l}
    (a : SoloOffset.Visit c env (ms j) f k p h) (b : SoloOffset.Visit c env (ms j) f l q h)
    (left : MemberLaunch c env ms (j+1) j st f es cs next a.strand ka)
    (right : MemberLaunch c env ms (j+1) j st f es cs next b.strand kb)
    (chosen : ss j = .strand st.id) (first : a.first = ms (j+1)) (second : b.first = ms (j+1))
    (records : Nat → Ledger) (before : h = records j)
    (extend : records (j+1) = (records j).step c.code
      (ms j) (ss j) (ms (j+1))) :
    OffsetsSeen c env a.strand p.fn p.offsets a.first (records (j+1)) a.last a.seen a.ledger ∧
    OffsetsSeen c env b.strand q.fn q.offsets b.first (records (j+1)) b.last b.seen b.ledger :=
  ⟨a.recorded_path left chosen first records before extend,
    b.recorded_path right chosen second records before extend⟩

end SoloReadSources

namespace SoloReadSources
open Kernel

/-- Reaching an already described loop again cannot replace a prior
header by the holder's current contents. -/
example {L : Ledger} {w : RefFlow} {f : Frame SourcePt} {key r : String}
    {loop : SPos} {rs : List String} {e : LastBound}
    (header : (w.reads.stepAt w.names (w.nodeAt f.point)).header = some (loop, rs))
    (holder : rs.find? (fun x => targetName loop x == key) = some r)
    (same : (L.now w.reads f.act r).target.loop = some loop)
    (prior : L.headers f.act key = some e)
    (different : L.now w.reads f.act r ≠ e) :
    (L.leave w f).headers f.act key ≠ some (L.now w.reads f.act r) := by
  rw [Ledger.header_repeat header holder same, prior]
  exact fun eq => different (Option.some.inj eq).symm

example {L : Ledger} {w : RefFlow} {f : Frame SourcePt} {key r : String}
    {loop : SPos} {rs : List String} {e : LastBound}
    (header : (w.reads.stepAt w.names (w.nodeAt f.point)).header = some (loop, rs))
    (holder : rs.find? (fun x => targetName loop x == key) = some r)
    (binding : L.refs f.act r = some e) (changed : e.target.loop ≠ some loop)
    (offset : e.values[0]? = some (some 9)) :
    ((L.leave w f).headers f.act key).bind (fun x => x.values[0]?.join) = some 9 := by
  rw [Ledger.header_rebound header holder binding changed]
  exact congrArg Option.join offset

end SoloReadSources

namespace SoloReadSources
open Kernel

/-- A nested group on the solo path runs on the member's strand. Its frames
have origins below the member's, never a sibling's. -/
example {c : Started SiteCode} {env : Env} {y : StrandId} {fn : String} {os : List SiteOffset}
    {start last : Machine SourcePt} {initial final : Ledger} {seen : List (Option Nat)}
    {f : Frame SourcePt} {o : StrandId} {i j : Nat} (born : OffsetsSeen.Born start (o ++ [i]))
    (path : OffsetsSeen c env (o ++ [i]) fn os start initial last seen final)
    (frame : rowFrame? last (.strand (o ++ [i])) = some f) (sibling : f.act.1 = o ++ [j]) : i = j := by
  have under := (path.born_at born).under frame
  rw [sibling] at under
  simpa using under.eq_of_length (by simp)

end SoloReadSources

namespace SoloReadSources
open Kernel

example {c : Started SiteCode} {env : Env} {y : StrandId} {fn : String} {os : List SiteOffset}
    {start last : Machine SourcePt} {initial final : Ledger} {seen : List (Option Nat)}
    {key : String} {e : LastBound} {i z : Nat}
    (born : OffsetsSeen.Born start y) (path : OffsetsSeen c env y fn os start initial last seen final)
    (lookup : final.headers (y, 0) key = some e) (value : e.values[i]?.join = some z)
    (missing : ∀ b : ActId, y <+: b.1 → initial.headers b key = none) :
    ∃ u prior l, OffsetsSeen c env y fn os start initial u prior l ∧
      ∃ f r, rowFrame? u (.strand y) = some f ∧ y <+: f.act.1 ∧ l.refs f.act r = some e := by
  rcases path.header_origin born (List.prefix_refl _) lookup value with ⟨b, under, inherited⟩ | fresh
  · rw [missing b under] at inherited
    cases inherited
  obtain ⟨u, prior, l, cut, f, w, loop, rs, r, frame, own, _, _, _, binding, _⟩ := fresh
  exact ⟨u, prior, l, cut, f, r, frame, own, binding⟩

end SoloReadSources

namespace SoloReadSources
open Kernel

/-- A binding that has no earlier saved number and no literal at the
requested position has to identify a concrete store read. -/
example {w : RefFlow} {L : Ledger} {f : Frame SourcePt} {st : Store}
    {r : String} {i z : Nat}
    (hit : (w.binds (w.nodeAt f.point) st f (L.now w.reads f.act) r).values[i]?.join = some z)
    (empty : ∀ x e, L.refs f.act x = some e → e.values[i]?.join ≠ some z)
    (noLiteral : ∀ t base q, w.reads.selection (w.nodeAt f.point).1 r t base = some q →
      q.offsets[i]? ≠ some (.lit z)) :
    ∃ root n, st.get? (memberBinding f root) = some (.owned (.int 64 false n)) ∧ n.toNat = z := by
  rcases w.binding_source hit with ⟨x, _, e, old, value⟩ | ⟨t, q, _, formed, _, lit | read⟩
  · exact False.elim (empty x e old value)
  · exact False.elim (noLiteral t _ q formed lit)
  · obtain ⟨root, _, n, _, stored, value⟩ := read
    exact ⟨root, n, stored, value⟩

end SoloReadSources

namespace SoloReadSources
open Kernel

example {c : Started SiteCode} {env : Env} {y : StrandId} {fn : String} {os : List SiteOffset}
    {start last : Machine SourcePt} {initial final : Ledger} {seen : List (Option Nat)}
    {r : String} {e : LastBound} {i z : Nat}
    (born : OffsetsSeen.Born start y) (path : OffsetsSeen c env y fn os start initial last seen final)
    (lookup : final.refs (y, 0) r = some e) (value : e.values[i]?.join = some z)
    (empty : ∀ (b : ActId) x old, y <+: b.1 → initial.refs b x = some old → old.values[i]?.join ≠ some z)
    (absent : ∀ u prior l, OffsetsSeen c env y fn os start initial u prior l →
      ∀ f, rowFrame? u (.strand y) = some f → ∀ w x,
        flowOf c.code.base.params c.code.base.source f.point = some w →
          ¬ w.EvaluatedOffset l f u.store x i z) : False := by
  rcases path.reference_origin born (List.prefix_refl _) lookup value with ⟨b, x, old, under, found, hit⟩ |
    ⟨u, prior, l, cut, f, w, x, frame, _, flow, made⟩
  · exact empty b x old under found hit
  · exact absent u prior l cut f frame w x flow made

end SoloReadSources

namespace SoloReadSources
open Kernel CallProof

/-- A number absent from both launch sources must have been evaluated
in the member. A merely matching number in another member is irrelevant. -/
example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {n j : Nat} {st f es cs next k p h key} (a : SoloOffset.Visit c env (ms j) f k p h)
    (L : MemberLaunch c env ms n j st f es cs next a.strand key)
    (first : a.first = ms (j+1))
    {launch : Ledger} {i v pos : Nat} {loop : SPos} {holder : String} {root : SRoot}
    (inside : p.localHeader loop = true)
    (read : a.observed launch i (.header loop holder root pos) = some v)
    (missing : (h.atLaunch c.code.base.params c.code.base.source f).headers f.act
      (targetName loop holder) = none)
    (absent : ∀ r e, h.refs f.act r = some e → e.values[pos]?.join ≠ some v) :
    ∃ u prior l, OffsetsSeen c env a.strand p.fn p.offsets a.first
      (h.handoff c.code (ms j) f a.first) u prior l ∧
      ∃ g w x, rowFrame? u (.strand a.strand) = some g ∧ a.strand <+: g.act.1 ∧
        flowOf c.code.base.params c.code.base.source g.point = some w ∧
        w.EvaluatedOffset l g u.store x pos v := by
  rcases a.header_number L first inside read with ⟨e, found, _⟩ | ⟨r, e, old, value⟩ | made
  · rw [missing] at found
    cases found
  · exact False.elim (absent r e old value)
  · exact made

end SoloReadSources

namespace SoloReadSources
open Kernel CallProof MemberEntry

/-- Only the prefix is assigned. The two visits must start at the ledger
of the selected transition, even if the old assignment had an arbitrary
value at its successor. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {permits : HostPermits} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
    {j : Nat} {f : Frame SourcePt} {p q : SitePlace} {k l : Nat}
    (w : Witness R) (accepted : R.Accepts src) (base : R.TrustedBase permits src env start)
    (prior : SelectedPrefix (R.started src start received) env ms ss j)
    (history : Machine SourcePt → Ledger)
    (a : SoloOffset.Visit (R.started src start received) env (ms j) f k p (history (ms j)))
    (b : SoloOffset.Visit (R.started src start received) env (ms j) f l q (history (ms j))) :
    let c := R.started src start received
    ∃ path choices, SelectedPrefix c env path choices (j+1) ∧
      (∀ i ≤ j, path i = ms i) ∧ (∀ i < j, choices i = ss i) ∧
      ∃ later : Machine SourcePt → Ledger,
        (∀ i ≤ j, later (path i) = history (ms i)) ∧
        later (path (j+1)) = (history (ms j)).step c.code
          (ms j) (choices j) (path (j+1)) ∧
        OffsetsSeen c env a.strand p.fn p.offsets a.first (later (path (j+1))) a.last a.seen a.ledger ∧
        OffsetsSeen c env b.strand q.fn q.offsets b.first (later (path (j+1))) b.last b.seen b.ledger := by
  obtain ⟨path, choices, cut, old, selected, first, second, st, es, cs, next, ka, kb, left,
    right, chosen, _, _, _, _, _, _⟩ := a.paired prior b w accepted base
  exact ⟨path, choices, cut, old, selected,
    SoloOffset.Visit.extend_records cut old history a b left right chosen first second⟩

end SoloReadSources

namespace SoloReadSources
open Kernel

/-- Compare the extended assignment with an independently replayed
ledger. Both consume the same selected steps through the launch. -/
example {c : Started SiteCode} {ms path : Nat → Machine SourcePt}
    {ss choices : Nat → StepSource} {j : Nat} {history later : Machine SourcePt → Ledger}
    (old : ∀ i ≤ j, path i = ms i) (selected : ∀ i < j, choices i = ss i)
    (initial : history (ms 0) = {})
    (prior : ∀ i < j, history (ms (i+1)) = (history (ms i)).step
      c.code (ms i) (ss i) (ms (i+1)))
    (kept : ∀ i ≤ j, later (path i) = history (ms i))
    (added : later (path (j+1)) = (history (ms j)).step c.code
      (ms j) (choices j) (path (j+1)))
    (records : Nat → Ledger) (zero : records 0 = {})
    (step : ∀ i < j+1, records (i+1) = (records i).step c.code
      (path i) (choices i) (path (i+1))) :
    ∀ i ≤ j+1, later (path i) = records i :=
  SoloOffset.Visit.records_agree (c := c) old selected initial prior kept added records zero step

end SoloReadSources

namespace SoloReadSources
open Kernel

/-- Even if both holders save z, rebinding r through x cannot retain
the old r as its source. -/
example {w : RefFlow} {n : FlowNode} {now : String → LastBound} {r x : String} {i z : Nat}
    {t : Formation} (different : x ≠ r) (forms : (w.reads.stepAt w.names n).forms.lookup r = some t)
    (through : t.base?.bind (through? w.reads.f n.1) = some x)
    (kept : (w.leaves n now x).values[i]?.join = some z)
    (same : (w.leaves n now r).values[i]?.join = some z) :
    w.Retains n now r i z x ∧ ¬ w.Retains n now r i z r := by
  simp [RefFlow.Retains, forms, through, different, kept, same]

example {c : Started SiteCode} {env : Env} {y : StrandId} {fn : String} {os : List SiteOffset}
    {start last : Machine SourcePt} {initial final : Ledger} {seen : List (Option Nat)}
    {r : String} {e : LastBound} {i z : Nat}
    (born : OffsetsSeen.Born start y) (path : OffsetsSeen c env y fn os start initial last seen final)
    (lookup : final.refs (y, 0) r = some e) (value : e.values[i]?.join = some z) :
    OffsetsSeen.ReferenceTrace c env y fn os start initial i z last final (y, 0) r e :=
  path.reference_trace born (List.prefix_refl _) lookup value

end SoloReadSources

namespace SoloReadSources
open Kernel CallProof

/-- The member must receive the original atomic opening even if the
launching variable has since been rebound. -/
example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {n j : Nat} {st f es cs next y k} (L : MemberLaunch c env ms n j st f es cs next y k)
    (h : Ledger) {w : RefFlow} (flow : flowOf c.code.base.params c.code.base.source f.point = some w)
    {r : String} {p : Place} (saved : (r, p) ∈ h.opened f.act) :
    (r, p) ∈ (h.step c.code (ms j) (.strand st.id)
      (ms (j+1))).opened (y, 0) := by
  rw [← L.handoff_eq h, L.inheritsOpened h flow]
  exact saved

/-- A state opening supplies no offset from a previous holder. -/
example (w : RefFlow) (n : FlowNode) (now : String → LastBound) (r x : String) (i z : Nat)
    (opened : (w.reads.stepAt w.names n).forms.lookup r = some .state) :
    ¬ w.Retains n now r i z x := by
  simp [RefFlow.Retains, opened, Formation.base?]

end SoloReadSources
