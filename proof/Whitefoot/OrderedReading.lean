module

public import Whitefoot.SiteLaunches
public import Whitefoot.LaunchViews

/-!
# The places of a member that runs in order (PAR-1, PAR-2)

`SiteValue` reads a member's offsets in the member's run alone from a launch that
took the site. Where the implementation leaves the site in order there is no such
run, so `siteReading` names no place there. `statementReading` reads such a
member along an execution that continues from the launch (`OrderedVisits`): by
steps of any strand, into members of sites taken inside it, and, where one of
those runs alone, on by its steps under `env.solo`. An offset has the number its
binding holds where the strand stands at the row that evaluates it, and the
places are selected in the launch's store as for a taken site.

At a site that is taken it is `siteReading` (`statement_taken`), which is all
that the judgment of a launch asks.
-/

@[expose] public section


namespace Kernel

section Visits

variable (c : Started SiteCode) (env : Env)

/-- The value of an offset that strand `s` evaluates at the first row of a
statement of member `y`'s own. -/
def orderedAt (y s : StrandId) (fn : String) (u : Machine SourcePt) : SiteOffset → Option Nat
  | .lit n => some n
  | .value r here =>
    (u.ownRow? y s).bind fun pt =>
      if pt.fn == fn && pt.pos == here && pt.phase == 0 then
        (rowFrame? u (.strand s)).bind fun g => countIn u.store g r
      else none
  | _ => none

/-- What was read last of each offset, a machine later. -/
def orderedSeen (y s : StrandId) (fn : String) (os : List SiteOffset) (u : Machine SourcePt)
    (seen : List (Option Nat)) : List (Option Nat) :=
  os.zipIdx.map fun (o, i) => (orderedAt y s fn u o).or (seen[i]?.join)

/-- The continuations of a launch in which member `y` runs in order, by the
strand that runs the member last: what each offset read last, and the ledger.
Where the flag is set that strand is of a taken member inside `y`, which runs
alone from its launch. -/
inductive OrderedVisits (y : StrandId) (fn : String) (os : List SiteOffset) (m₀ : Machine SourcePt) (L₀ : Ledger) :
    Bool → StrandId → Machine SourcePt → List (Option Nat) → Ledger → Prop
  | start (s : StrandId) : OrderedVisits y fn os m₀ L₀ false s m₀ (orderedSeen y s fn os m₀ []) L₀
  | step {s : StrandId} {src : StepSource} {u v : Machine SourcePt} {seen : List (Option Nat)} {L : Ledger} :
      OrderedVisits y fn os m₀ L₀ false s u seen L → stepAt c env u src = some v →
      OrderedVisits y fn os m₀ L₀ false s v (orderedSeen y s fn os v seen) (L.step c.code u src v)
  | enter {s z : StrandId} {u v : Machine SourcePt} {seen : List (Option Nat)} {L : Ledger} (alone : Bool) :
      OrderedVisits y fn os m₀ L₀ false s u seen L → stepBy c env u s = some v →
      (∃ key : MemberKey, (z, key) ∈ v.members ∧ (z, key) ∉ u.members ∧ key.taken = true) →
      OrderedVisits y fn os m₀ L₀ alone z v (orderedSeen y z fn os v seen) (L.step c.code u (.strand s) v)
  | stay {z : StrandId} {u v : Machine SourcePt} {seen : List (Option Nat)} {L : Ledger} :
      OrderedVisits y fn os m₀ L₀ true z u seen L → stepBy c env.solo u z = some v →
      OrderedVisits y fn os m₀ L₀ true z v (orderedSeen y z fn os v seen) (L.step c.code u (.strand z) v)

/-- The value of an offset where the strand stands at the access's statement: a
read offset's last, and of one of a loop's header inside the member, the ledger's
there. -/
def orderedOffset (prm : RowParams) (src : Source) (u : Machine SourcePt) (L : Ledger) (s : StrandId)
    (seen : List (Option Nat)) (i : Nat) (o : SiteOffset) : Option Nat :=
  if o.isRead then seen[i]?.join else do
    let g ← rowFrame? u (.strand s)
    launchOffset (L.atLaunch prm src g) g.act o

/-- The values the symbols of a place may have for member `k` of the site that
frame `f` of `m₀` launches and leaves in order. -/
def OrderedValue (m₀ : Machine SourcePt) (f : Frame SourcePt) (k : Nat) (q : SitePlace) (v : Valuation)
    (history : Machine SourcePt → Ledger := ledgerAt c env) : Prop :=
  (∀ i o, q.offsets[i]? = some o → q.localOffset o = false →
    launchOffset (launchLedger c env m₀ f history) f.act o = some (v (.at i))) ∧
  ∃ (y : StrandId) (alone : Bool) (s : StrandId) (u : Machine SourcePt) (seen : List (Option Nat)) (L : Ledger)
      (pt : SourcePt),
    OrderedVisits c env y q.fn q.offsets m₀ (history m₀) alone s u seen L ∧
      (y, ({ origin := f.origin, site := (m₀.counts f.origin).sites, index := k, taken := false } : MemberKey)) ∈
        u.members ∧
      u.ownRow? y s = some pt ∧ pt.fn = q.fn ∧ pt.pos = q.here ∧ pt.phase = 0 ∧
      ∀ i o, q.offsets[i]? = some o → q.localOffset o = true →
        orderedOffset c.code.base.params c.code.base.source u L s seen i o = some (v (.at i))

/-- The reading of each site's view at its launch, taken or left in order. -/
noncomputable def statementReading (history : Machine SourcePt → Ledger := ledgerAt c env) :
    LaunchReading SourcePt SitePlace String :=
  { siteReading c env history with
    value := fun m₀ f k q v =>
      if env.overlap f.origin (m₀.counts f.origin).sites = true then SiteValue c env m₀ f k q v history
      else OrderedValue c env m₀ f k q v history }

end Visits

section Reading

variable {c : Started SiteCode} {env : Env} {history : Machine SourcePt → Ledger} {m₀ u : Machine SourcePt}
  {f : Frame SourcePt} {y s : StrandId} {fn : String} {os : List SiteOffset} {L₀ L : Ledger}
  {seen : List (Option Nat)}

/-- Where the site is taken the reading is the one its launch is judged by. -/
theorem statement_taken (taken : env.overlap f.origin (m₀.counts f.origin).sites = true) :
    launchDenotes (statementReading c env history) m₀ f = launchDenotes (siteReading c env history) m₀ f := by
  have same : (statementReading c env history).value m₀ f = (siteReading c env history).value m₀ f := by
    funext k q v
    exact ite_eq_left taken
  have stands : (statementReading c env history).Stands m₀ f = (siteReading c env history).Stands m₀ f := by
    funext v l
    exact propext ⟨fun h => ⟨h.held, h.target⟩, fun h => ⟨h.held, h.target⟩⟩
  unfold launchDenotes
  rw [same, stands]
  rfl

/-- Where it is left in order the reading takes the values along an execution. -/
theorem statement_ordered (left : env.overlap f.origin (m₀.counts f.origin).sites = false) {k : Nat}
    {q : SitePlace} {v : Valuation} :
    (statementReading c env history).value m₀ f k q v ↔ OrderedValue c env m₀ f k q v history := by
  have no : ¬ env.overlap f.origin (m₀.counts f.origin).sites = true := by
    rw [left]
    exact Bool.false_ne_true
  exact iff_of_eq (ite_eq_right no)

namespace OrderedVisits

/-- Any execution from where a visit is continues it, by the same strand. -/
theorem along (path : OrderedVisits c env y fn os m₀ L₀ false s u seen L) {w : Machine SourcePt}
    (run : Reaches c env u w) : ∃ seen' L', OrderedVisits c env y fn os m₀ L₀ false s w seen' L' := by
  induction run generalizing seen L with
  | refl => exact ⟨_, _, path⟩
  | step _ _ _ _ edge _ ih => exact ih (path.step edge)

/-- An execution from the launch is a visit for each strand. -/
theorem of_reaches (s : StrandId) (run : Reaches c env m₀ u) :
    ∃ seen L, OrderedVisits c env y fn os m₀ L₀ false s u seen L :=
  (start s).along run

/-- An offset the strand evaluates where it stands is the last one read. -/
theorem read_here {alone : Bool} (path : OrderedVisits c env y fn os m₀ L₀ alone s u seen L) {i n : Nat} {o : SiteOffset}
    (hit : os[i]? = some o) (value : orderedAt y s fn u o = some n) : seen[i]?.join = some n := by
  have now : ∀ old, (orderedSeen y s fn os u old)[i]?.join = some n := by
    intro old
    simp [orderedSeen, List.getElem?_zipIdx, hit, value]
  cases path <;> exact now _

end OrderedVisits

end Reading

#print axioms statement_taken
#print axioms statement_ordered
#print axioms OrderedVisits.of_reaches
#print axioms OrderedVisits.read_here

end Kernel
