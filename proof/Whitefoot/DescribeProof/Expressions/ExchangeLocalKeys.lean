module

public import Whitefoot.DescribeProof.ArrivalReads
public import Whitefoot.DescribeProof.Expressions.ExchangeOneType
public import Whitefoot.DescribeProof.Expressions.ExchangeHeld
public import Whitefoot.DescribeProof.Expressions.ExchangeSite
public import Whitefoot.DescribeProof.Expressions.ExchangeUnbound
public import Whitefoot.DescribeProof.Expressions.WaitingLookup
public import Whitefoot.OwnProofs.ConsumedNumbers
public import Whitefoot.OwnProofs.LocalKeySets

/-! # No reference depends on a number the second operand consumes [OP-11, PRE-1]

The index the walk of the second operand moves is a binding of a primitive
type (`ConsumedNumbers`). A reference the exchange can reach depends on no key
set in such a binding (`LocalKeySets`). -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof FormsProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- Each reference variable holds a run exactly where the table says so, before
each event of a row a strand runs. -/
theorem row_kinded (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (d : RowPart (Started SiteCode) SourcePt R.BodyTy) (run : d.R = (w.realized src env start received).run) :
    ReadsTyped.RowKinded d (w.types.runs d.fn) := by
  intro pre post e row u acc split path count
  have kinded := referencesKinded (R := w.realized src env start received) h.memberFree
    (fun m reach => (h.runsAt free reach).source) (h.ownership.attempts free) h.ownership.named
    (h.ownership.counted free) h.rows.references
  have running := d.running
  have point := d.point
  have body := d.body
  have atNode := d.nodeAtRow
  unfold RowPart.widths RowPart.context at count
  unfold RowPart.context at atNode
  rw [run] at running point body atNode path count ⊢
  obtain ⟨reach, live, look, idle, mode, rest, frames⟩ := Realized.run_running.mp running
  exact (kinded d.m d.strand d.st d.f rest d.fn d.j d.b reach live look idle frames point body).2 mode d.input d.node
    pre post e row u acc atNode split path count

/-- A key set a reference depends on, where the walk of the second operand
begins, lies in no binding whose number that walk consumes. -/
theorem exchange_local_keys (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (u : ExchangeSite R src m prior)
    {v : SValuation} (hv : u.mid v) (cv : CoversUnder (R.setting src) (u.st.applyAll u.as) u.b v)
    {r x : String} {pos key : Place} {g : Held} {n : Int} (loc : u.b.place r = some pos)
    (content : u.b.store.get? pos = some g) (mem : key ∈ g.selectors)
    (old : u.b.store.root? (.binding u.f.readAct x) = some (.owned (.int 64 false n)))
    (gone : u.endWalk.store.root? (.binding u.f.readAct x) = none) : key.root ≠ .binding u.f.readAct x := by
  intro same
  have ran := h.runsAt free (newest_reached so.execution)
  have act : u.f.readAct = u.f.act := Others.read_ready ran.toLandsAt u.ready
  have near : ExitFacts.accessible .machine u.f.act pos.root := by
    rcases u.located.edge.placed v hv cv r with read | ⟨_, o, state⟩
    · rw [← act]
      exact Arrivals.placed_within (Arrivals.stores_within ran.toLandsAt so.execution) u.s u.f (read.symm.trans loc)
    · obtain rfl : pos = { root := .state o, path := [] } := Option.some.inj (loc.symm.trans state)
      exact trivial
  rw [act] at same old gone
  obtain ⟨store, prefix_, kept, _⟩ := u.located.stands.stands
  obtain ⟨good, run⟩ := row_runs ran u.ready u.found
  obtain ⟨fn, j, body, node, input, point, bodyAt, nodeAt, state⟩ := RowPart.node_of good run
  let part := RowPart.ofPrefix good (h.tries free).attempts run point bodyAt nodeAt state prefix_
  obtain ⟨pre, post, l, r', ⟨I⟩, count, _⟩ := EventCut.exchange_boundary part
    (h.tries free).headers h.ownership.named h.ownership.states
    (fun a b more path => h.ownership.exchanges free _ _ _ _ _ _ _ _ _
      (Realized.run_running.mp run) point part.nodeAtRow a b more _ _ path) u.plain rfl
  obtain ⟨ts, targets⟩ := StateLanding.targets_of_selector mem
  have refers : g.targets.isNone = false := by rw [targets]; rfl
  have atEnd := (u.words h).stays pos.root g (OwnWriteHistory.holds_whole content refers).2
    (fun z eq => by rw [eq] at targets; cases targets)
  have atRow : part.store.root? pos.root = some g := kept.references _ _ atEnd refers
  rw [EventCut.reads_roots I EventCut.exchange_shape count EventCut.lead_reads] at atRow
  obtain ⟨T, decl, compound⟩ := LocalKeySets.held_standing I.S pos.root near g atRow key mem x same
  obtain ⟨⟨row₀, k, at₀, _⟩, walk⟩ := u.secondBegins
  obtain ⟨s₀, path₀, kept₀, _⟩ := at₀.stands
  have had : s₀.root? (.binding u.f.act x) = some (.owned (.int 64 false n)) ∨ s₀.root? (.binding u.f.act x) = none := by
    cases there : s₀.root? (.binding u.f.act x) with
    | none => exact .inr rfl
    | some held =>
      exact .inl (congrArg some (kept₀.leaves (Place.binding u.f.act x) held (.owned (.int 64 false n)) there old rfl))
  obtain ⟨fin, walk', passes⟩ := ends_atom (P := SourcePt) (r := u.strand.reach) (R.params src) (R.source src)
    u.f.readAct u.rd.names u.fuel u.right u.b.store
  obtain rfl := walk'.unique walk
  have passes : RowPrefix u.strand.reach _ u.b.store _ u.endWalk.store u.es' := passes fun _ => .outside ""
  have still := (prefix_unwritten passes
    ((unwritten_row.operands (R.params src) (R.source src) u.f.readAct u.rd.names u.fuel).1 _ _ (fun _ => .outside "")
      fun _ => trivial)).2
  rcases ConsumedNumbers.number_taken passes still old with stays | ⟨_, a, made, take, place⟩
  · rw [gone] at stays
    cases stays
  obtain ⟨T', decl', primitive⟩ := ConsumedNumbers.number_primitive part h.ownership.named
    (row_kinded h free part rfl) path₀ rfl still had made take place
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (decl.symm.trans decl'))
  exact absurd (compound.symm.trans primitive) Bool.false_ne_true

end Kernel.DescribeProof
