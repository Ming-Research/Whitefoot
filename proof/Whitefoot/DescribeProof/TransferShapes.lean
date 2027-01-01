module

public import Whitefoot.DescribeProof.Forms.ReadPath
public import Whitefoot.ArgumentPaths
public import Whitefoot.DescribeProof.Runs
public import Whitefoot.DescribeProof.TransfersFormed
public import Whitefoot.DescribeProof.SourceEdgeShapes
public import Whitefoot.DescribeProof.Forms.Points
public import Whitefoot.DescribeProof.Formed.Order
public import Whitefoot.StateProof.NewNames

/-! # Retain source shapes when splitting edges at invariant and header points -/

@[expose] public section


namespace Kernel.StateProof
open DescribeProof.Formed SourceEdges

variable {σ : StateSetting}

/-- `P` holds of each act of a transfer. -/
def TransferActs (P : Act σ → Prop) : Into σ SPt → Prop
  | .entry _ => True
  | .step _ acts | .invariant _ acts .. | .header _ acts _ => ∀ act ∈ acts, P act
  | .join _ _ inputs => ∀ pair ∈ inputs, ∀ act ∈ pair.2, P act
  | .continuation _ before _ after => ∀ act ∈ before ++ after, P act

theorem TransferActs.mono {P Q : Act σ → Prop} (weaker : ∀ act, P act → Q act) {into : Into σ SPt}
    (h : TransferActs P into) : TransferActs Q into := by
  cases into with
  | entry => exact trivial
  | join => exact fun pair mem act there => weaker act (h pair mem act there)
  | _ => exact fun act mem => weaker act (h act mem)

def TransferShape : Into σ SPt → Prop := TransferActs EdgeShape

namespace SourceEdges

/-- What a header the source gives a loop, and its counted binder, are called. -/
theorem headerOf_named {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {q : SPos}
    {head : SourcePt} {edges : List (SymEdge σ)} {o : OpenHeader σ}
    (h : Kernel.headerOf prm sp src f q head edges = some o) : HeaderNamed o.info.name o.info.counted := by
  have at_ : Unlike s!"L{q}" := (pointed_position q).unlike.after "L"
  unfold Kernel.headerOf at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      exact ⟨at_, fun _ hb => by cases hb⟩
    · split at h
      · split at h
        · rename_i x _
          cases h
          refine ⟨at_, fun b hb => ?_⟩
          cases hb
          exact ⟨((at_.append " ").append x).append " value", (at_.append " ").append x⟩
        · cases h
      · cases h
  · cases h

/-- What the rounds give the headers keeps those names. -/
def SettledNamed (settled : List (SPt × HeaderInfo)) : Prop := ∀ x ∈ settled, HeaderNamed x.2.name x.2.counted

theorem header_named {settled : List (SPt × HeaderInfo)} (named : SettledNamed settled) {o : OpenHeader σ}
    (own : HeaderNamed o.info.name o.info.counted) (at_ : SPt) :
    HeaderNamed ((settled.lookup at_).getD (o.header fun _ _ _ => none)).name
      ((settled.lookup at_).getD (o.header fun _ _ _ => none)).counted := by
  cases found : settled.lookup at_ with
  | none => exact own
  | some i => exact named (at_, i) (DescribeProof.Formed.mem_of_lookup at_ i settled found)

/-- Every act of the table has the shape and the names an edge gives it. Where
the settled headers are named as the source names them, so are the joins, the
headers and the results of the calls. -/
def Table (named : Prop) (pts : List (SPt × Into σ SPt)) : Prop :=
  ∀ x ∈ pts, TransferActs Shaped x.2 ∧ (named → TransferNamed x.2)

variable {named : Prop}

theorem table_append {xs ys : List (SPt × Into σ SPt)} (a : Table named xs) (b : Table named ys) :
    Table named (xs ++ ys) := fun x hx => (List.mem_append.mp hx).elim (a x) (b x)

theorem table_cons {x : SPt × Into σ SPt} {xs} (head : TransferActs Shaped x.2 ∧ (named → TransferNamed x.2))
    (rest : Table named xs) : Table named (x :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | mem
  · exact head
  · exact rest y mem

theorem table_nil : Table (σ := σ) named [] := fun _ h => by cases h

/-- A transfer that gives no name of its own. -/
theorem unnamed {into : Into σ SPt} (acts : TransferActs Shaped into) (plain : TransferNamed into) :
    TransferActs Shaped into ∧ (named → TransferNamed into) := ⟨acts, fun _ => plain⟩

theorem chain (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
    Batch start.2 → Table named pts → Table named (passChain f inv base label start passed j pts).1 ∧
      Batch (passChain f inv base label start passed j pts).2.1.2
  | [], _, _, _, batch, table => ⟨table,batch⟩
  | .header _ :: _, _, _, _, batch, table => ⟨table,batch⟩
  | .invariant _ :: rest, _, _, _, batch, table => by
    rw [passChain]
    split
    · dsimp only
      rw [List.partition_eq_filter_filter]
      exact chain f inv base label rest _ _ _ (batch_filter batch)
        (table_append table (table_cons (unnamed (batch_filter batch) trivial) table_nil))
    · exact chain f inv base label rest _ _ _ batch table

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {settled : List (SPt × HeaderInfo)}

theorem on_chain {x : EdgeChain σ} (mem : x ∈ fnChains prm sp src f) :
    Table named x.2.1 ∧ Batch x.2.2.1.2 := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  obtain ⟨before,post⟩ := symEdges_shaped prm sp src f e.src e (live_at prm sp src f he).1
  unfold chainOf
  cases eq : e.call with
  | none => exact chain _ _ _ _ _ _ _ _ before table_nil
  | some c =>
    obtain ⟨after, result⟩ := post c eq
    dsimp only
    rw [List.partition_eq_filter_filter]
    exact chain _ _ _ _ _ _ _ _ (batch_filter after)
      (table_cons ⟨batch_append before (batch_filter after), fun _ => result⟩ table_nil)

theorem at_header {part : HeaderPart σ} {q : SPos} (h : fnHeaderPart prm sp src f settled q = some part) :
    Table (SettledNamed settled) part.1 ∧ ∀ x ∈ part.2.1.2, Batch x.2 := by
  unfold fnHeaderPart headerPartOf at h
  dsimp only at h
  split at h
  · rename_i e vs entering header0 rest found
    have base := (on_chain (named := True) (List.mem_of_find?_eq_some found)).2
    obtain ⟨_,opened,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    let H : SPt := {fn := f.name, pos := q, tag := "header"}
    obtain ⟨steps,last⟩ := chain (σ := σ) f (sp.localInvariant f) H "header" rest (H,[]) 0 [] batch_nil
      (table_nil (named := SettledNamed settled))
    refine ⟨table_cons ⟨base, fun named => header_named named (headerOf_named opened) H⟩
      (table_append steps (table_cons (unnamed last trivial) table_nil)),?_⟩
    intro x hx
    obtain ⟨⟨_,_,_,_⟩,mem,rfl⟩ := List.mem_map.mp hx
    exact (on_chain (named := True) (List.mem_filter.mp mem).1).2
  · cases h

theorem distinct_batch {x : EdgeChain σ} (mem : x ∈ fnDistinct prm sp src f) : Batch x.2.2.1.2 := by
  obtain ⟨e, he, _, rfl⟩ := distinct_origin prm sp src f mem
  exact (on_chain (named := True) (prm := prm) (sp := sp) (src := src) (f := f)
    (x := chainOf f (sp.localInvariant f) e) (List.mem_map.mpr ⟨e, he, rfl⟩)).2

theorem joined {x} (hx : x ∈ fnJoined prm sp src f) :
    TransferActs Shaped x.1.2 ∧ (named → TransferNamed x.1.2) := by
  obtain ⟨q,_,h⟩ := List.mem_filterMap.mp hx
  unfold joinedOf at h
  dsimp only at h
  split at h
  · cases h
  · rename_i e vs last hdr eq
    have mem : (e,vs,last,hdr) ∈ (fnDistinct prm sp src f).filter
        (fun (a,_,_,pass) => a.dst == q && pass.isNone) := by rw [eq]; exact List.mem_cons_self
    cases h
    exact unnamed (distinct_batch (List.mem_filter.mp mem).1) trivial
  · split at h
    · cases h
      refine ⟨?_, fun _ => ⟨(((pointed_position q.pos).unlike.after "J").append ".").append (toString q.phase),
        (((Worded.append ⟨'J', [], by decide, by decide⟩ (toString q.pos)).append ".").append (toString q.phase))⟩⟩
      intro pair hp
      obtain ⟨⟨_,_,_,_⟩,mem,rfl⟩ := List.mem_map.mp hp
      exact distinct_batch (List.mem_filter.mp mem).1
    · cases h

theorem ending {x} (hx : x ∈ (exitEdges prm sp src f).filterMap SymEdge.exitPoints) : Table named x.1 := by
  obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp hx
  have mem := (List.mem_filter.mp he).1
  rw [fnEdges_eq] at mem
  obtain ⟨here,_,_,_⟩ := edge_at prm sp src f (List.mem_filter.mp mem).1
  obtain ⟨before,post⟩ := symEdges_shaped prm sp src f _ e here
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  cases call : e.call with
  | none => exact table_cons (unnamed before trivial) table_nil
  | some c =>
    obtain ⟨after, result⟩ := post c call
    exact table_cons ⟨batch_append before batch_nil, fun _ => result⟩ (table_cons (unnamed after trivial) table_nil)

theorem built {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    Table (SettledNamed settled) (buildFn prm sp src f settled).table := by
  rw [buildFn_table _ _ _ _ _ entry]
  let E : SPt := {fn := f.name, pos := [], tag := "entry"}
  obtain ⟨first,last⟩ := chain (σ := σ) f (sp.localInvariant f) E "entry" (entryWith f).2
    (E,[]) 0 [] batch_nil (table_nil (named := SettledNamed settled))
  refine table_append (table_append (table_append (table_append
    (table_cons (unnamed trivial trivial) (table_append first (table_cons (unnamed last trivial) table_nil))) ?_) ?_) ?_) ?_
  · intro y hy
    have raw : ∀ e ∈ liveEdges prm sp src f,
        Table (SettledNamed settled) (chainOf f (sp.localInvariant f) e).2.1 :=
      fun e he => (on_chain (prm := prm) (sp := sp) (src := src) (f := f)
        (x := chainOf f (sp.localInvariant f) e) (List.mem_map.mpr ⟨e, he, rfl⟩)).1
    have staged : ∀ a ∈ fnReads prm sp src f, Batch (EdgeLayout.readInput (fnReads prm sp src f) a).2 := by
      intro a ha
      obtain ⟨e, he, _, _, _, row⟩ := read_origin prm sp src f ha
      exact (raw e he _ row).1
    rcases assigned_stage entry hy with ⟨e, he, row, _⟩ | ⟨a, ha, _, _, _, made, row⟩
    · exact raw e he _ row
    obtain ⟨_, _, direct | joined⟩ := stage_slot entry ha made
    · rw [direct] at row
      rw [List.mem_singleton.mp row]
      exact unnamed (staged a ha) trivial
    obtain ⟨p, _, _, _, _, shape, _, name, inputs⟩ := joined
    rw [shape] at row
    rcases List.mem_cons.mp row with eq | row
    · rw [eq]
      refine ⟨fun x hx => ?_, fun _ => ?_⟩
      · obtain ⟨b, hb, rfl⟩ := inputs x hx
        exact staged b hb
      · rw [name]
        exact ⟨(((pointed_position (p.phase :: p.pos)).unlike.after "I").append ".").append p.tag,
          ((Worded.append ⟨'I', [], by decide, by decide⟩ (toString (p.phase :: p.pos))).append ".").append p.tag⟩
    · rw [List.mem_singleton.mp row]
      exact unnamed batch_nil trivial
  · intro y hy
    obtain ⟨part,mem,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,h⟩ := List.mem_filterMap.mp mem
    exact (at_header h).1 y hy
  · intro y hy
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hy
    exact joined mem
  · intro y hy
    obtain ⟨x,mem,hy⟩ := List.mem_flatMap.mp hy
    exact ending mem y hy

end SourceEdges

theorem source_transfer_shape (R : Reader) (src : SourceProgram) (reads : R.Reads src) (q : SPt) :
    TransferShape (SymCode.into (R.symbolic src) q) := by
  change TransferShape (((R.symbolic src).table.find? (·.1 == q)).map (·.2) |>.getD (.step q []))
  cases found : (R.symbolic src).table.find? (·.1 == q) with
  | none => exact fun _ h => by cases h
  | some x =>
    have mem := List.mem_of_find?_eq_some found
    rw [symbolic_table] at mem
    obtain ⟨f,hf,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,table,_,_⟩ := part_nexts R src f
    rw [table] at mem
    obtain ⟨_,entry,_⟩ := reads.entry f hf
    exact (built entry x mem).1.mono fun _ => Shaped.edge

theorem source_call_and_next (R : Reader) (src : SourceProgram) (reads : R.Reads src) (q : SPt) :
    (∀ pair ∈ SymCode.nextInputs (R.symbolic src) q, ∀ act ∈ pair.2, EdgeShape act) ∧
      ∀ p before info after, SymCode.into (R.symbolic src) q = .continuation p before info after →
        ∀ act ∈ before ++ after, EdgeShape act := by
  constructor
  · change ∀ pair ∈ ((R.symbolic src).nexts.lookup q).getD [], ∀ act ∈ pair.2, EdgeShape act
    cases found : (R.symbolic src).nexts.lookup q with
    | none => exact fun _ h => by cases h
    | some xs =>
      have mem := DescribeProof.Formed.mem_of_lookup q xs _ found
      rw [symbolic_nexts] at mem
      obtain ⟨f,hf,mem⟩ := List.mem_flatMap.mp mem
      obtain ⟨_,_,_,nexts⟩ := part_nexts R src f
      obtain ⟨_,entry,_⟩ := reads.entry f hf
      rw [nexts,buildFn_nexts _ _ _ _ _ entry] at mem
      obtain ⟨part,there,eq⟩ := List.mem_map.mp mem
      obtain ⟨_,_,h⟩ := List.mem_filterMap.mp there
      have ok := (at_header h).2
      intro pair hp
      change pair ∈ xs at hp
      have inputs : (EdgeLayout.nexts (fnReads (R.params src) (R.stateParams src) (R.source src) f) part.2.1).2 = xs :=
        congrArg Prod.snd eq
      rw [← inputs] at hp
      obtain ⟨y, hy, rfl⟩ := back_origin _ [] part.2.1.2 pair hp
      exact fun act mem => (ok y hy act mem).edge
  · intro p before info after edge
    have good := source_transfer_shape R src reads q
    rw [edge] at good
    exact good

theorem recorded_turns {R : Reader} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {ms : Nat → Machine SourcePt} {n : Nat}
    (run : RunTo (R.started src start received) env ms n) :
    Execution (R.started src start received) env (ms n :: (List.range n).reverse.map ms) ∧
      (NoneTaken (ms n) → ∀ i ≤ n, NoneTaken (ms i)) := by
  induction n with
  | zero =>
    refine ⟨run.1, ?_⟩
    intro none_ i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact none_
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    have earlier : RunTo (R.started src start received) env ms n :=
      ⟨run.1, fun i lt => run.2 i (Nat.lt_succ_of_lt lt)⟩
    obtain ⟨past, keep⟩ := ih earlier
    have ex : Execution (R.started src start received) env
        (ms (n+1) :: ms n :: (List.range n).reverse.map ms) :=
      ⟨run.2 n (Nat.lt_succ_self n), past⟩
    refine ⟨ex, ?_⟩
    intro none_ i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact none_
    · exact keep (DescribeProof.noneTaken_before ex none_) i (Nat.le_of_lt_succ lt)

/-- Keep the actual activation and all turns through the cut. No later step is needed. -/
theorem measure_prefix {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {n : Nat} {strand : StrandId} {act : ActId}
    {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (run : RunTo (R.started src start received) env ms n) (none_ : NoneTaken (ms n))
    (trace : R.Traced src strand act (ms n :: (List.range n).reverse.map ms) p a inputs) :
    Execution (R.started src start received) env (ms n :: (List.range n).reverse.map ms) ∧
      (∀ i ≤ n, NoneTaken (ms i)) ∧
      TransferShape (SymCode.into (R.symbolic src) p) ∧
      ∃ st, stateAt (R.symbolic src) (R.derives src) p = some st ∧ st.WellFormed = true :=
by
  obtain ⟨ex, past⟩ := recorded_turns run
  exact ⟨ex, past none_, source_transfer_shape R src reads p,
    (DescribeProof.acceptedTransfersFormed R src accepts reads laws).state p a inputs
      (DescribeProof.traced_run trace)⟩

end Kernel.StateProof
