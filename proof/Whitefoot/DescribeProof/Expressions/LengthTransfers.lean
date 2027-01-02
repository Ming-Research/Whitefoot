module

public import Whitefoot.DescribeProof.Expressions.LengthStatements
public import Whitefoot.DescribeProof.StartEdges
public import Whitefoot.DescribeProof.TransferShapes
public import Whitefoot.DescribeProof.RootTypes.Placed

/-! # Locating the producing operands on generated transfers

A call splits the transfer into two lists. An invariant can delay
scope exits, but cannot delay an operand from the same expression.
-/

@[expose] public section


namespace Kernel.DescribeProof.LengthEdges

open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting}

theorem Located.filter {xs : List (Act σ)} (h : Located xs) {keep : Act σ → Bool}
    (drops : DropsLeaves keep) : Located (xs.filter keep) := by
  intro next more
  rw [List.filter_filter]
  apply h
  intro a bad
  cases h₁ : keep a <;> cases h₂ : next a <;>
    first | exact drops _ h₁ | exact more _ h₂ | simp [h₁, h₂] at bad

theorem leaves {xs : List (Act σ)} {p : Act σ → Bool}
    (only : ∀ a, p a = true → ∃ r, a = .leave r) : Located (xs.filter p) := by
  apply Free.located
  intro a mem
  obtain ⟨_, rfl⟩ := only a (List.mem_filter.1 mem).2
  rfl

def TransferShape : Into σ SPt → Prop
  | .entry _ => True
  | .step _ acts | .invariant _ acts .. | .header _ acts _ => Located acts
  | .join _ _ inputs => ∀ pair ∈ inputs, Located pair.2
  | .continuation _ before _ after => Located before ∧ Located after

def Table (pts : List (SPt × Into σ SPt)) : Prop := ∀ x ∈ pts, TransferShape x.2

theorem table_append {xs ys : List (SPt × Into σ SPt)} (a : Table xs) (b : Table ys) :
    Table (xs ++ ys) := fun x hx => (List.mem_append.mp hx).elim (a x) (b x)

theorem table_cons {x : SPt × Into σ SPt} {xs} (head : TransferShape x.2) (rest : Table xs) :
    Table (x :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | mem
  · exact head
  · exact rest y mem

theorem table_nil : Table (σ := σ) [] := fun _ h => by cases h

theorem chain (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
    Located start.2 → Table pts → Table (passChain f inv base label start passed j pts).1 ∧
      Located (passChain f inv base label start passed j pts).2.1.2
  | [], _, _, _, batch, table => ⟨table,batch⟩
  | .header _ :: _, _, _, _, batch, table => ⟨table,batch⟩
  | .invariant _ :: rest, _, _, _, batch, table => by
    rw [passChain]
    split
    · dsimp only
      rw [List.partition_eq_filter_filter]
      exact chain f inv base label rest _ _ _ (leaves (by intro a h; cases a <;> first | exact ⟨_, rfl⟩ | cases h))
        (table_append table (table_cons (batch.filter (by intro a h; cases a <;> first | exact ⟨_, rfl⟩ | cases h)) table_nil))
    · exact chain f inv base label rest _ _ _ batch table

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {settled : List (SPt × HeaderInfo)}

theorem on_chain {x : EdgeChain σ} (mem : x ∈ fnChains prm sp src f) :
    Table x.2.1 ∧ Located x.2.2.1.2 := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  obtain ⟨before,post⟩ := symEdges_shape prm sp src f e.src e (live_at prm sp src f he).1
  unfold chainOf
  cases eq : e.call with
  | none => exact chain _ _ _ _ _ _ _ _ before table_nil
  | some c =>
    have after := post c eq
    dsimp only
    rw [List.partition_eq_filter_filter]
    exact chain _ _ _ _ _ _ _ _ (leaves (by intro a h; cases a <;> first | exact ⟨_, rfl⟩ | cases h))
      (table_cons ⟨before, after.filter (by intro a h; cases a <;> first | exact ⟨_, rfl⟩ | cases h)⟩ table_nil)

theorem at_header {part : HeaderPart σ} {q : SPos} (h : fnHeaderPart prm sp src f settled q = some part) :
    Table part.1 ∧ ∀ x ∈ part.2.1.2, Located x.2 := by
  unfold fnHeaderPart headerPartOf at h
  dsimp only at h
  split at h
  · rename_i e vs entering header0 rest found
    have base := (on_chain (List.mem_of_find?_eq_some found)).2
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    let H : SPt := {fn := f.name, pos := q, tag := "header"}
    obtain ⟨steps,last⟩ := chain (σ := σ) f (sp.localInvariant f) H "header" rest (H,[]) 0 [] (Free.located batch_nil) table_nil
    refine ⟨table_cons base (table_append steps (table_cons last table_nil)),?_⟩
    intro x hx
    obtain ⟨⟨_,_,_,_⟩,mem,rfl⟩ := List.mem_map.mp hx
    exact (on_chain (List.mem_filter.mp mem).1).2
  · cases h

theorem distinct_located {x : EdgeChain σ} (mem : x ∈ fnDistinct prm sp src f) : Located x.2.2.1.2 := by
  obtain ⟨e, he, _, rfl⟩ := distinct_origin prm sp src f mem
  exact (on_chain (prm := prm) (sp := sp) (src := src) (f := f)
    (x := chainOf f (sp.localInvariant f) e) (List.mem_map.mpr ⟨e, he, rfl⟩)).2

theorem joined {x} (hx : x ∈ fnJoined prm sp src f) : TransferShape x.1.2 := by
  obtain ⟨q,_,h⟩ := List.mem_filterMap.mp hx
  unfold joinedOf at h
  dsimp only at h
  split at h
  · cases h
  · rename_i e vs last hdr eq
    have mem : (e,vs,last,hdr) ∈ (fnDistinct prm sp src f).filter
        (fun (a,_,_,pass) => a.dst == q && pass.isNone) := by rw [eq]; exact List.mem_cons_self
    cases h
    exact (distinct_located (List.mem_filter.mp mem).1)
  · split at h
    · cases h
      intro pair hp
      obtain ⟨⟨_,_,_,_⟩,mem,rfl⟩ := List.mem_map.mp hp
      exact (distinct_located (List.mem_filter.mp mem).1)
    · cases h

theorem ending {x} (hx : x ∈ (exitEdges prm sp src f).filterMap SymEdge.exitPoints) : Table x.1 := by
  obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp hx
  have mem := (List.mem_filter.mp he).1
  rw [fnEdges_eq] at mem
  obtain ⟨here,_,_,_⟩ := edge_at prm sp src f (List.mem_filter.mp mem).1
  obtain ⟨before,post⟩ := symEdges_shape prm sp src f _ e here
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  cases call : e.call with
  | none => exact table_cons before table_nil
  | some c => exact table_cons (⟨before, Free.located batch_nil⟩) (table_cons (post c call) table_nil)

theorem built {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    Table (buildFn prm sp src f settled).table := by
  rw [buildFn_table _ _ _ _ _ entry]
  let E : SPt := {fn := f.name, pos := [], tag := "entry"}
  obtain ⟨first,last⟩ := chain (σ := σ) f (sp.localInvariant f) E "entry" (entryWith f).2
    (E,[]) 0 [] (Free.located batch_nil) table_nil
  refine table_append (table_append (table_append (table_append
    (table_cons trivial (table_append first (table_cons last table_nil))) ?_) ?_) ?_) ?_
  · intro y hy
    have raw : ∀ e ∈ liveEdges prm sp src f, Table (chainOf f (sp.localInvariant f) e).2.1 :=
      fun e he => (on_chain (prm := prm) (sp := sp) (src := src) (f := f)
        (x := chainOf f (sp.localInvariant f) e) (List.mem_map.mpr ⟨e, he, rfl⟩)).1
    have staged : ∀ a ∈ fnReads prm sp src f, Located (EdgeLayout.readInput (fnReads prm sp src f) a).2 := by
      intro a ha
      obtain ⟨e, he, _, _, _, row⟩ := read_origin prm sp src f ha
      exact raw e he _ row
    rcases assigned_stage entry hy with ⟨e, he, row, _⟩ | ⟨a, ha, _, _, _, made, row⟩
    · exact raw e he _ row
    obtain ⟨_, _, direct | joined⟩ := stage_slot entry ha made
    · rw [direct] at row
      rw [List.mem_singleton.mp row]
      exact staged a ha
    obtain ⟨_, _, _, _, _, shape, _, _, inputs⟩ := joined
    rw [shape] at row
    rcases List.mem_cons.mp row with eq | row
    · rw [eq]
      intro x hx
      obtain ⟨b, hb, rfl⟩ := inputs x hx
      exact staged b hb
    · rw [List.mem_singleton.mp row]
      exact Free.located batch_nil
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


def ListsLocated (code : FnCode σ) : Prop :=
  Table code.table ∧ (∀ n ∈ code.nexts, ∀ x ∈ n.2, Located x.2) ∧
    ∀ s ∈ code.starts, Located s.2.1

theorem lists {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    ListsLocated (buildFn prm sp src f settled) := by
  refine ⟨built entry, ?_, ?_⟩
  · rw [buildFn_nexts prm sp src f settled entry]
    intro n hn x hx
    obtain ⟨part, hp, rfl⟩ := List.mem_map.1 hn
    obtain ⟨_, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨y, hy, rfl⟩ := back_origin (fnReads prm sp src f) [] part.2.1.2 x hx
    exact (at_header found).2 y hy
  · have starts : (buildFn prm sp src f settled).starts =
        (liveEdges prm sp src f).filterMap fun e => e.start.map (SPt.of e.src, ·) := by
      unfold buildFn
      rw [entry]
      rfl
    rw [starts]
    intro s hs
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 hs
    obtain ⟨⟨as, info⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 eq
    obtain ⟨_, _, _, _, _, _, _, made⟩ := (start_edge (live_at prm sp src f he).1 hx).read
    exact launch made

theorem transfer {R : Reader} {prog : SourceProgram} (reads : R.Reads prog)
    {p : SPt} {st : State (R.setting prog)} {acts : List (Act (R.setting prog))}
    (mem : (p, some st, acts) ∈ (R.symbolic prog).transfers (R.derives prog)) : Located acts := by
  obtain ⟨g, hg, part⟩ := RootTypes.transfers_parts R prog mem
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  have code : ListsLocated (partOf R prog g) := by
    unfold partOf settledFn
    dsimp only
    split
    · exact lists entry
    · split
      · exact lists entry
      · exact lists (settled := []) entry
  have plain : ∀ {q : SPt} {S : Option (State (R.setting prog))} {as : List (Act (R.setting prog))},
      Located as → (p, some st, acts) = (q, S, as) → Located acts := by
    intro q S as found eq
    cases eq
    exact found
  rcases part with ⟨t, ht, hx⟩ | ⟨n, hn, y, hy, e⟩ | ⟨s, hs, e⟩
  · have I := code.1 t ht
    obtain ⟨p', into⟩ := t
    cases into with
    | entry sig => cases hx
    | step q as | invariant q as _ _ | header q as _ => exact plain I (List.mem_singleton.1 hx)
    | join j fk ins =>
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      exact plain (I y hy) e.symm
    | continuation q before info after =>
      rcases List.mem_cons.1 hx with e | hx
      · exact plain I.1 e
      · exact plain I.2 (List.mem_singleton.1 hx)
  · exact plain (code.2.1 n hn y hy) e
  · exact plain (code.2.2 s hs) e

theorem before_slice {R : Reader} {prog : SourceProgram} (reads : R.Reads prog)
    {p : SPt} {st : State (R.setting prog)} {first rest : List (Act (R.setting prog))}
    {act : Act (R.setting prog)}
    (mem : (p, some st, first ++ act :: rest) ∈ (R.symbolic prog).transfers (R.derives prog))
    (hit : ProjectionStages.isSlice act = true) : ProjectionStages.Blocks first := by
  have stages := (transfer reads mem (fun _ => true) (fun _ h => nomatch h)).1
  exact stages first act rest hit (List.filter_eq_self.mpr fun _ _ => rfl)

end Kernel.DescribeProof.LengthEdges
