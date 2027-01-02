module

public import Whitefoot.DescribeProof.Expressions.WaitingCuts

/-!
# The acts selected at an atomic entry

Only the first piece of a chain starts at an ordinary source point.
Passing an invariant can filter leaves out of that piece, preserving
the relative order of all remaining occurrences.
-/

@[expose] public section

namespace Kernel.DescribeProof.WaitingCuts

open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {f : SourceFn} {z : SPt}

def Piece (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (f : SourceFn) (z p : SPt) (as : List (Act σ)) : Prop :=
  z = p → ∃ e, (e ∈ liveEdges prm sp src f ∨ e ∈ exitEdges prm sp src f) ∧
    z = SPt.of e.src ∧ as.Sublist e.acts

def Pieces (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (f : SourceFn) (z : SPt) : Into σ SPt → Prop
  | .entry _ => True
  | .step p as | .header p as _ | .invariant p as _ _ => Piece prm sp src f z p as
  | .join _ _ ins => ∀ x ∈ ins, Piece prm sp src f z x.1 x.2
  | .continuation p _ _ _ => z ≠ p

private theorem partition_piece (inv : SPos → Option LocalInvariant) (base : SPt) (label : String)
    (plain : z.tag = "") (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat)
    (pts : List (SPt × Into σ SPt)) (first : Piece prm sp src f z start.1 start.2)
    (all : ∀ t ∈ pts, Pieces prm sp src f z t.2) :
    (∀ t ∈ (passChain f inv base label start passed j pts).1, Pieces prm sp src f z t.2) ∧
      Piece prm sp src f z (passChain f inv base label start passed j pts).2.1.1
        (passChain f inv base label start passed j pts).2.1.2 := by
  induction passed generalizing start j pts with
  | nil => exact ⟨all, first⟩
  | cons p rest ih =>
    cases p with
    | header q => exact ⟨all, first⟩
    | invariant ipos =>
      rw [passChain]
      cases found : inv ipos with
      | none => exact ih start (j + 1) pts first all
      | some i =>
        apply ih
        · intro same
          have eq : label ++ " invariant " ++ j.repr = "" := (congrArg SPt.tag same).symm.trans plain
          have len := congrArg String.length eq
          rw [String.length_append, String.length_append, show " invariant ".length = 11 by decide,
            show "".length = 0 by decide] at len
          omega
        · intro t mem
          rcases List.mem_append.mp mem with old | last
          · exact all t old
          · cases List.mem_singleton.mp last
            intro same
            obtain ⟨e, edge, origin, sub⟩ := first same
            refine ⟨e, edge, origin, ?_⟩
            let keep : Act σ → Bool := fun
              | .leave r => (rootsBefore f ipos).contains r
              | _ => false
            change (start.2.partition keep).2.Sublist e.acts
            rw [List.partition_eq_filter_filter]
            exact List.filter_sublist.trans sub

/-- The entry's chain ends at a point of its own, which is no point of a row. -/
private theorem chain_tag {f : SourceFn} (inv : SPos → Option LocalInvariant) (base : SPt) (label : String)
    (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt))
    (first : start.1.tag ≠ "") : (passChain f inv base label start passed j pts).2.1.1.tag ≠ "" := by
  induction passed generalizing start j pts with
  | nil => exact first
  | cons p rest ih =>
    cases p with
    | header q => exact first
    | invariant ipos =>
      rw [passChain]
      cases found : inv ipos with
      | none => exact ih start (j + 1) pts first
      | some i =>
        apply ih
        intro same
        have eq : label ++ " invariant " ++ j.repr = "" := same
        have len := congrArg String.length eq
        rw [String.length_append, String.length_append, show " invariant ".length = 11 by decide,
          show "".length = 0 by decide] at len
        omega

private theorem build_pieces {sig : EntrySig σ} (settled : List (SPt × HeaderInfo))
    (entry : sp.entry f = some sig) (plain : z.tag = "")
    (quiet : ∀ e, (e ∈ liveEdges prm sp src f ∨ e ∈ exitEdges prm sp src f) →
      z = SPt.of e.src → e.call = none ∧ e.start = none) :
    (∀ t ∈ (buildFn prm sp src f settled).table, Pieces prm sp src f z t.2) ∧
    (∀ n ∈ (buildFn prm sp src f settled).nexts, ∀ x ∈ n.2, Piece prm sp src f z x.1 x.2) ∧
    ∀ s ∈ (buildFn prm sp src f settled).starts, z ≠ s.1 := by
  have apart : ∀ e : SymEdge σ, z ≠ e.callPoint := by
    intro e eq
    have bad := tagClass_call e.k
    change tagClass e.callPoint.tag = 2 at bad
    rw [← eq, plain, tagClass_empty] at bad
    contradiction
  have chain : ∀ e ∈ liveEdges prm sp src f,
      (∀ t ∈ (chainOf f (sp.localInvariant f) e).2.1, Pieces prm sp src f z t.2) ∧
      Piece prm sp src f z (chainOf f (sp.localInvariant f) e).2.2.1.1
        (chainOf f (sp.localInvariant f) e).2.2.1.2 := by
    intro e he
    cases call : e.call with
    | none =>
      rw [RootTypes.chainOf_none f _ e call]
      exact partition_piece _ _ _ plain e.passed _ 0 []
        (fun eq => ⟨e, .inl he, eq, .refl _⟩) fun _ h => by cases h
    | some c =>
      obtain ⟨keep, _, shape⟩ := RootTypes.chainOf_some f (sp.localInvariant f) e call
      rw [shape]
      apply partition_piece _ _ _ plain
      · exact fun eq => (apart e eq).elim
      · intro t ht
        cases List.mem_singleton.mp ht
        intro eq
        rw [(quiet e (.inl he) eq).1] at call
        cases call
  have retained : ∀ e ∈ liveEdges prm sp src f,
      Piece prm sp src f z (edgeEnd prm sp src f e).1 (edgeEnd prm sp src f e).2 := by
    intro e he
    obtain ⟨u, hu, _, eq⟩ := end_origin entry he
    rw [eq]
    exact (chain u hu).2
  have staged : ∀ a ∈ fnReads prm sp src f,
      let x := EdgeLayout.readInput (fnReads prm sp src f) a
      Piece prm sp src f z x.1 x.2 := by
    intro a ha
    obtain ⟨b, hb, raw⟩ := read_input_origin entry ha
    obtain ⟨e, he, _, _, _, row⟩ := read_origin prm sp src f hb
    rw [raw]
    exact (chain e he).1 _ row
  refine ⟨fun t ht => ?_, fun n hn x hx => ?_, fun s hs => ?_⟩
  · rw [buildFn_table prm sp src f settled entry] at ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    · have walked := partition_piece (prm := prm) (sp := sp) (src := src) (f := f)
        (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry" plain (entryWith f).2
        ({ fn := f.name, pos := [], tag := "entry" }, []) 0 []
        (fun eq => False.elim ((by decide : "entry" ≠ "") ((congrArg SPt.tag eq).symm.trans plain))) fun _ h => by cases h
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          exact True.intro
        · exact walked.1 _ ht
      · cases List.mem_singleton.1 ht
        intro same
        exact absurd ((congrArg SPt.tag same).symm.trans plain)
          (chain_tag (σ := σ) (f := f) (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
            (entryWith f).2 ({ fn := f.name, pos := [], tag := "entry" }, []) 0 []
            (show "entry" ≠ "" by decide))
    · rcases assigned_stage entry ht with ⟨e, he, raw, _⟩ | ⟨a, ha, _, s, hs, made, row⟩
      · exact (chain e he).1 t raw
      obtain ⟨_, _, direct | joined⟩ := stage_slot entry ha made
      · rw [direct] at row
        rw [List.mem_singleton.mp row]
        exact staged a ha
      obtain ⟨p, j, fk, ins, _, shape, _, _, inputs⟩ := joined
      rw [shape] at row
      rcases List.mem_cons.mp row with eq | row
      · rw [eq]
        intro x hx
        obtain ⟨b, hb, rfl⟩ := inputs x hx
        exact staged b hb
      · rw [List.mem_singleton.mp row]
        intro same
        have mem : (p, Into.join j fk ins) ∈ fnPointsOnEdges prm sp src f :=
          stage_listed prm sp src f (fn_tables prm sp src f [] entry).1 _
            (List.mem_flatMap.mpr ⟨s, hs, by rw [shape]; exact List.mem_cons_self⟩)
        obtain ⟨_, _, tag, eq, kind⟩ := point_slot prm sp src f mem
        have empty : tag = "" := (congrArg SPt.tag (same.trans eq)).symm.trans plain
        have k := chainTag_class kind
        rw [empty, tagClass_empty] at k
        omega
    · obtain ⟨part, hp, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
      obtain ⟨e, he, _, _, rest, _, _, shape, _⟩ := RootTypes.headerPart_shape prm sp src f settled found
      have walked := partition_piece (prm := prm) (sp := sp) (src := src) (f := f)
        (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header" plain rest
        ({ fn := f.name, pos := q, tag := "header" }, []) 0 []
        (fun eq => False.elim ((by decide : "header" ≠ "") ((congrArg SPt.tag eq).symm.trans plain))) fun _ h => by cases h
      rw [shape] at ht
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          exact (chain e he).2
        · exact walked.1 _ ht
      · cases List.mem_singleton.1 ht
        exact walked.2
    · obtain ⟨r, hr, eq⟩ := List.mem_map.1 ht
      obtain ⟨t', _, is⟩ := List.mem_filterMap.1 hr
      subst eq
      rcases RootTypes.joined_shape prm sp src f is with ⟨e, he, _, _, one⟩ | ⟨j, fk, ins, one, each, _⟩
      · rw [one]
        exact retained e he
      · rw [one]
        intro x hx
        obtain ⟨e, he, _, _, rfl⟩ := each x hx
        exact retained e he
    · obtain ⟨r, hr, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
      unfold SymEdge.exitPoints at found
      cases ex : e.exit with
      | none => simp [ex] at found
      | some v =>
        simp only [ex, Option.map_some, Option.some.injEq] at found
        subst found
        cases called : e.call with
        | none =>
          simp only [called, List.mem_singleton] at ht
          subst ht
          exact fun eq => ⟨e, .inr he, eq, .refl _⟩
        | some call =>
          simp only [called, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · intro eq
            rw [(quiet e (.inr he) eq).1] at called
            cases called
          · exact fun eq => (apart e eq).elim
  · rw [buildFn_nexts prm sp src f settled entry] at hn
    obtain ⟨part, hp, rfl⟩ := List.mem_map.1 hn
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨_, _, _, _, _, _, _, _, each⟩ := RootTypes.headerPart_shape prm sp src f settled found
    obtain ⟨y, hy, eq⟩ := back_origin (fnReads prm sp src f) [] part.2.1.2 x hx
    obtain ⟨e, he, rfl⟩ := each y hy
    rw [eq]
    exact retained e he
  · obtain ⟨p, as, info⟩ := s
    obtain ⟨e, he, eq, start⟩ := CallEdges.starts_edge hs
    intro same
    rw [(quiet e (.inl he) (same.trans eq)).2] at start
    cases start

/-- The particular transfer chosen at the cut comes from an edge of
this statement, including when its destination is a join or a header. -/
theorem transfer_edge {R : Reader} {prog : SourceProgram} {pt : SourcePt} {fn : SourceFn} {stmt : Tree}
    (reads : R.Reads prog) (caller : pt.caller = none) (found : (R.source prog).fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some stmt) (phase : pt.phase = 0)
    (kind : stmt.stmt.prod = "atomic_stmt") {st : State (R.setting prog)} {as : List (Act (R.setting prog))}
    (listed : (SPt.of pt, some st, as) ∈ (R.symbolic prog).transfers (R.derives prog)) :
    ∃ e ∈ symEdgesOf (R.params prog) (R.stateParams prog) (R.source prog) fn pt, as.Sublist e.acts := by
  obtain ⟨g, hg, part⟩ := RootTypes.transfers_parts R prog listed
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  obtain ⟨settled, table, nexts, starts⟩ : ∃ hs,
      (partOf R prog g).table = (buildFn (R.params prog) (R.stateParams prog) (R.source prog) g hs).table ∧
      (partOf R prog g).nexts = (buildFn (R.params prog) (R.stateParams prog) (R.source prog) g hs).nexts ∧
      (partOf R prog g).starts = (buildFn (R.params prog) (R.stateParams prog) (R.source prog) g hs).starts := by
    unfold partOf settledFn
    dsimp only
    split
    · exact ⟨[], rfl, rfl, rfl⟩
    · split
      · exact ⟨_, rfl, rfl, rfl⟩
      · exact ⟨[], rfl, rfl, rfl⟩
  have plain : (SPt.of pt).tag = "" := by rw [SPt.of_plain caller]
  have parts := build_pieces (prm := R.params prog) (src := R.source prog) settled entry plain
    fun _ edge eq => (atomic_edge stands phase kind (at_point reads caller found hg edge eq)).1
  suffices Piece (R.params prog) (R.stateParams prog) (R.source prog) g (SPt.of pt) (SPt.of pt) as by
    obtain ⟨e, edge, eq, sub⟩ := this rfl
    exact ⟨e, at_point reads caller found hg edge eq, sub⟩
  unfold RootTypes.PartList at part
  rw [table, nexts, starts] at part
  rcases part with ⟨⟨p, i⟩, ht, hx⟩ | ⟨n, hn, ⟨q, ys⟩, hy, eq⟩ | ⟨s, hs, eq⟩
  · have source := parts.1 _ ht
    cases i with
    | entry sig => cases hx
    | step q ys | invariant q ys _ _ | header q ys _ =>
      obtain ⟨eq, pair⟩ := Prod.mk.inj (List.mem_singleton.mp hx)
      obtain ⟨_, same⟩ := Prod.mk.inj pair
      rw [same]
      exact fun _ => source eq
    | join j fk ins =>
      obtain ⟨⟨q, ys⟩, hy, eq⟩ := List.mem_map.mp hx
      obtain ⟨eq, pair⟩ := Prod.mk.inj eq.symm
      rw [(Prod.mk.inj pair).2]
      exact fun _ => source _ hy eq
    | continuation q before info after =>
      rcases List.mem_cons.mp hx with eq | tail
      · exact (source (Prod.mk.inj eq).1).elim
      · exact (source (Prod.mk.inj (List.mem_singleton.mp tail)).1).elim
  · obtain ⟨eq, pair⟩ := Prod.mk.inj eq
    rw [(Prod.mk.inj pair).2]
    exact fun _ => parts.2.1 n hn _ hy eq
  · exact (parts.2.2 s hs (Prod.mk.inj eq).1).elim

end Kernel.DescribeProof.WaitingCuts
