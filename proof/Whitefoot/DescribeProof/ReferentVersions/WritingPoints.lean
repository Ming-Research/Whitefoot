import Whitefoot.DescribeProof.KnownReferents.Code

/-!
# The points a write starts from (#2199)

The points a walk passes after its edge's source, those after a call, at an
invariant statement and at a loop's header, make only the acts that let roots
leave. So a transfer with a write starts at the source of an edge, which is a
point of the rows, or after the call of an edge that ends the activation
(`writing_point`).
-/

namespace Kernel.ReferentVersions

open DescribeProof DescribeProof.Formed DescribeProof.KnownReferents

section Code

variable {σ : StateSetting} {S : SPt → Prop}

def NoWrites (acts : List (Act σ)) : Prop := ∀ a ∈ acts, a.writes = false

/-- The acts start at a point of `S`, or none of them is a write. -/
def Stem (S : SPt → Prop) (x : SPt × List (Act σ)) : Prop := S x.1 ∨ NoWrites x.2

def IntoStems (S : SPt → Prop) : Into σ SPt → Prop
  | .entry _ => True
  | .step q acts => Stem S (q, acts)
  | .join _ _ ins => ∀ x ∈ ins, Stem S x
  | .header q acts _ => Stem S (q, acts)
  | .continuation q _ _ _ => S q
  | .invariant q acts _ _ => Stem S (q, acts)

theorem lets_no_write {a : Act σ} (h : lets a = true) : a.writes = false := by
  cases a <;> first | rfl | exact absurd h (by simp [lets])

/-- What a choice that takes only the acts that let a root leave takes. -/
theorem partition_no_write {acts : List (Act σ)} {keep : Act σ → Bool}
    (plain : ∀ a, lets a = false → keep a = false) : NoWrites (acts.partition keep).1 := by
  intro a mem
  rw [List.partition_eq_filter_filter] at mem
  have kept := (List.mem_filter.1 mem).2
  cases is : lets a with
  | true => exact lets_no_write is
  | false => exact absurd (kept.symm.trans (plain a is)) (by decide)

theorem Stem.rest {q : SPt} {acts : List (Act σ)} {keep : Act σ → Bool} (h : Stem S (q, acts)) :
    Stem S (q, (acts.partition keep).2) := by
  rcases h with here | quiet
  · exact .inl here
  refine .inr fun a mem => quiet a ?_
  rw [List.partition_eq_filter_filter] at mem
  exact (List.mem_filter.1 mem).1

theorem passChain_stems (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      Stem S start → (∀ x ∈ pts, IntoStems S x.2) →
      (∀ x ∈ (passChain f inv base label start passed j pts).1, IntoStems S x.2) ∧
        Stem S (passChain f inv base label start passed j pts).2.1 := by
  intro passed
  induction passed with
  | nil => exact fun start j pts h all => ⟨by simpa [passChain] using all, by simpa [passChain] using h⟩
  | cons p rest ih =>
    intro start j pts h all
    cases p with
    | header q => exact ⟨by simpa [passChain] using all, by simpa [passChain] using h⟩
    | invariant ipos =>
      cases found : inv ipos with
      | none =>
        have step : passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label start rest (j + 1) pts := by
          simp only [passChain, found]
        rw [step]
        exact ih start (j + 1) pts h all
      | some i =>
        obtain ⟨keep, plain, step⟩ : ∃ keep : Act σ → Bool, (∀ a, lets a = false → keep a = false) ∧
            passChain f inv base label start (.invariant ipos :: rest) j pts =
              passChain f inv base label
                ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) rest (j + 1)
                (pts ++ [({ base with tag := s!"{label} invariant {j}" },
                  .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")]) := by
          refine ⟨fun | .leave r => (rootsBefore f ipos).contains r | _ => false, fun a h => ?_, ?_⟩
          · cases a <;> first | rfl | exact absurd h (by simp [lets])
          · rw [passChain]
            simp only [found]
            rfl
        rw [step]
        refine ih _ _ _ (.inr (partition_no_write plain)) fun x hx => ?_
        rcases List.mem_append.1 hx with hx | hx
        · exact all x hx
        · cases List.mem_singleton.1 hx
          exact Stem.rest (q := start.1) h

theorem chainOf_stems (f : SourceFn) (inv : SPos → Option LocalInvariant) {e : SymEdge σ} (here : S (SPt.of e.src)) :
    (∀ x ∈ (chainOf f inv e).2.1, IntoStems S x.2) ∧ Stem S (chainOf f inv e).2.2.1 := by
  cases called : e.call with
  | none =>
    rw [RootTypes.chainOf_none f inv e called]
    exact passChain_stems f inv _ _ e.passed _ 0 [] (.inl here) fun _ h => by cases h
  | some c =>
    obtain ⟨keep, plain, shape⟩ := RootTypes.chainOf_some f inv e called
    rw [shape]
    refine passChain_stems f inv _ _ e.passed _ 0 _ (.inr (partition_no_write fun a h => plain a (.inl h)))
      fun x hx => ?_
    cases List.mem_singleton.1 hx
    exact here

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ}

/-- The source of one of a function's edges, or the point after the call of an
edge that ends the activation, whose acts there are not divided. -/
def EdgeSource (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (p : SPt) : Prop :=
  (∃ e : SymEdge σ, (e ∈ liveEdges prm sp src f ∨ e ∈ exitEdges prm sp src f) ∧ p = SPt.of e.src) ∨
    ∃ e ∈ exitEdges prm sp src f, p = e.callPoint

theorem table_stems (entry : sp.entry f = some sig) :
    (∀ t ∈ (buildFn prm sp src f settled).table, IntoStems (EdgeSource prm sp src f) t.2) ∧
    (∀ n ∈ (buildFn prm sp src f settled).nexts, ∀ x ∈ n.2, Stem (EdgeSource prm sp src f) x) ∧
    ∀ s ∈ (buildFn prm sp src f settled).starts, EdgeSource prm sp src f s.1 := by
  have chain := fun e (he : e ∈ liveEdges prm sp src f) =>
    chainOf_stems (S := EdgeSource prm sp src f) f (sp.localInvariant f) (e := e) (.inl ⟨e, .inl he, rfl⟩)
  have none_ : ∀ q : SPt, Stem (EdgeSource prm sp src f) (q, ([] : List (Act σ))) := fun _ => .inr fun _ h => by cases h
  refine ⟨fun t ht => ?_, fun n hn x hx => ?_, fun s hs => ?_⟩
  · rw [buildFn_table prm sp src f settled entry] at ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    · have walked := passChain_stems (σ := σ) (S := EdgeSource prm sp src f) f (sp.localInvariant f)
        { fn := f.name, pos := [], tag := "entry" } "entry" (entryWith f).2
        ({ fn := f.name, pos := [], tag := "entry" }, []) 0 [] (none_ _) fun _ h => by cases h
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          exact trivial
        · exact walked.1 _ ht
      · cases List.mem_singleton.1 ht
        exact walked.2
    · obtain ⟨ch, hc, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
      exact (chain e he).1 t ht
    · obtain ⟨part, hp, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
      obtain ⟨e, he, _, _, rest, o, _, shape, _⟩ := RootTypes.headerPart_shape prm sp src f settled found
      have walked := passChain_stems (σ := σ) (S := EdgeSource prm sp src f) f (sp.localInvariant f)
        { fn := f.name, pos := q, tag := "header" } "header" rest
        ({ fn := f.name, pos := q, tag := "header" }, []) 0 [] (none_ _) fun _ h => by cases h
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
        exact (chain e he).2
      · rw [one]
        intro x hx
        obtain ⟨e, he, _, _, rfl⟩ := each x hx
        exact (chain e he).2
    · obtain ⟨r, hr, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
      have own : EdgeSource prm sp src f (SPt.of e.src) := .inl ⟨e, .inr he, rfl⟩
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
          exact .inl own
        | some call =>
          simp only [called, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact own
          · exact .inl (.inr ⟨e, he, rfl⟩)
  · rw [buildFn_nexts prm sp src f settled entry] at hn
    obtain ⟨part, hp, rfl⟩ := List.mem_map.1 hn
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨_, _, _, _, _, _, _, _, each⟩ := RootTypes.headerPart_shape prm sp src f settled found
    obtain ⟨e, he, rfl⟩ := each x hx
    exact (chain e he).2
  · have starts : (buildFn prm sp src f settled).starts =
        (liveEdges prm sp src f).filterMap fun e => e.start.map (SPt.of e.src, ·) := by
      unfold buildFn
      rw [entry]
      rfl
    rw [starts] at hs
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 hs
    obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.1 eq
    exact .inl ⟨e, .inl he, rfl⟩

end Code

variable {R : Reader} {src : SourceProgram}

/-- Where a transfer that writes starts. -/
theorem writing_point (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SPt} {st : State (R.setting src)} {acts : List (Act (R.setting src))}
    (listed : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src)) {act : Act (R.setting src)}
    (mem : act ∈ acts) (change : act.writes = true) :
    ∃ f ∈ (R.source src).fns, EdgeSource (R.params src) (R.stateParams src) (R.source src) f p := by
  obtain ⟨f, hf, part⟩ := RootTypes.transfers_parts R src listed
  obtain ⟨settled, sig, entry, _, _, table, nexts, starts⟩ := RootTypes.part_placed R src accepts reads laws hf
  obtain ⟨inTable, inNexts, inStarts⟩ := table_stems (settled := settled) (prm := R.params src)
    (src := R.source src) entry
  refine ⟨f, hf, ?_⟩
  have done : Stem (EdgeSource (R.params src) (R.stateParams src) (R.source src) f) (p, acts) →
      EdgeSource (R.params src) (R.stateParams src) (R.source src) f p := by
    rintro (here | quiet)
    · exact here
    · exact absurd (change.symm.trans (quiet act mem)) (by decide)
  rcases part with ⟨t, ht, hx⟩ | ⟨n, hn, y, hy, e⟩ | ⟨s, hs, e⟩
  · rw [table] at ht
    have I := inTable t ht
    obtain ⟨p', into⟩ := t
    cases into with
    | entry sig => cases hx
    | step q as | invariant q as _ _ | header q as _ =>
      obtain ⟨rfl, e⟩ := Prod.mk.inj (List.mem_singleton.1 hx)
      obtain ⟨_, rfl⟩ := Prod.mk.inj e
      exact done I
    | join j fk ins =>
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      obtain ⟨rfl, rest⟩ := Prod.mk.inj e
      obtain ⟨_, rfl⟩ := Prod.mk.inj rest
      exact done (I y hy)
    | continuation q before info after =>
      rcases List.mem_cons.1 hx with e | hx
      · obtain ⟨rfl, _⟩ := Prod.mk.inj e
        exact I
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.1 hx)
        exact I
  · rw [nexts] at hn
    obtain ⟨rfl, rest⟩ := Prod.mk.inj e
    obtain ⟨_, rfl⟩ := Prod.mk.inj rest
    exact done (inNexts n hn y hy)
  · rw [starts] at hs
    obtain ⟨rfl, _⟩ := Prod.mk.inj e
    exact inStarts s hs

end Kernel.ReferentVersions
