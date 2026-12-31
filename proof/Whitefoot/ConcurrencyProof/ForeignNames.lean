module

public import Whitefoot.ConcurrencyProof.FrameSample
public import Whitefoot.ConcurrencyProof.IndependentReads
public import Whitefoot.ConcurrencyProof.MemberBeside
public import Whitefoot.ConcurrencyProof.PlacesAbove
public import Whitefoot.ConcurrencyProof.Separation

/-!
# A step names no binding of another strand that steps (#779)

Two strands that both take a step at one machine have not completed, and each
strand they join there has. An activation is one strand's where the strand's
id prefixes the activation's origin and no other strand there is longer that
does (`Held`), or where it is that of a completed strand the strand joins
(`Mine`). The activations a step begins, ends, leaves, drops or joins, and
those whose scope its events end, are its own strand's
(`Compares.mine`, `Stepping.scope`), and no activation is two strands'
(`Two.apart`).

What a step's events name beside is an activation above the origin its strand
runs in, at an access (`PlacesAbove.Named`). Were it the other strand's, that
strand would be above this one: a started context isolates what its strands
access, and two members of a taken site are above no common strand, so the two
would not both step (`Two.near`). So no event of either step names a binding
of the other's activations (`Stepping.foreign`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.ForeignNames

open Lineage MemberBeside StrandOrder
open StrandOrigins (joined kidsOf everyone)
open IndependentReads (Compares)

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n u v : Machine P} {s t o A : StrandId}
  {x y : Strand P} {ids : List StrandId} {src : StepSource} {e : Event} {act : ActId} {name : String}

/-! ## The activations of one strand -/

/-- Strand `z`'s id is the longest of a strand at `m` that prefixes `A`. -/
def Held (m : Machine P) (z A : StrandId) : Prop := z <+: A ∧ ∀ w, Present m w → w <+: A → w <+: z

theorem Held.of_owner (h : Owner m s A) : Held m s A := ⟨h.under, h.longest⟩

theorem Held.fresh {i : Nat} (own : Owner m s o) (absent : ¬ Present m (o ++ [i])) : Held m s (o ++ [i]) := by
  refine ⟨chain own.under ⟨[i], rfl⟩, fun w hw pre => ?_⟩
  rcases lastChild pre with sub | eq
  · exact own.longest w hw sub
  · exact absurd (eq ▸ hw) absent

theorem Held.one (h : Held m s A) (k : Held m t A) (hs : Present m s) (ht : Present m t) : s = t :=
  equal (k.2 s hs h.1) (lengthLe (h.2 t ht k.1))

/-- An activation of origin `A` is strand `s`'s: held by it, or that of a
completed strand it joins. -/
def Mine (m : Machine P) (s A : StrandId) : Prop :=
  Held m s A ∨ (∃ x, m.strand? s = some x ∧ A ∈ joined x.mode) ∧ CompletedIn m A

/-- Two separated strands that have not completed. -/
structure Two (c : C) (env : Env) (m : Machine P) (s t : StrandId) (x y : Strand P) : Prop where
  reach : Reaches c env (Machine.start c) m
  rows : RowsStayLocalIn c env m
  ne : s ≠ t
  sides : Sides m s t
  left : m.strand? s = some x
  right : m.strand? t = some y
  going : x.completed = false
  going' : y.completed = false

theorem Two.symm (T : Two c env m s t x y) : Two c env m t s y x :=
  ⟨T.reach, T.rows, T.ne.symm, T.sides.symm, T.right, T.left, T.going', T.going⟩

/-- No completed strand is above either. -/
theorem Two.unfinished (T : Two c env m s t x y) (done : CompletedIn m A) : ¬ A <+: t := by
  intro pre
  obtain ⟨z, look, done⟩ := done
  have := PlacesAbove.completedBelow T.rows T.reach look done y T.right pre
  rw [T.going'] at this
  cases this

/-- No activation is both strands'. -/
theorem Two.apart (T : Two c env m s t x y) (a : Mine m s A) (b : Mine m t A) : False := by
  have there : CompletedIn m A → Present m A := fun ⟨z, look, _⟩ => ⟨z, look⟩
  rcases a with a | ⟨⟨_, la, ja⟩, da⟩ <;> rcases b with b | ⟨⟨_, lb, jb⟩, db⟩
  · exact T.ne (a.one b ⟨x, T.left⟩ ⟨y, T.right⟩)
  · exact T.symm.unfinished db (a.2 A (there db) (self _))
  · exact T.unfinished da (b.2 A (there da) (self _))
  · exact T.ne (StepKeeps.kidsApart T.reach la lb (List.mem_append_right _ ja) (List.mem_append_right _ jb))

/-- An activation above the origin the one strand runs in, on its side of
each context, is not the other's. -/
theorem Two.near (T : Two c env m s t x y) (a : Mine m s A) (pre : A <+: m.originOf t)
    (iso : ∀ d, d ≠ [] → IsContext m d → (d <+: t ↔ d <+: A)) : False := by
  have own := ownerOf T.reach T.right
  rcases a with a | ⟨_, done⟩
  · have sub : s <+: t := own.longest s ⟨x, T.left⟩ (chain a.1 pre)
    rcases T.sides.apart with ⟨d, ne, context, sep⟩ | ⟨w, v, ⟨k, k', hk, hk', tk, tk', origin, site, index⟩, p, p'⟩
    · obtain ⟨z, look, no⟩ := context
      exact sep ⟨fun h => chain h sub, fun h => a.2 d ⟨z, look⟩ ((iso d ne ⟨z, look, no⟩).mp h)⟩
    · obtain ⟨o', i, j, rfl, rfl, no⟩ := taken_edges T.reach hk hk' tk tk' origin site index
      exact no (one_edge (chain p sub) p')
  · obtain ⟨z, look, _⟩ := id done
    exact T.unfinished done (own.longest A ⟨z, look⟩ pre)

/-! ## One of the two steps -/

/-- Strand `t`, with the record `y` at `m`, steps at `m`, and takes the step
of `src` from `u`, a machine like `m` or one a step later, to `v`. -/
structure Stepping (c : C) (env : Env) (m : Machine P) (t : StrandId) (y : Strand P) (src : StepSource)
    (u v : Machine P) : Prop where
  reach : Reaches c env (Machine.start c) m
  look : m.strand? t = some y
  joins : y.pending = [] → ∀ i ∈ joined y.mode, CompletedIn m i
  keeps : Keeps m u
  reachU : Reaches c env (Machine.start c) u
  same : u.strand? t = m.strand? t
  concerns : src.concerns = t
  step : stepAt c env u src = some v
  live : src ≠ .terminate
  rows : RowsStayLocalIn c env v

/-- A strand that steps has joined each strand it was to join. -/
theorem joinsDone (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (live : src ≠ .terminate) (look : m.strand? src.concerns = some y) (owes : y.pending = []) :
    ∀ i ∈ joined y.mode, CompletedIn m i := by
  intro i hi
  have recorded := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  have joins : y.mode.joins i = true := by
    cases mode : y.mode with
    | joining ids cells next =>
      rw [mode] at hi
      exact List.contains_iff_mem.mpr hi
    | _ =>
      rw [mode] at hi
      cases hi
  obtain ⟨z, hz⟩ := (everyone reach _ y look).kids i (List.mem_append_right _ hi)
  exact ⟨z, hz, (StrandTrace.joinsFirst recorded step live look owes joins).1 z hz⟩

theorem Compares.mine {k : Counts} (reach : Reaches c env (Machine.start c) m) (look : m.strand? s = some x)
    (joins : x.pending = [] → ∀ i ∈ joined x.mode, CompletedIn m i)
    (h : Compares m x (m.originOf s) k act) : Mine m s act.1 := by
  have own := ownerOf reach look
  rcases h with h | ⟨owes, i, hi, rfl⟩ | ⟨e, _⟩ | ⟨i, lo, _, rfl⟩
  · exact .inl (.of_owner ((everyone reach s x look).owner act h))
  · exact .inr ⟨⟨x, look, hi⟩, joins owes i hi⟩
  · rw [e]
    exact .inl (.of_owner own)
  · refine .inl (.fresh own ?_)
    rintro ⟨z, hz⟩
    rw [FrameSample.freshStrand (FrameStep.inv_reaches reach (FrameStep.inv_start c)) _ lo] at hz
    cases hz

theorem kind_mono {N N' : StrandId → Prop} (more : ∀ z, N z → N' z) {k : EvKind} (h : Kind N o ids k) :
    Kind N' o ids k := by
  cases k with
  | access => exact h
  | refBind => exact fun a name eq =>
      ⟨(h a name eq).1.imp id fun h => ⟨h.1, more _ h.2⟩, (h a name eq).2⟩
  | scopeEnd => exact h
  | start => exact ⟨h.1, more _ h.2⟩
  | join => exact h
  | _ => trivial

namespace Stepping

variable (S : Stepping c env m t y src u v)
include S

theorem origin : u.originOf t = m.originOf t := by
  unfold Machine.originOf
  rw [S.same]

/-- What the step's events name, in the terms of `m`. -/
theorem kinds : ∃ ids, (∀ e ∈ stepEvents u v, Kind (fun z => ¬ Present m z) (m.originOf t) ids e.kind ∨
      Handed (m.originOf t) (stepEvents u v) e) ∧
    ∀ i ∈ ids, i ∈ joined y.mode ∧ CompletedIn m i ∧ ∃ q, i = m.originOf t ++ [q] := by
  obtain ⟨ids, made, edges⟩ := PlacesAbove.named S.reachU S.step S.rows
  rw [S.concerns, S.origin] at made
  refine ⟨ids, fun e he => ?_, fun i hi => ?_⟩
  · have fine := made.events he
    have more : ∀ z, ¬ Present u z → ¬ Present m z := by
      rintro z no ⟨st, look⟩
      obtain ⟨st', look', _⟩ := S.keeps.records _ _ look
      exact no ⟨st', look'⟩
    exact fine.imp (kind_mono more) id
  · obtain ⟨y', look, mem, owes, q, _⟩ := edges i hi
    rw [S.concerns, S.same, S.look] at look
    cases look
    rw [S.concerns, S.origin] at q
    exact ⟨mem, S.joins owes i mem, q⟩

/-- An activation the step compares is its strand's. -/
theorem compared (h : act ∈ u.stepActs v src.concerns) : Mine m t act.1 := by
  have look : u.strand? src.concerns = some y := by rw [S.concerns, S.same, S.look]
  have cx := IndependentReads.compares S.step look h
  unfold Compares at cx
  rw [S.concerns, S.origin] at cx
  rcases cx with h | h | h
  · exact Compares.mine (k := {}) S.reach S.look S.joins (Or.inl h)
  · exact Compares.mine (k := {}) S.reach S.look S.joins (Or.inr (Or.inl h))
  · have own := ownerOf S.reach S.look
    rcases h with ⟨e, _⟩ | ⟨i, lo, _, rfl⟩
    · rw [e]
      exact .inl (.of_owner own)
    · refine .inl (.fresh own ?_)
      rintro ⟨z, hz⟩
      obtain ⟨z', hz', _⟩ := S.keeps.records _ _ hz
      rw [FrameSample.freshStrand (FrameStep.inv_reaches S.reachU (FrameStep.inv_start c)) _ lo] at hz'
      cases hz'

/-- So is each whose scope the step ends. -/
theorem scope (he : e ∈ stepEvents u v) {rs : List Root} (kind : e.kind = .scopeEnd rs) {r : Root}
    (hr : r ∈ rs) : ∃ (act : ActId) (name : String), r = .binding act name ∧ Mine m t act.1 := by
  obtain ⟨ids, made, edges⟩ := S.kinds
  have fine := (made e he).resolve_right fun ⟨_, _, _, _, bound, _⟩ => by rw [kind] at bound; cases bound
  rw [kind] at fine
  obtain ⟨act, name, eq, home⟩ := fine r hr
  refine ⟨act, name, eq, ?_⟩
  rcases home with own | child
  · rw [own]
    exact .inl (.of_owner (ownerOf S.reach S.look))
  · obtain ⟨mem, done, _⟩ := edges _ child
    exact .inr ⟨⟨y, S.look, mem⟩, done⟩

/-- A strand the step starts was not there. -/
theorem starts (he : e ∈ stepEvents u v) {z : StrandId} (kind : e.kind = .start z) : ¬ Present m z := by
  obtain ⟨ids, made, _⟩ := S.kinds
  have fine := (made e he).resolve_right fun ⟨_, _, _, _, bound, _⟩ => by rw [kind] at bound; cases bound
  rw [kind] at fine
  exact fine.2

/-- A strand the step joins had completed. -/
theorem ends (he : e ∈ stepEvents u v) {z : StrandId} (kind : e.kind = .join z) : CompletedIn m z := by
  obtain ⟨ids, made, edges⟩ := S.kinds
  have fine := (made e he).resolve_right fun ⟨_, _, _, _, bound, _⟩ => by rw [kind] at bound; cases bound
  rw [kind] at fine
  exact (edges z fine).2.1

/-- No event of the step names a binding of an activation of the other
strand. -/
theorem foreign (T : Two c env m s t x y) (values : StartArgsAreValues c) (he : e ∈ stepEvents u v)
    (a : Mine m s act.1) : ¬ e.names (.binding act name) := by
  intro names
  obtain ⟨ids, made, edges⟩ := S.kinds
  -- A binding above that takes a reference is one an access of the step names.
  suffices ∀ e ∈ stepEvents u v, e.names (.binding act name) → (∀ r ts b, e.kind ≠ .refBind r ts b) ∨
      Kind (fun z => ¬ Present m z) (m.originOf t) ids e.kind → False by
    rcases made e he with fine | ⟨a', n', _, _, kind, _, _, d, there, acc, access, root⟩
    · exact this e he names (.inr fine)
    · unfold Event.names at names
      rw [kind] at names
      cases names
      refine this d there ?_ (.inl fun _ _ _ h => by rw [access] at h; cases h)
      unfold Event.names
      rw [access]
      exact root
  intro e he names plain
  have fine : Kind (fun z => ¬ Present m z) (m.originOf t) ids e.kind :=
    plain.elim (fun plain => (made e he).resolve_right fun ⟨_, _, _, _, bound, _⟩ => plain _ _ _ bound) id
  have own := ownerOf S.reach S.look
  have child : act.1 ∈ ids → False := fun h =>
    T.apart a (.inr ⟨⟨y, S.look, (edges _ h).1⟩, (edges _ h).2.1⟩)
  unfold Event.names at names
  split at names
  · rename_i acc kind
    rw [kind] at fine
    have iso : ∀ d, d ≠ [] → IsContext m d → (d <+: t ↔ d <+: act.1) := by
      rintro d ne ⟨z, look, no⟩
      obtain ⟨z₁, look₁, same₁, _⟩ := S.keeps.records _ _ look
      obtain ⟨z₂, look₂, same₂, _⟩ := (keepsStep S.reachU S.step S.live).records _ _ look₁
      have mem : e ∈ v.trace.toList := by
        rw [StepSquare.traced S.reachU S.step]
        exact List.mem_append_right _ he
      have strand : e.strand = t := by
        rcases StepEvents.source S.step he with ⟨own, _⟩ | ⟨_, w, other⟩
        · exact own.trans S.concerns
        · rw [kind] at other
          cases other
      have one := startedStrandIsolated C P c env v values (S.reachU.tail S.step) S.rows d e acc act.1 act.2 name
        ne ⟨z₂, look₂, (same₂.member.trans same₁.member).trans no⟩ mem kind names
      rwa [strand] at one
    rcases fine with here | ⟨i, hi, below⟩
    · exact T.near a (here act name names) iso
    · have pre := below act name names
      obtain ⟨_, _, q, rfl⟩ := edges i hi
      rcases lastChild pre with sub | eq
      · exact T.near a sub iso
      · exact child (by rw [eq]; exact hi)
  · rename_i kind
    rw [kind] at fine
    rcases (fine act name names).1 with eq | ⟨⟨i, eq⟩, absent⟩
    · exact T.apart a (by rw [eq]; exact .inl (.of_owner own))
    · rw [eq] at a absent
      exact T.apart a (.inl (.fresh own absent))
  · rename_i kind
    rw [kind] at fine
    obtain ⟨act', name', eq, home⟩ := fine _ names
    cases eq
    rcases home with eq | mem
    · exact T.apart a (by rw [eq]; exact .inl (.of_owner own))
    · exact child mem
  · exact names

end Stepping

end Kernel.ForeignNames
