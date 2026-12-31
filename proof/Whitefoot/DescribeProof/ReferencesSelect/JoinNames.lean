module

import all Init.Data.ToString.Extra
public import Whitefoot.DescribeProof.TakenFrom
public import Whitefoot.TypeProof.BoundaryDecode

/-!
# A join's name and the function it is in

Terminal joins use the destination and intermediate joins use the tagged read slot. The
name is one point's within a function (`join_one`): a position's text is its
numbers between brackets, so it says where it ends (`shown_inj`). Two functions can
each have a join of one name. What a run of an activation took at a name is of
the activation's function, since a point takes its state from points of its own
function alone (`incoming_fn`, `next_fn`).
-/

@[expose] public section


namespace Kernel.DescribeProof.ReferencesSelect

open L3 (digits_toList)
open _root_.Kernel.DescribeProof.Formed _root_.Kernel.DescribeProof.RootsLive

/-! ## The text of a position -/

theorem split_digits : ∀ {a b u v : List Char}, (∀ c ∈ a, c.isDigit = true) → (∀ c ∈ b, c.isDigit = true) →
    (∀ c, u.head? = some c → c.isDigit = false) → (∀ c, v.head? = some c → c.isDigit = false) →
    a ++ u = b ++ v → a = b ∧ u = v
  | [], [], _, _, _, _, _, _, h => ⟨rfl, h⟩
  | [], y :: ys, u, v, _, hb, hu, _, h => by
    have h : u = y :: (ys ++ v) := h
    have digit := hb y List.mem_cons_self
    rw [hu y (by rw [h]; rfl)] at digit
    cases digit
  | x :: xs, [], u, v, ha, _, _, hv, h => by
    have h : x :: (xs ++ u) = v := h
    have digit := ha x List.mem_cons_self
    rw [hv x (by rw [← h]; rfl)] at digit
    cases digit
  | x :: xs, y :: ys, _, _, ha, hb, hu, hv, h => by
    obtain ⟨same, rest⟩ := List.cons.inj h
    obtain ⟨eq, more⟩ := split_digits (fun c hc => ha c (List.mem_cons_of_mem _ hc))
      (fun c hc => hb c (List.mem_cons_of_mem _ hc)) hu hv rest
    exact ⟨by rw [same, eq], more⟩

/-- The text of a position after its first number. -/
def listed : SPos → List Char
  | [] => [']']
  | x :: rest => ',' :: ' ' :: ((toString x).toList ++ listed rest)

/-- The text of a position. -/
def shown : SPos → List Char
  | [] => ['[', ']']
  | x :: rest => '[' :: ((toString x).toList ++ listed rest)

theorem fold_text : ∀ (l : List Nat) (s : String),
    (l.foldl (fun l r => l ++ ", " ++ toString r) s).toList ++ [']'] = s.toList ++ listed l
  | [], _ => rfl
  | x :: l, s => by
    rw [List.foldl_cons, fold_text l, String.toList_append, String.toList_append,
      show ", ".toList = [',', ' '] by decide, List.append_assoc, List.append_assoc]
    rfl

theorem shown_eq (pos : SPos) : (toString pos).toList = shown pos := by
  show (List.toString pos).toList = shown pos
  match pos with
  | [] =>
    rw [show List.toString ([] : SPos) = "[]" from rfl, show "[]".toList = ['[', ']'] by decide]
    rfl
  | [x] =>
    rw [show List.toString [x] = "[" ++ toString x ++ "]" from rfl, String.toList_append, String.toList_append,
      show "[".toList = ['['] by decide, show "]".toList = [']'] by decide]
    rfl
  | x :: y :: rest =>
    have shape : (List.toString (x :: y :: rest)).toList =
        (List.foldl (fun l r => l ++ ", " ++ toString r) ("[" ++ toString x) (y :: rest)).toList ++ [']'] := by
      simp only [List.toString, String.toList_push]
    rw [shape, fold_text, String.toList_append, show "[".toList = ['['] by decide]
    rfl

theorem listed_head (xs : SPos) (u : List Char) : ∀ c, (listed xs ++ u).head? = some c → c.isDigit = false := by
  intro c h
  cases xs with
  | nil =>
    have h : some ']' = some c := h
    cases h
    decide
  | cons x xs =>
    have h : some ',' = some c := h
    cases h
    decide

theorem listed_inj : ∀ (xs ys : SPos) {u v : List Char}, listed xs ++ u = listed ys ++ v → xs = ys ∧ u = v
  | [], [], _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, h => absurd (List.cons.inj h).1 (by decide)
  | _ :: _, [], _, _, h => absurd (List.cons.inj h).1 (by decide)
  | x :: xs, y :: ys, u, v, h => by
    have rest : ((toString x).toList ++ listed xs) ++ u = ((toString y).toList ++ listed ys) ++ v :=
      (List.cons.inj (List.cons.inj h).2).2
    rw [List.append_assoc, List.append_assoc] at rest
    obtain ⟨number, more⟩ := split_digits (digits_toList x) (digits_toList y) (listed_head xs u) (listed_head ys v) rest
    obtain ⟨tail, last⟩ := listed_inj xs ys more
    exact ⟨by rw [repr_of_toList number, tail], last⟩

theorem number_text (x : Nat) : (toString x).toList ≠ [] := fun h =>
  Nat.repr_ne_empty (String.toList_injective (h : x.repr.toList = "".toList))

theorem shown_inj : ∀ (xs ys : SPos) {u v : List Char}, shown xs ++ u = shown ys ++ v → xs = ys ∧ u = v
  | [], [], _, _, h => ⟨rfl, (List.cons.inj (List.cons.inj h).2).2⟩
  | [], y :: ys, u, v, h => by
    have rest : [] ++ (']' :: u) = ((toString y).toList ++ listed ys) ++ v := (List.cons.inj h).2
    rw [List.append_assoc] at rest
    have number := (split_digits (fun _ h => by cases h) (digits_toList y) (listed_head [] u) (listed_head ys v) rest).1
    exact absurd number.symm (number_text y)
  | x :: xs, [], u, v, h => by
    have rest : ((toString x).toList ++ listed xs) ++ u = [] ++ (']' :: v) := (List.cons.inj h).2
    rw [List.append_assoc] at rest
    have number := (split_digits (digits_toList x) (fun _ h => by cases h) (listed_head xs u) (listed_head [] v) rest).1
    exact absurd number (number_text x)
  | x :: xs, y :: ys, u, v, h => by
    have rest : ((toString x).toList ++ listed xs) ++ u = ((toString y).toList ++ listed ys) ++ v := (List.cons.inj h).2
    rw [List.append_assoc, List.append_assoc] at rest
    obtain ⟨number, more⟩ := split_digits (digits_toList x) (digits_toList y) (listed_head xs u) (listed_head ys v) rest
    obtain ⟨tail, last⟩ := listed_inj xs ys more
    exact ⟨by rw [repr_of_toList number, tail], last⟩

/-- A join's name gives the position and the phase of its point. -/
theorem joinName_inj {p q : SPos} {m n : Nat} (h : s!"J{p}.{m}" = s!"J{q}.{n}") : p = q ∧ m = n := by
  have text := congrArg String.toList h
  change ("J" ++ toString p ++ "." ++ toString m).toList = ("J" ++ toString q ++ "." ++ toString n).toList at text
  simp only [String.toList_append, List.append_assoc, shown_eq p, shown_eq q] at text
  obtain ⟨position, rest⟩ := shown_inj p q (List.append_cancel_left text)
  exact ⟨position, repr_of_toList (List.append_cancel_left rest)⟩

/-! ## The point of a join -/

section Function

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)}

/-- Some edge arrives at a point `joinedOf` makes an entry of. -/
theorem joined_arrives {chains : List (EdgeChain σ)} {t : SourcePt} {r} (h : joinedOf prm src f chains t = some r) :
    ∃ c ∈ chains, c.1.dst = t := by
  refine Classical.byContradiction fun no => ?_
  have nothing : joinedOf prm src f chains t = none := by
    unfold joinedOf
    dsimp only
    rw [List.filter_eq_nil_iff.2 ?_]
    rintro ⟨e, vs, last, hdr⟩ hc is
    have is : (e.dst == t && hdr.isNone) = true := is
    rw [Bool.and_eq_true, beq_iff_eq] at is
    exact no ⟨_, hc, is.1⟩
  rw [nothing] at h
  cases h

theorem joined_name {chains : List (EdgeChain σ)} {t : SourcePt} {r} (h : joinedOf prm src f chains t = some r)
    {j : String} {fork : SPt} {ins : List (SPt × List (Act σ))} (is : r.1.2 = .join j fork ins) :
    j = s!"J{t.pos}.{t.phase}" := by
  unfold joinedOf at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    cases is
  · split at h
    · cases h
      simp only [Into.join.injEq] at is
      exact is.1.symm
    · cases h

/-- A join is named by its machine destination or by its intermediate slot. -/
theorem join_made {sig : EntrySig σ} (entry : sp.entry f = some sig) {y : SPt} {j : String} {fork : SPt}
    {ins : List (SPt × List (Act σ))} (mem : (y, .join j fork ins) ∈ (buildFn prm sp src f settled).table) :
    (∃ t : SourcePt, y = SPt.of t ∧ t.caller = none ∧ j = s!"J{t.pos}.{t.phase}") ∨
      j = s!"I{y.phase :: y.pos}.{y.tag}" := by
  rcases table_cases entry mem with ⟨_, eq⟩ | mem | ⟨_, _, _, eq⟩ | edgeRow | ⟨q, part, _, found, mem⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, he, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩⟩
  · cases eq
  · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) _ _ _ _ _ mem
    cases eq
  · cases eq
  · exact .inr (staged_join entry edgeRow).1
  · obtain ⟨_, _, _, _, _, shape, _⟩ := headerPart_whole found
    rw [shape] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with same | mem
      · cases same
      · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" _ _ _ mem
        cases eq
    · cases List.mem_singleton.1 mem
  · obtain ⟨c, hc, dst⟩ := joined_arrives found
    obtain ⟨e, he, edge, _⟩ := distinct_origin prm sp src f hc
    rw [edge] at dst
    have key := joined_key _ _ _ _ found
    rw [eq] at key
    exact .inl ⟨t, key, dst ▸ (live_arrives prm sp src f e he).2.2.1, joined_name found (by rw [eq])⟩
  · cases eq
  · cases eq

end Function

section Source

variable {R : Reader} {src : SourceProgram}

theorem join_point (reads : R.Reads src) {q : SPt} {j : String} {fork : SPt}
    {ins : List (SPt × List (Act (R.setting src)))} (into : SymCode.into (R.symbolic src) q = .join j fork ins) :
    (∃ t : SourcePt, q = SPt.of t ∧ t.caller = none ∧ j = s!"J{t.pos}.{t.phase}") ∨
      j = s!"I{q.phase :: q.pos}.{q.tag}" := by
  obtain ⟨g, hg, _, mem⟩ := in_function reads into (by intro h; cases h)
  obtain ⟨settled, table, _, _⟩ := part_nexts R src g
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  rw [table] at mem
  exact join_made entry mem

/-- Two joins of one function with one name are one. -/
theorem join_one (reads : R.Reads src) {p q : SPt} {j : String} {fork fork' : SPt}
    {ins ins' : List (SPt × List (Act (R.setting src)))} (one : SymCode.into (R.symbolic src) p = .join j fork ins)
    (two : SymCode.into (R.symbolic src) q = .join j fork' ins') (fn : p.fn = q.fn) : p = q := by
  have apart : ∀ (s : SourcePt) (v : SPt), s!"J{s.pos}.{s.phase}" ≠ s!"I{v.phase :: v.pos}.{v.tag}" := by
    intro s v eq
    have text := congrArg String.toList eq
    change ("J" ++ toString s.pos ++ "." ++ toString s.phase).toList =
      ("I" ++ toString (v.phase :: v.pos) ++ "." ++ v.tag).toList at text
    simp only [String.toList_append, show "J".toList = ['J'] by decide, show "I".toList = ['I'] by decide,
      List.cons_append] at text
    exact absurd (List.cons.inj text).1 (by decide)
  rcases join_point reads one with ⟨s, rfl, sc, named⟩ | named <;>
    rcases join_point reads two with ⟨t, rfl, tc, named'⟩ | named'
  · obtain ⟨pos, phase⟩ := joinName_inj (named.symm.trans named')
    rw [SPt.of_plain sc, SPt.of_plain tc] at fn ⊢
    have fn : s.fn = t.fn := fn
    rw [fn, pos, phase]
  · exact absurd (named.symm.trans named') (apart s q)
  · exact absurd (named'.symm.trans named) (apart t p)
  · have text := congrArg String.toList (named.symm.trans named')
    change ("I" ++ toString (p.phase :: p.pos) ++ "." ++ p.tag).toList =
      ("I" ++ toString (q.phase :: q.pos) ++ "." ++ q.tag).toList at text
    simp only [String.toList_append, List.append_assoc, shown_eq] at text
    obtain ⟨pos, tail⟩ := shown_inj _ _ (List.append_cancel_left text)
    have tag := String.toList_injective (List.append_cancel_left tail)
    cases p
    cases q
    rw [SPt.mk.injEq]
    exact ⟨fn, (List.cons.inj pos).2, (List.cons.inj pos).1, tag⟩

/-! ## The function of a transfer's points -/

/-- A point takes its state from points of its own function. -/
theorem incoming_fn (reads : R.Reads src) {p q : SPt} (h : p ∈ (SymCode.into (R.symbolic src) q).incoming) :
    p.fn = q.fn := by
  by_cases own : SymCode.into (R.symbolic src) q = .step q []
  · rw [own] at h
    have h : p ∈ [q] := h
    rw [List.mem_singleton.1 h]
  · obtain ⟨g, hg, fn, mem⟩ := in_function reads rfl own
    obtain ⟨settled, table, _, _⟩ := part_nexts R src g
    obtain ⟨sig, entry, _⟩ := reads.entry g hg
    rw [table] at mem
    exact ((incoming_named entry).1 _ mem h).trans fn.symm

/-- So does a loop's header from the ends of its passages. -/
theorem next_fn (reads : R.Reads src) {p q : SPt} {acts : List (Act (R.setting src))}
    (next : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) : p.fn = q.fn := by
  obtain ⟨ins, mem, input⟩ := next_listed next
  rw [symbolic_nexts] at mem
  obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨settled, _, _, nexts⟩ := part_nexts R src g
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  rw [nexts] at mem
  have fn := (incoming_named entry).2 ins mem (List.mem_map.2 ⟨_, input, rfl⟩)
  rw [buildFn_nexts _ _ _ g settled entry] at mem
  obtain ⟨part, hp, eq⟩ := List.mem_map.1 mem
  obtain ⟨x, _, found⟩ := List.mem_filterMap.1 hp
  obtain ⟨_, _, _, _, _, _, at', _⟩ := headerPart_whole found
  have key : part.2.1.1 = q := congrArg Prod.fst eq
  rw [key] at at'
  rw [fn, show q = headerPt g x from at']

theorem step_fn (reads : R.Reads src) {p q : SPt} {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (step : SymStep (R.symbolic src) (R.derives src) p a before q b after) : p.fn = q.fn := by
  cases step with
  | step _ _ acts st _ _ _ _ into _ _ => exact incoming_fn reads (by rw [into]; exact List.mem_cons_self)
  | join _ j fork inputs i _ acts st _ _ _ _ into input _ _ =>
    exact incoming_fn reads (by rw [into]; exact List.mem_map_of_mem (f := Prod.fst) (List.mem_of_getElem? input))
  | headerEnter _ _ acts h st _ _ _ _ into _ _ => exact incoming_fn reads (by rw [into]; exact List.mem_cons_self)
  | headerNext _ _ e acts eacts h st est _ _ _ _ into next _ _ _ => exact next_fn reads next
  | invariant _ _ acts inv site st _ _ _ _ into _ _ =>
    exact incoming_fn reads (by rw [into]; exact List.mem_cons_self)

theorem return_fn (reads : R.Reads src) {p q : SPt} {a a1 a2 b : ArrivalAt (R.setting src)}
    {before args after : SValuation → Prop}
    (back : SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after) : p.fn = q.fn := by
  obtain ⟨_, _, _, into⟩ := return_into back
  exact incoming_fn reads (by rw [into]; exact List.mem_cons_self)

end Source

end Kernel.DescribeProof.ReferencesSelect
