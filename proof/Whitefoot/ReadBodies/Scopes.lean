module

public import Whitefoot.ReadBodies.Releases

/-!
# Checking the scopes of numbered bodies from their events

Compare each incoming edge to the scope computed at the destination.
This also tests the first forward predecessor, whose names a meet could
otherwise discard. No derivation answers enter the event pass.
-/

@[expose] public section

namespace Kernel.ReadBodies

variable {Ty : Type} [DecidableEq Ty]

private theorem fold_scope {α : Type} (step : Life → α → Life) (x : String)
    (keeps : ∀ s a, x ∈ s.scope → x ∈ (step s a).scope) (xs : List α) (s : Life)
    (bound : x ∈ s.scope) : x ∈ (xs.foldl step s).scope := by
  induction xs generalizing s with
  | nil => exact bound
  | cons a xs ih => exact ih _ (keeps s a bound)

private theorem bind_scope (x : String) (s : Life) (y : String) (h : x ∈ s.scope) :
    x ∈ (s.bind y).scope := by
  unfold Life.bind
  dsimp only
  split
  · exact h
  · exact List.mem_append_left _ h

private theorem use_scope (b : Body Ty) (x : String) (s : Life) (l : Leaf Ty) (h : x ∈ s.scope) :
    x ∈ (s.use b l).scope := by
  unfold Life.use
  split
  · split <;> exact h
  · exact h

private theorem arg_scope (b : Body Ty) (x : String) (s : Life) (a : Arg Ty) (h : x ∈ s.scope) :
    x ∈ (s.arg b a).scope := by
  cases a with
  | own l => exact use_scope b x s l h
  | ref => exact h

/-- Only an explicit exit of this name can remove a saved binding.
In particular moving it into a call and receiving another result preserve
its scope, independently of the liveness of either value. -/
theorem Life.step_keeps (b : Body Ty) (s : Life) (x : String) (ev : Ev Ty)
    (bound : x ∈ s.scope) (keep : ∀ ss, ev = .scopeExit ss → x ∉ ss.flatten) :
    x ∈ (s.step b ev).scope := by
  have uses := fun ls => fold_scope (Life.use b) x (use_scope b x) ls s bound
  have args := fun as_ => fold_scope (Life.arg b) x (arg_scope b x) as_ s bound
  cases ev <;> simp only [Life.step]
  case scopeExit ss =>
    exact List.mem_filter.mpr ⟨bound, by simp [keep ss rfl]⟩
  case assign p v =>
    have h := uses v.leaves
    unfold Life.assign
    split
    · split
      · exact h
      · split
        · exact bind_scope x _ _ h
        · exact h
    · exact h
  case call => exact fold_scope Life.bind x (bind_scope x) _ _ (args _)
  case select | destructure =>
    exact fold_scope (fun s (a : String × Nat) => s.bind a.1) x
      (fun s a => bind_scope x s a.1) _ _ (use_scope b x s _ bound)
  case close => exact bind_scope x _ _ (use_scope b x s _ bound)
  case init | share => exact bind_scope x _ _ (uses _)
  case ret | start => exact uses _
  case update => exact args _
  case pop | joinOne | input | handle => exact bind_scope x _ _ bound
  all_goals exact bound

theorem Life.events_keep (b : Body Ty) (s : Life) (x : String) (evs : List (Ev Ty))
    (bound : x ∈ s.scope) (keep : ∀ ss, Ev.scopeExit ss ∈ evs → x ∉ ss.flatten) :
    x ∈ (evs.foldl (Life.step b) s).scope := by
  induction evs generalizing s with
  | nil => exact bound
  | cons e es ih =>
    exact ih _ (s.step_keeps b x e bound fun ss eq => keep ss (List.mem_cons.mpr (.inl eq.symm)))
      fun ss mem => keep ss (.tail _ mem)

/-- From the initialization emitted by a saving row to any subsequent
point before the binding exits. The prefix may include earlier saves and
the suffix may contain calls that consume the saved value. -/
theorem Life.saved_in_scope (b : Body Ty) (s : Life) (x : String) (v : Src Ty)
    (before after : List (Ev Ty))
    (keep : ∀ ss, Ev.scopeExit ss ∈ after → x ∉ ss.flatten) :
    x ∈ ((before ++ .init x v :: after).foldl (Life.step b) s).scope := by
  rw [List.foldl_append, List.foldl_cons]
  refine Life.events_keep b _ x after ?_ keep
  simp only [Life.step, Life.bind]
  split
  · next h => exact List.contains_iff_mem.mp h
  · exact List.mem_append_right _ (List.mem_singleton_self _)

/-- The release query stops before the first exit. All the bindings at
entry, including operands spent by the row, are still in its scope. -/
theorem ReadBody.leaving_scope {b : ReadBody Ty} {j : Nat} {s : Life}
    {st : AState Ty} {ss : List (List String)}
    (enter : (b.life.ins[j]?).bind id = some s)
    (leave : b.leaving j = some (st, ss)) : s.scope ⊆ st.scope := by
  unfold ReadBody.leaving at leave
  cases node : b.body.nodes[j]? with
  | none => rw [node] at leave; cases leave
  | some n =>
    rw [node, enter] at leave
    cases leave
    intro x bound
    apply Life.events_keep b.body s x (n.evs.takeWhile (!·.isScopeExit)) bound
    intro scopes mem
    have h := List.all_eq_true.mp
      (List.all_takeWhile (p := fun ev : Ev Ty => !ev.isScopeExit) (l := n.evs)) _ mem
    cases h

omit [DecidableEq Ty] in
/-- Ending a binding after its value has moved cannot request a second
release, even when several nested scopes leave on the same edge. -/
theorem spent_not_released (b : Body Ty) (st : AState Ty) (ss : List (List String))
    {x : String} (dead : x ∉ st.live) (t : Ty) : (x, t) ∉ edgeReleases b st ss := by
  intro member
  obtain ⟨_, _, atScope⟩ := List.mem_flatMap.mp member
  obtain ⟨y, _, released⟩ := List.mem_filterMap.mp atScope
  split at released
  · split at released
    · rename_i live
      have eq := congrArg Prod.fst (Option.some.inj released)
      change y = x at eq
      subst y
      exact dead (List.contains_iff_mem.mp live)
    · cases released
  · cases released

/-- Before removing the phase-four continuation, the reader has checked
the releases of the entire edge, including the surrounding scopes. -/
theorem ReadBody.direct_iff (b : ReadBody Ty) (j : Nat) (evs : List (Ev Ty)) :
    (j, evs) ∈ b.directReturns ↔ (j, evs) ∈ b.direct ∧
      ∃ st ss, b.leaving j = some (st, ss) ∧ edgeReleases b.body st ss = [] := by
  rw [ReadBody.directReturns, List.mem_filter]
  change (_ ∧ (b.leaving j).any (fun (s, scopes) => (edgeReleases b.body s scopes).isEmpty) = true) ↔ _
  cases h : b.leaving j with
  | none => simp
  | some pair =>
    obtain ⟨st, ss⟩ := pair
    simp [List.isEmpty_iff]
    intro _
    constructor
    · exact fun empty => ⟨st, ss, ⟨rfl, rfl⟩, empty⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, empty⟩
      exact empty

private theorem bind_ok {ε α β : Type} {x : Except ε α} {g : α → Except ε β} {b : β}
    (h : (x >>= g) = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem map_error_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error => cases h
  | ok => cases h; rfl

theorem number_life {applies : Ev Ty → Bool} {f : SourceFn} {sig : Body Ty} {pts : Drafts Ty} {m : Made Ty} {b : ReadBody Ty}
    (numbered : number applies f sig pts m = .ok b) : b.life = lifeOf b.body := by
  unfold number at numbered
  obtain ⟨_, _, nodes⟩ := bind_ok numbered
  obtain ⟨_, _, result⟩ := bind_ok nodes
  cases result
  rfl

/-- The first numbering supplies the release queries selecting direct
returns. The final pass computes scope anew over the retained points. -/
theorem readBody_passes {inp : Inputs Ty} {f : SourceFn} {place : Placing Ty} {b : ReadBody Ty}
    (read : readBody inp f place = .ok b) :
    b.life = lifeOf b.body ∧ ∃ sig pts m kept,
      readDrafts inp f place = .ok (sig, pts, m) ∧ number inp.appliesRow f sig pts m = .ok kept ∧
      kept.life = lifeOf kept.body ∧ number inp.appliesRow f sig (kept.returnsAtOnce pts) m = .ok b := by
  unfold readBody at read
  obtain ⟨⟨sig, pts, m⟩, drafts, numbered⟩ := bind_ok read
  obtain ⟨kept, first, last⟩ := bind_ok numbered
  have initial := map_error_ok first
  have final := map_error_ok last
  exact ⟨number_life final, sig, pts, m, kept, drafts, initial, number_life initial, final⟩

/-- A release lookup and the ownership analysis use the same numbered
body, even when the signature table also contains external functions. -/
theorem readBodies_part {inp : Inputs Ty} {place : Placing Ty} {r : ReadBodies Ty}
    {name : String} {b : ReadBody Ty} (read : readBodies inp place = .ok r)
    (part : (name, some b) ∈ r.parts) :
    b.body ∈ r.prog ∧ b.life = lifeOf b.body ∧
      ∃ f, inp.src.fn? name = some f ∧ readBody inp f place = .ok b := by
  dsimp only [readBodies] at read
  split at read
  · cases read
    obtain ⟨row, found, eq⟩ := List.mem_map.mp part
    obtain ⟨⟨n, sig⟩, member, rfl⟩ := List.mem_map.mp found
    change (n, ((inp.src.fn? n).map (readBody inp · place)).bind (·.toOption)) = (name, some b) at eq
    have sameName : n = name := congrArg Prod.fst eq
    subst n
    cases fn : inp.src.fn? name with
    | none => rw [fn] at eq; cases eq
    | some f =>
      cases body : readBody inp f place with
      | error =>
        rw [fn, Option.map_some, body] at eq
        cases eq
      | ok actual =>
        have sameBody : some actual = some b := by
          rw [fn, Option.map_some, body] at eq
          exact congrArg Prod.snd eq
        cases Option.some.inj sameBody
        refine ⟨?_, (readBody_passes body).1, f, rfl, body⟩
        apply List.mem_map.mpr
        refine ⟨_, List.mem_map.mpr ⟨(name, sig), member, rfl⟩, ?_⟩
        simp only [fn, Option.map_some, body]
  · cases read

omit [DecidableEq Ty] in
private theorem nodes_part {r : ReadBodies Ty} {pt : SourcePt} {b : ReadBody Ty} {js : List Nat}
    (nodes : r.nodesOf pt = some (b, js)) : (pt.fn, some b) ∈ r.parts := by
  unfold ReadBodies.nodesOf at nodes
  obtain ⟨⟨name, part⟩, found, rest⟩ := Option.bind_eq_some_iff.mp nodes
  have matched := List.find?_some found
  have named : name = pt.fn := by simpa using matched
  subst name
  obtain ⟨actual, present, more⟩ := Option.bind_eq_some_iff.mp rest
  change part = some actual at present
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp more
  cases result
  subst part
  exact List.mem_of_find?_eq_some found

/-- The machine's remaining-field query uses the source phase itself.
Its release functions come from the very body assembled for ownership,
including when an ordinary second row asks other queries at phase zero. -/
theorem readBodies_remaining {inp : Inputs Ty} {place : Placing Ty} {r : ReadBodies Ty}
    {pt : SourcePt} {act : ActId} {ended : List String} {ws : List (Place × (Owned → List ObjId))}
    (read : readBodies inp place = .ok r)
    (remaining : (r.params inp.tc inp.prm).remaining pt act ended = some ws) :
    ∃ f b js, inp.src.fn? pt.fn = some f ∧ readBody inp f place = .ok b ∧
      b.body ∈ r.prog ∧ b.life = lifeOf b.body ∧ r.nodesOf pt = some (b, js) ∧
      ws.length = (savingReleases inp.tc b js).length ∧
      ∀ k : Nat, ws[k]? = (savingReleases inp.tc b js)[k]?.bind (savingWalk inp.tc act) := by
  change r.remaining inp.tc pt act = some ws at remaining
  obtain ⟨b, js, nodes, len, indexed⟩ := ReadBodies.remaining_ordered remaining
  obtain ⟨mem, life, f, fn, body⟩ := readBodies_part read (nodes_part nodes)
  exact ⟨f, b, js, fn, body, mem, life, nodes, len, indexed⟩

def eventScopes (tc : TypeCells Ty) (b : Body Ty) : Bool :=
  let life := lifeOf b
  (List.range b.nodes.length).all fun j =>
    let enter := ((life.ins[j]?).bind id).map Life.scope
    let edges := (preds b j ++ backPreds b j).all fun i =>
      ((life.outs[i]?).bind id).map Life.scope == enter
    let tail := match b.nodes[j]?, (life.outs[j]?).bind id with
      | some node, some o =>
        !node.tailCalls || o.live.all fun x =>
          match b.decl? x with
          | some (t, .own) => tc.primitive t
          | _ => true
      | _, _ => true
    edges && tail

omit [DecidableEq Ty] in
private theorem projected {xs : List (Option (AState Ty))} {ys : List (Option Life)}
    (h : xs.map (Option.map lifeIn) = ys) (i : Nat) :
    (ys[i]?).bind id = ((xs[i]?).bind id).map lifeIn := by
  rw [← h, List.getElem?_map]
  cases xs[i]? <;> rfl

omit [DecidableEq Ty] in
private theorem same {a b : AState Ty} (eq : a.scope = b.scope) : a.sameScope b = true := by
  simp [AState.sameScope, eq, List.all_eq_true]

/-- The event test is sufficient for every answer to the reference queries
for which ownership accepts the program. This applies to the final bodies,
including any rerun of numbering after direct returns are selected. -/
theorem scopes_of_events {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {r : ReadBodies Ty} (clean : checkOwnership tc pr r.prog = [])
    (events : r.prog.all (eventScopes tc) = true) :
    scopesClosed tc pr r.prog = true := by
  unfold scopesClosed
  apply List.all_eq_true.mpr
  intro fn hf
  cases hb : r.prog[fn]? with
  | none => rfl
  | some b =>
    have good := List.all_eq_true.mp events b (List.mem_of_getElem? hb)
    unfold checkOwnership at clean
    have one := List.flatMap_eq_nil_iff.mp clean fn hf
    simp only [hb, bodyOwnership, List.append_eq_nil_iff] at one
    obtain ⟨ins, outs⟩ := analyzeBody_life tc (pr fn) b one.1.1.1
    let pass := (analyzeBody tc (pr fn) b).pass
    let outAt := fun i : Nat => (pass.outs[i]?).bind id
    apply List.all_eq_true.mpr
    intro j hj
    obtain ⟨edges, tail⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good j hj)
    have incoming : ∀ i ∈ preds b j ++ backPreds b j, ∀ s, outAt i = some s →
        some s.scope = ((pass.ins[j]?).bind id).map AState.scope := by
      intro i hi s hs
      have eq := eq_of_beq (List.all_eq_true.mp edges i hi)
      rw [projected outs, projected ins] at eq
      change ((outAt i).map lifeIn).map Life.scope = _ at eq
      rw [hs] at eq
      simp only [Option.map_map] at eq
      exact eq
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · cases hs : (preds b j).filterMap outAt with
      | nil => rfl
      | cons s rest =>
        have agree : ∀ t ∈ s :: rest, some t.scope = ((pass.ins[j]?).bind id).map AState.scope := by
          intro t ht
          rw [← hs] at ht
          obtain ⟨i, hi, hit⟩ := List.mem_filterMap.mp ht
          exact incoming i (List.mem_append_left _ hi) t hit
        apply List.all_eq_true.mpr
        intro t ht
        exact same (Option.some.inj ((agree s (.head _)).trans (agree t (.tail _ ht)).symm))
    · cases he : (pass.ins[j]?).bind id with
      | none => rfl
      | some enter =>
        apply List.all_eq_true.mpr
        intro i hi
        change ((outAt i).map enter.sameScope).getD true = true
        cases ho : outAt i with
        | none => rfl
        | some t =>
          have eq := incoming i (List.mem_append_right _ hi) t ho
          rw [he, Option.map_some] at eq
          exact same (Option.some.inj eq.symm)
    · dsimp only
      rw [projected outs] at tail
      generalize b.nodes[j]? = node at tail ⊢
      generalize (analyzeBody tc (pr fn) b).pass.outs[j]?.bind id = state at tail ⊢
      cases node <;> cases state <;> exact tail

end Kernel.ReadBodies
