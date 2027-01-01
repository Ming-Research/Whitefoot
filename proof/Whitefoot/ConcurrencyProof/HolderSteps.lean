module

public import Whitefoot.ConcurrencyProof.EndingSteps
public import Whitefoot.ConcurrencyProof.HandleHolders
public import Whitefoot.ConcurrencyProof.HandleLeaves
public import Whitefoot.ConcurrencyProof.HandleMoves

/-! # What one step does around a creation and the ends of handles (#1950)

The proof of `HoldersKeepOrder` follows a handle through one step. This module
holds the facts of the step it uses:

* the row that creates an object, and what it writes (`Creation`); an event
  before a use of the step is before a leading use of it, since what happens
  before an event after the creation, or after the step's first completion of
  a statement, happens before that one too (`lead_before`); and right after the creation the place it wrote is the only
  holder of the handle (`sole_holder`);
* the events of a step that ends handles: an end comes after every leading use
  of the step (`ending_last`);
* no step puts a handle in the word of a one-word cell (`word_next`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace HolderOrder

open HandleOrder StepUses
open HandleSteps (In Placid)
open StrandTrace (inside mem_events at_append)
open StrandOrder (same_hb)

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource}
  {i j k l q : Nat} {a b d e : Event} {o w : ObjId} {s : StrandId} {x : Strand P} {ks ls : List EvKind}

/-! ## The events of a step by their kinds -/

theorem lists_at (h : Lists m n ks) (low : m.trace.size ≤ l) (hl : n.trace[l]? = some e) :
    ks[l - m.trace.size]? = some e.kind := by
  obtain ⟨es, tr, rfl⟩ := h
  rw [List.getElem?_map, ← at_append tr, Nat.add_sub_cancel' low, hl]
  rfl

theorem lists_get {t : EvKind} (h : Lists m n ks) (hk : ks[i]? = some t) :
    ∃ e, n.trace[m.trace.size + i]? = some e ∧ e.kind = t := by
  obtain ⟨es, tr, rfl⟩ := h
  rw [List.getElem?_map] at hk
  obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.mp hk
  exact ⟨e, (at_append tr i).trans he, eq⟩

theorem recording (reach : Reaches c env (Machine.start c) m) : m.record = true :=
  (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record

/-! ## The row that creates an object -/

/-- What the step from `m` to `n` does whose row creates object `o`. -/
structure Creation (m n : Machine P) (evs : List RowEvent) (o : ObjId) (kind : ObjKind) (value : Owned)
    (dest : Place) (t : Store) : Prop where
  root : t.root? (kind.root o) = some (.owned value)
  put : t.put dest (some (.owned (.handle o))) = some n.store
  admitted : ∃ hs, ({ kind := .write, place := dest } : Access).admitted hs = true
  lists : Lists m n (evs.map RowEvent.toEvKind ++
    ([.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }] ++
      EvKind.ofWrite { kind := .write, place := dest } dest (.owned (.handle o))))

theorem written {hs : List ObjId} {p : Place} {v : Held} (recs : m.record = true)
    (ok : lifecycleWrite m s hs p v = .ok n) : m.store.put p (some v) = some n.store ∧
      ({ kind := .write, place := p } : Access).admitted hs = true ∧
      Lists m n (EvKind.ofWrite { kind := .write, place := p } p v) := by
  have adm := write_admitted ok
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i store _ put
  cases ok
  exact ⟨by rw [Machine.emit_store]; exact put, adm, Lists.emit ({ m with store := store } : Machine P) s _ recs⟩

theorem created {hs : List ObjId} {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    (recs : m.record = true) (ok : Kernel.create m s hs o kind walk value dest = .ok n) :
    ∃ t : Store, t.root? (kind.root o) = some (.owned value) ∧
      t.put dest (some (.owned (.handle o))) = some n.store ∧
      ({ kind := .write, place := dest } : Access).admitted hs = true ∧
      Lists m n ([.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }] ++
        EvKind.ofWrite { kind := .write, place := dest } dest (.owned (.handle o))) := by
  unfold Kernel.create at ok
  dsimp only at ok
  obtain ⟨put, adm, more⟩ := written (by rw [Machine.emit_record]; exact recs) ok
  rw [Machine.emit_store] at put
  exact ⟨_, Store.root?_setRoot_self _ _ _, put, adm, Lists.trans (Lists.same (m := m) (Lists.emit
    ({ m with
        store := m.store.setRoot (kind.root o) (some (.owned value))
        objects := m.objects ++ [(o, { kind, handles := 1 })]
        walks := m.walks ++ [(o, walk)] } : Machine P) s _ recs) rfl) more⟩

theorem creation_of_row {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
    {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {dest : Place} {next : P}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m (.strand s) = some n)
    (look : m.strand? s = some x) (ran : Ran c m x f callers store evs (.create kind walk value dest next)) :
    ∃ o hd t, Creation m n evs o kind value hd t := by
  have recs := recording reach
  obtain ⟨u, es, raw, done⟩ := ReplaySteps.rowNextOfPlain (step : stepBy c env m s = some n) look ran.owes
    ran.mode ran.frames ran.row rfl
  have lists := row_lists recs x.id store evs (RowEvent.accesses evs)
  have rec' : (ReplaySteps.rowMachine m x.id store evs).record = true := by
    unfold ReplaySteps.rowMachine
    rw [Machine.noteClaims_record, Machine.emit_record]
    exact recs
  simp only [applyControl] at raw
  split at raw <;> try contradiction
  rename_i v made
  cases raw
  obtain ⟨t, root, put, adm, more⟩ := created rec' made
  rw [done]
  exact ⟨_, _, t, root, put, ⟨_, adm⟩, (Lists.trans lists more).same rfl⟩

theorem Creation.kinds {evs : List RowEvent} {kind : ObjKind} {value : Owned} {dest : Place} {t : Store}
    (h : Creation m n evs o kind value dest t) (low : m.trace.size ≤ l) (hl : n.trace[l]? = some e)
    (made : e.kind = .create w) : w = o ∧ l = m.trace.size + evs.length := by
  have at' := lists_at h.lists low hl
  rw [made] at at'
  by_cases row : l - m.trace.size < evs.length
  · rw [List.getElem?_append_left (by simpa using row)] at at'
    have clean := row_clean ⟨none, [], none⟩ evs w
    rw [WindowStamp.kinds_none] at clean
    exact absurd (List.mem_of_getElem? at') clean
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt row), List.length_map] at at'
    cases g : l - m.trace.size - evs.length with
    | zero =>
      rw [g] at at'
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq, EvKind.create.injEq] at at'
      exact ⟨at'.symm, by omega⟩
    | succ r =>
      rw [g] at at'
      cases r with
      | zero => simp at at'
      | succ r =>
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at at'
        rcases ReplaySides.ofWrite_kinds _ (List.mem_of_getElem? at') with eq | ⟨_, _, _, eq⟩ <;> cases eq

/-- An event the step makes after the creation is the write of the root or of
the handle, or tells of a reference. -/
theorem Creation.later {evs : List RowEvent} {kind : ObjKind} {value : Owned} {dest : Place} {t : Store}
    (h : Creation m n evs o kind value dest t) (low : m.trace.size + evs.length < l)
    (hl : n.trace[l]? = some e) :
    (∃ p, e.kind = .access { kind := .write, place := p }) ∨ ∃ r ts f, e.kind = .refBind r ts f := by
  have at' := lists_at h.lists (by omega) hl
  rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map] at at'
  obtain ⟨r, g⟩ : ∃ r, l - m.trace.size - evs.length = r + 1 := ⟨l - m.trace.size - evs.length - 1, by omega⟩
  rw [g] at at'
  cases r with
  | zero =>
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at at'
    exact .inl ⟨_, at'.symm⟩
  | succ r =>
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at at'
    rcases ReplaySides.ofWrite_kinds _ (List.mem_of_getElem? at') with eq | ⟨_, _, _, eq⟩
    · exact .inl ⟨_, eq⟩
    · exact .inr ⟨_, _, _, eq⟩

/-- The step that creates an object is a row's. -/
theorem creator (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (low : m.trace.size ≤ j) (hj : n.trace[j]? = some e) (made : e.kind = .create o) :
    ∃ s x f callers store evs kind walk value dest next hd t, src = .strand s ∧ m.strand? s = some x ∧
      Ran c m x f callers store evs (.create kind walk value dest next) ∧
      Creation m n evs o kind value hd t := by
  obtain ⟨s, x, before, rfl, look, here, _⟩ :=
    HandleOrder.origin (o := o) reach step low hj (by rw [made]; exact create_uses o)
  have from' := here.src
  rw [made] at from'
  cases from' with
  | idle h => exact absurd rfl (idle_not_create h o)
  | create _ _ ran =>
    obtain ⟨o', hd, t, h⟩ := creation_of_row reach step look ran
    obtain rfl := (h.kinds low hj made).1
    exact ⟨s, x, _, _, _, _, _, _, _, _, _, hd, t, rfl, look, ran, h⟩

/-! ## Before a leading use -/

/-- A direct order into an event that is no shared effect, join, statement's
effect or end of life holds of each other event of its strand too. -/
theorem direct_into (plain : b.shared = false) (nojoin : ∀ y, b.kind ≠ .join y)
    (noeffect : ∀ o p, b.kind ≠ .atomicEffect o p) (nolife : ∀ o r, b.kind ≠ .endOfLife o r)
    (same : b.strand = e.strand) (h : directE a b = true) : directE a e = true := by
  unfold directE at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with (((h | h) | h) | h) | h
  · exact .inl (.inl (.inl (.inl (by rw [← same]; exact h))))
  · exact .inl (.inl (.inl (.inr (by rw [← same]; exact h))))
  · cases h
  · rw [plain, Bool.and_false] at h
    cases h
  · split at h
    · rename_i eq
      exact absurd eq (noeffect _ _)
    · rename_i eq
      exact absurd eq (nolife _ _)
    · cases h

theorem write_plain (p : Place) : ({ kind := .write, place := p } : Access).shared = false := by
  unfold Access.shared
  split <;> rfl

/-- Where every event after event `q` is of the strand of `q` and has no order
of its own, what happens before one of them, and is older than `q`, happens
before `q`. -/
theorem into_first (hq : n.trace[q]? = some e)
    (later : ∀ (l : Nat) (f : Event), q < l → n.trace[l]? = some f → f.strand = e.strand ∧ f.shared = false ∧
      (∀ y, f.kind ≠ .join y) ∧ (∀ o p, f.kind ≠ .atomicEffect o p) ∧ ∀ o r, f.kind ≠ .endOfLife o r)
    (old : i < q) (before : HappensBefore n.trace i l) (after : q ≤ l) : HappensBefore n.trace i q := by
  have one : ∀ {r l : Nat}, q < l → r < q → direct n.trace r l = true → direct n.trace r q = true := by
    intro r l late early hd
    have lt := direct_lt hd
    have hl : n.trace[l]? = some n.trace[l] := Array.getElem?_eq_getElem lt.2
    have hr : n.trace[r]? = some (n.trace[r]'(Nat.lt_trans lt.1 lt.2)) := Array.getElem?_eq_getElem _
    rw [direct_eq_directE hr hl lt.1] at hd
    rw [direct_eq_directE hr hq early]
    obtain ⟨same, plain, nojoin, noeffect, nolife⟩ := later l _ late hl
    exact direct_into plain nojoin noeffect nolife same hd
  have g := (hb_iff_transGen _ _ _).mp before
  clear before
  induction g with
  | @single l hd =>
    refine (hb_iff_transGen _ _ _).mpr (.single ?_)
    by_cases eq : l = q
    · rw [← eq]
      exact hd
    · exact one (by omega) (by omega) hd
  | @tail r l first hd ih =>
    by_cases late : q ≤ r
    · exact ih late
    · refine (hb_iff_transGen _ _ _).mpr (.tail first ?_)
      by_cases eq : l = q
      · rw [← eq]
        exact hd
      · exact one (by omega) (by omega) hd

/-- What happens before an event after the creation of its step, and is older
than the step, happens before the creation. -/
theorem into_creation {evs : List RowEvent} {kind : ObjKind} {value : Owned} {dest : Place} {t : Store}
    (step : stepAt c env m src = some n) (h : Creation m n evs o kind value dest t)
    (hq : n.trace[m.trace.size + evs.length]? = some e) (strand : e.strand = src.concerns)
    (old : i < m.trace.size) (before : HappensBefore n.trace i l) (after : m.trace.size + evs.length ≤ l) :
    HappensBefore n.trace i (m.trace.size + evs.length) := by
  refine into_first hq (fun l f late hl => ?_) (by omega) before after
  have kinds := h.later late hl
  have same : f.strand = e.strand := by
    rcases StepEvents.source step (mem_events (by omega) hl) with ⟨eq, _⟩ | ⟨_, v, eq⟩
    · exact eq.trans strand.symm
    · rcases kinds with ⟨_, k⟩ | ⟨_, _, _, k⟩ <;> rw [eq] at k <;> cases k
  refine ⟨same, ?_, ?_, ?_, ?_⟩ <;>
    rcases kinds with ⟨_, k⟩ | ⟨_, _, _, k⟩ <;> simp [Event.shared, write_plain, k]

/-- Where a step completes statements, one of the completions is the first. -/
theorem first_end : ∀ (q : Nat) (d : Event) (o : ObjId), m.trace.size ≤ q → n.trace[q]? = some d →
    d.kind = .atomicEnd o → ∃ (f : Nat) (b : Event) (v : ObjId), m.trace.size ≤ f ∧ f ≤ q ∧
      n.trace[f]? = some b ∧ b.kind = .atomicEnd v ∧
      ∀ (l : Nat) (e : Event), m.trace.size ≤ l → l < f → n.trace[l]? = some e → ∀ w, e.kind ≠ .atomicEnd w := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro d o low hq kind
    by_cases earlier : ∃ (l : Nat) (b : Event) (w : ObjId), m.trace.size ≤ l ∧ l < q ∧ n.trace[l]? = some b ∧
        b.kind = .atomicEnd w
    · obtain ⟨l, b, w, low', less, hl, kind'⟩ := earlier
      obtain ⟨f, b', v, lowf, le, rest⟩ := ih l less b w low' hl kind'
      exact ⟨f, b', v, lowf, Nat.le_trans le (Nat.le_of_lt less), rest⟩
    · exact ⟨q, d, o, low, Nat.le_refl _, hq, kind,
        fun l b low' less hl w eq => earlier ⟨l, b, w, low', less, hl, eq⟩⟩

/-- What is older than a step and happens before a use of it that ends no
handle happens before a leading use of it. -/
theorem lead_before (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (old : i < m.trace.size) (low : m.trace.size ≤ l) (hl : n.trace[l]? = some e) (use : e.kind.isUse = true)
    (ends : ∀ o, e.kind ≠ .handleEnd o) (before : HappensBefore n.trace i l) :
    ∃ k, LeadingUse m n k ∧ HappensBefore n.trace i k := by
  by_cases creates : ∃ q d o, m.trace.size ≤ q ∧ q < l ∧ n.trace[q]? = some d ∧ d.kind = .create o
  · obtain ⟨q, d, o, lowq, less, hq, made⟩ := creates
    obtain ⟨_, _, _, _, _, evs, _, _, _, _, _, _, _, _, _, _, h⟩ := creator reach step lowq hq made
    obtain rfl := (h.kinds lowq hq made).2
    exact ⟨_, leading_create reach step lowq hq made, into_creation step h hq
      (own_use step lowq hq (by rw [made]; rfl)).1 old before (Nat.le_of_lt less)⟩
  by_cases completes : ∃ (q : Nat) (d : Event) (o : ObjId), m.trace.size ≤ q ∧ q < l ∧ n.trace[q]? = some d ∧
      d.kind = .atomicEnd o
  · obtain ⟨q, d, o, lowq, less, hq, kind⟩ := completes
    obtain ⟨f, b, v, lowf, le, hf, is, clean⟩ := first_end q d o lowq hq kind
    refine ⟨f, ⟨lowf, b, hf, by rw [is]; rfl, (fun _ eq => by rw [is] at eq; cases eq), fun r b' lowr lt hr w =>
      ⟨fun made => creates ⟨r, b', w, lowr, by omega, hr, made⟩, clean r b' lowr lt hr w⟩⟩, ?_⟩
    refine into_first hf (fun r b' late hr => ?_) (by omega) before (by omega)
    have own := (own_use step lowf hf (by rw [is]; rfl)).1
    have lowr : m.trace.size ≤ r := by omega
    rcases ended_tail reach step lowf hf is late hr with ⟨_, k⟩ | ⟨_, k⟩ <;>
      exact ⟨(own_use step lowr hr (by rw [k]; rfl)).1.trans own.symm, by simp [Event.shared, k], by simp [k],
        by simp [k], by simp [k]⟩
  · exact ⟨l, ⟨low, e, hl, use, ends, fun q d lowq less hq o =>
      ⟨fun made => creates ⟨q, d, o, lowq, less, hq, made⟩,
        fun kind => completes ⟨q, d, o, lowq, less, hq, kind⟩⟩⟩, before⟩

/-! ## The one holder of a new handle -/

section
variable {h : HandleHolder} {p : Place}

/-- An object with one handle has one holder: a place that holds it is the
only one. -/
theorem only_place (reach : Reaches c env (Machine.start c) m) (counted : HandlesCountedIn m)
    (runs : m.ended = none) {ob : Obj} (found : m.obj? o = some ob) (live : ob.live = true)
    (one : ob.handles = 1) (here : In m.store p o) (held : m.heldAt o h = true) : h = .place p := by
  have total := counted o ob found live
  rw [one, HandleSteps.held_parts] at total
  have first := HandleCells.count_pos here (o := o) (by simp [Held.handleList, Owned.handles])
  have countable := HandleSteps.countable reach
  have strands (y : Strand P) (mem : y ∈ m.strands)
      (pos : 0 < HandleSteps.ofResult m y o + StrandCount.mark y o) : False := by
    have le := HandleSteps.sums (id := fun z : Strand P => z.id)
      (f := fun z => HandleSteps.ofResult m z o + StrandCount.mark z o)
      (g := fun z => HandleSteps.ofResult m z o + StrandCount.mark z o) [y] m.strands (by simp)
      fun z hz _ => ⟨z, by rw [List.mem_singleton.mp hz]; exact mem, rfl, Nat.le_refl _⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at le
    rw [← HandleSteps.hands_eq] at le
    omega
  cases h with
  | place p' =>
    by_cases eq : p' = p
    · rw [eq]
    · exfalso
      have there : In m.store p' o := of_decide_eq_true held
      obtain ⟨t, _, fewer, stay⟩ := HandleCells.taken countable.unique here
      have away : p.covers p' = false := Bool.eq_false_iff.mpr fun c =>
        eq (HandleLeaves.Leaf.bottom here there c)
      have rest := HandleCells.count_pos (o := o) ((stay p').mpr ⟨there, away⟩)
        (by simp [Held.handleList, Owned.handles])
      omega
  | result t =>
    exfalso
    obtain ⟨y, look⟩ := HandleSteps.strand_of_held (.inl held)
    have id := StepWalk.found_id look
    have nz := (HandleSteps.result_held (m := m) (y := y) (o := o) (by rw [id]; exact look)).mpr
      (by rw [id]; exact held)
    exact strands y (List.mem_of_find?_eq_some look) (by omega)
  | statement t =>
    exfalso
    obtain ⟨y, look⟩ := HandleSteps.strand_of_held (.inr held)
    have id := StepWalk.found_id look
    have nz := (HandleSteps.mark_held (m := m) (y := y) (o := o) (by rw [id]; exact look)).mpr
      (by rw [id]; exact held)
    exact strands y (List.mem_of_find?_eq_some look) (by omega)
  | status => simp [Machine.heldAt, runs] at held

/-- After the step that creates an object the place it wrote the handle to is
the only holder. -/
theorem sole_holder (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (counted : HandlesCountedIn n) (runs : n.ended = none) (low : m.trace.size ≤ j)
    (hj : n.trace[j]? = some e) (made : e.kind = .create o) (held : n.heldAt o h = true) :
    ∃ p l d, h = .place p ∧ (∃ hs, ({ kind := .write, place := p } : Access).admitted hs = true) ∧
      m.trace.size ≤ l ∧ n.trace[l]? = some d ∧ d.kind = .access { kind := .write, place := p } := by
  obtain ⟨_, _, _, _, _, evs, _, _, _, _, _, p, t, _, _, _, h'⟩ := creator reach step low hj made
  obtain ⟨_, ob, _, found, one, live, _⟩ := create_born reach step low hj made
  have here : In n.store p o := StateProof.get?_put_self h'.put
  have eq := only_place (reach.tail step) counted runs found live one here held
  obtain ⟨es, tr, kinds⟩ := h'.lists
  obtain ⟨d, hd, kind⟩ : ∃ d ∈ es, d.kind = .access { kind := .write, place := p } := by
    refine List.mem_map.mp ?_
    rw [kinds]
    exact List.mem_append_right _ (List.mem_append_right _ (FrameStep.access_mem_ofWrite _ _ _))
  obtain ⟨l, lowl, hl⟩ := step_index (m := m) (m' := n) (by rw [StepCounts.stepEvents_append tr]; exact hd)
  exact ⟨p, l, d, eq, h'.admitted, lowl, hl, kind⟩

end

/-! ## The ends of handles come last -/

theorem emitted {u : Machine P} {y : StrandId} (trace : u.trace = m.trace) (recs : u.record = true) :
    Lists m (u.emit y ks) ks := by
  obtain ⟨es, eq, kinds⟩ := Lists.emit u y ks recs
  exact ⟨es, by rw [eq, trace], kinds⟩

theorem ended {y : StrandId} {r : Option Place} {ps : List Pending} (recs : m.record = true)
    (ok : endHandle m y o r = .ok (n, ps)) : Lists m n [.handleEnd o] ∧ n.record = true := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok <;>
  · cases ok
    refine ⟨emitted ?_ ?_, ?_⟩
    · rfl
    · exact recs
    · rw [Machine.emit_record]
      exact recs

theorem ended_each {y : StrandId} : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    m.record = true → endHandles m y os = .ok (n, ps) → Lists m n (os.map EvKind.handleEnd)
  | [], _, _, _, ok => by
    cases ok
    exact ⟨[], by simp, rfl⟩
  | o :: os, m, ps, recs, ok => by
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    obtain ⟨one, recs'⟩ := ended recs first
    simpa using one.trans (ended_each recs' rest)

theorem completed {y : StrandId} : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    m.record = true → completeStatement m y os = .ok (n, ps) →
      Lists m n (os.flatMap fun o => [EvKind.atomicEnd o, .handleEnd o])
  | [], _, _, _, ok => by
    cases ok
    exact ⟨[], by simp, rfl⟩
  | o :: os, m, ps, recs, ok => by
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    obtain ⟨one, recs'⟩ := ended (by rw [Machine.emit_record]; exact recs) first
    simpa using ((Lists.emit m y [.atomicEnd o] recs).trans one).trans (completed recs' rest)

/-- The kinds of the ends of a step: ends of handles alone, or a close and the
end of its handle, or the completions of a statement on the objects it holds,
each with the end of the statement's handle after it. -/
def Last (ls : List EvKind) : Prop :=
  (∀ k ∈ ls, ∃ o, k = .handleEnd o) ∨ (∃ o, ls = [.close o, .handleEnd o]) ∨
    ∃ os : List ObjId, ls = os.flatMap fun o => [EvKind.atomicEnd o, .handleEnd o]

/-- The step from `m` to `n` makes its ends of handles after everything
else. -/
def EndsLast (m n : Machine P) : Prop :=
  ∃ ks ls, Lists m n (ks ++ ls) ∧ (∀ k ∈ ks, Placid k) ∧ Last ls

theorem closed_last {hs : List ObjId} {p d : Place} {y : StrandId} {ps : List Pending} (recs : m.record = true)
    (ok : Kernel.close m y hs p d = .ok (n, ps)) : EndsLast m n := by
  simp only [Kernel.close] at ok
  split at ok <;> try contradiction
  rename_i o t _ _ _ _
  have first : Lists m (({ m with store := t } : Machine P).emit y
      [.access { kind := .consume, place := p }, .close o]) [.access { kind := .consume, place := p }, .close o] :=
    Lists.same (m := m) (Lists.emit ({ m with store := t } : Machine P) y _ recs) rfl
  obtain ⟨one, _⟩ := ended (by rw [Machine.emit_record]; exact recs) ok
  refine ⟨[.access { kind := .consume, place := p }], [.close o, .handleEnd o], first.trans one, ?_,
    .inr (.inl ⟨o, rfl⟩)⟩
  intro k hk
  rw [List.mem_singleton.mp hk]
  exact HandleSteps.placid_access _

theorem released_last {walk : Owned → List ObjId} {p : Place} {y : StrandId} {ps : List Pending}
    (recs : m.record = true) (ok : Kernel.release walk m y p = .ok (n, ps)) : EndsLast m n := by
  unfold Kernel.release at ok
  split at ok <;> try contradiction
  rename_i v t _ _
  have first : Lists m (({ m with store := t } : Machine P).emit y [.access { kind := .consume, place := p }])
      [.access { kind := .consume, place := p }] :=
    Lists.same (m := m) (Lists.emit ({ m with store := t } : Machine P) y _ recs) rfl
  have rec' : (({ m with store := t } : Machine P).emit y
      [.access { kind := .consume, place := p }]).record = true := by
    rw [Machine.emit_record]
    exact recs
  have calm : ∀ k ∈ [EvKind.access { kind := .consume, place := p }], Placid k := fun k hk => by
    rw [List.mem_singleton.mp hk]
    exact HandleSteps.placid_access _
  have ends (os : List ObjId) : Last (os.map EvKind.handleEnd) := .inl fun k hk => by
    obtain ⟨o, _, eq⟩ := List.mem_map.mp hk
    exact ⟨o, eq.symm⟩
  repeat' split at ok
  all_goals first
    | (cases ok
       exact ⟨[.access { kind := .consume, place := p }], [], by simpa using first, calm,
         .inl fun _ h => by cases h⟩)
    | exact ⟨_, _, first.trans (ended_each rec' ok), calm, ends _⟩
    | (refine ⟨_, _, (first.trans (Lists.emit _ y _ rec')).trans
          (ended_each (by rw [Machine.emit_record]; exact rec') ok), fun k hk => ?_, ends _⟩
       rcases List.mem_append.mp hk with hk | hk
       · exact calm k hk
       · rw [List.mem_singleton.mp hk]
         exact fun _ => ⟨nofun, nofun, nofun⟩)

theorem ends_last (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m (.strand s) = some n)
    (look : m.strand? s = some x) (ends : StepUses.Ending c m x) : EndsLast m n := by
  have recs := recording reach
  rcases ends with ⟨p, walk, rest, owes⟩ | ⟨f, callers, store, evs, ctl, ran, ends⟩
  · obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env m s = some n)
    obtain ⟨hend, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape raw
    obtain rfl : x = x' := Option.some.inj (look.symm.trans look')
    rw [ReplaySteps.commitOf step raw]
    rw [stepStrand_pending hend look active room owes] at raw
    simp only [pendingStep] at raw
    split at raw <;> try contradiction
    rename_i done
    cases raw
    obtain ⟨ks, ls, lists, rest⟩ := released_last recs done
    exact ⟨ks, ls, lists.same rfl, rest⟩
  · have plain : ctl.endsWindow = false := by cases ctl <;> first | rfl | cases ends
    obtain ⟨u, es, raw, done⟩ := ReplaySteps.rowNextOfPlain (step : stepBy c env m s = some n) look ran.owes
      ran.mode ran.frames ran.row plain
    have base := row_lists recs x.id store evs (RowEvent.accesses evs)
    have rec' : (ReplaySteps.rowMachine m x.id store evs).record = true := by
      unfold ReplaySteps.rowMachine
      rw [Machine.noteClaims_record, Machine.emit_record]
      exact recs
    have calm : ∀ k ∈ evs.map RowEvent.toEvKind, Placid k := by
      intro k hk
      obtain ⟨ev, _, rfl⟩ := List.mem_map.mp hk
      cases ev <;> exact fun _ => ⟨nofun, nofun, nofun⟩
    rw [done]
    cases ctl with
    | close h d next =>
      simp only [applyControl] at raw
      split at raw <;> try contradiction
      rename_i made
      cases raw
      obtain ⟨ks, ls, lists, calm', last⟩ := closed_last rec' made
      refine ⟨evs.map RowEvent.toEvKind ++ ks, ls, ?_, fun k hk => ?_, last⟩
      · rw [List.append_assoc]
        exact (Lists.trans base lists).same rfl
      · exact (List.mem_append.mp hk).elim (calm k) (calm' k)
    | atomicEnd next =>
      simp only [applyControl] at raw
      split at raw <;> try contradiction
      rename_i made
      cases raw
      exact ⟨_, _, (Lists.trans base (completed rec' made)).same rfl, calm, .inr (.inr ⟨_, rfl⟩)⟩
    | _ => cases ends

/-- A leading use of a step comes before each end of a handle the step
makes. -/
theorem ending_last (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (lead : LeadingUse m n i) (lowq : m.trace.size ≤ q) (hq : n.trace[q]? = some d) (ends : d.kind = .handleEnd o) :
    i < q := by
  have busy : ¬ Placid d.kind := fun h => (h o).1 ends
  obtain ⟨s, x, rfl, look, ending⟩ := HandleSteps.ending_of reach step (mem_events lowq hq) busy
  obtain ⟨ks, ls, lists, calm, last⟩ := ends_last reach step look ending
  obtain ⟨low, e, hi, _, other, first⟩ := lead
  have at_i := lists_at lists low hi
  have at_q := lists_at lists lowq hq
  have late : ks.length ≤ q - m.trace.size := Nat.le_of_not_lt fun lt => by
    rw [List.getElem?_append_left lt] at at_q
    exact busy (calm _ (List.mem_of_getElem? at_q))
  by_cases early : i - m.trace.size < ks.length
  · omega
  · rw [List.getElem?_append_right (Nat.le_of_not_lt early)] at at_i
    rw [List.getElem?_append_right late] at at_q
    rcases last with all | ⟨v, rfl⟩ | ⟨os, rfl⟩
    · obtain ⟨w, eq⟩ := all _ (List.mem_of_getElem? at_i)
      exact absurd eq (other w)
    · have zero : i - m.trace.size - ks.length = 0 := by
        cases r : i - m.trace.size - ks.length with
        | zero => rfl
        | succ r' =>
          rw [r] at at_i
          cases r' with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at_i
            exact absurd at_i.symm (other v)
          | succ _ => simp at at_i
      have more : q - m.trace.size - ks.length ≠ 0 := fun r => by
        rw [r, ends] at at_q
        simp at at_q
      omega
    · cases os with
      | nil => simp at at_q
      | cons v os =>
        obtain ⟨b, hb, kind⟩ := lists_get (i := ks.length) (t := .atomicEnd v) lists (by
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          simp)
        have le : i ≤ m.trace.size + ks.length :=
          Nat.le_of_not_lt fun lt => (first _ b (Nat.le_add_right _ _) lt hb v).2 kind
        have more : q - m.trace.size - ks.length ≠ 0 := fun r => by
          rw [r, ends] at at_q
          simp at at_q
        omega

/-- A step that closes a handle of `o` ends one. -/
theorem close_ends (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (lowq : m.trace.size ≤ q) (hq : n.trace[q]? = some d) (closes : d.kind = .close o) :
    ∃ r b, m.trace.size ≤ r ∧ n.trace[r]? = some b ∧ b.kind = .handleEnd o := by
  have busy : ¬ Placid d.kind := fun h => (h o).2.1 closes
  obtain ⟨s, x, rfl, look, ending⟩ := HandleSteps.ending_of reach step (mem_events lowq hq) busy
  obtain ⟨ks, ls, lists, calm, last⟩ := ends_last reach step look ending
  have at_q := lists_at lists lowq hq
  have mem : d.kind ∈ ls := (List.mem_append.mp (List.mem_of_getElem? at_q)).resolve_left fun h => busy (calm _ h)
  rw [closes] at mem
  rcases last with all | ⟨v, rfl⟩ | ⟨os, rfl⟩
  · obtain ⟨_, eq⟩ := all _ mem
    cases eq
  · have same : o = v := by simpa using mem
    subst same
    obtain ⟨b, hb, kind⟩ := lists_get (i := ks.length + 1) (t := .handleEnd o) lists (by
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rfl)
    exact ⟨_, b, Nat.le_add_right _ _, hb, kind⟩
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp mem
    simp at h

/-! ## No step puts a handle in a word -/

theorem handle_under {v : Owned} {d : Path}
    (h : StorePut.descend (some (.owned v)) d = some (.owned (.handle o))) : o ∈ v.handles := by
  have own : o ∈ (Owned.handle o).handles := by simp [Owned.handles]
  cases d with
  | nil =>
    obtain rfl : v = .handle o := by simpa [StorePut.descend] using h
    exact own
  | cons i d =>
    obtain ⟨u, hu, eq⟩ := Option.map_eq_some_iff.mp
      (show (v.at? (i :: d)).map Held.owned = some (.owned (.handle o)) from h)
    cases eq
    exact path_handles hu own

/-- A handle at a place is one of the value at the place's root. -/
theorem handle_at_root {t : Store} {p : Place} {v : Owned} (root : t.root? p.root = some (.owned v))
    (h : In t p o) : o ∈ v.handles := by
  have e := StorePut.get?_append t ⟨p.root, []⟩ p.path
  rw [show t.get? ⟨p.root, []⟩ = some (.owned v) from root] at e
  exact handle_under (e.symm.trans h)

theorem claim_leaves {s₀ : Store} {act : ActId} {p q : Place} {new : Held} {t t' : Store}
    (put : t.put q (some new) = some t')
    (valid : RowEvent.validOrigin s₀ act (.access { kind := .write, place := q, claim := true } (some new)) = true)
    (root : p.root = .word w) (h : In t' p o) : In t p o := by
  refine (HandleSteps.Edit.apart put fun c => ?_).mp h
  have root' : q.root = .word w := (covers_root c).symm.trans root
  obtain ⟨same, d, path⟩ := ov_covers_iff.mp c
  have found := StorePut.get?_append t' q d
  rw [StateProof.get?_put_self put, path, ← same] at found
  have here := found.symm.trans h
  cases new with
  | owned v =>
    have mem := handle_under here
    simp only [RowEvent.validOrigin, root', Bool.not_true, Bool.false_or, List.isEmpty_iff] at valid
    rw [valid] at mem
    cases mem
  | _ => simp [RowEvent.validOrigin, root'] at valid

/-- A row leaves no handle in a word that the word did not hold. -/
theorem row_word {s₀ : Store} {r : StrandReach} {act : ActId} {p : Place} (root : p.root = .word w) :
    ∀ (row : Row P) (t : Store) (acc : List RowEvent) (t' : Store) (evs : List RowEvent) (ctl : Control P),
      execRow r row t acc = .ok t' evs ctl → evs.all (RowEvent.validOrigin s₀ act) = true →
        In t' p o → In t p o := by
  intro row
  induction row with
  | read q k ih =>
    intro t acc t' evs ctl ok valid h
    simp only [execRow] at ok
    split at ok
    · exact ih _ _ _ _ _ _ ok valid h
    · cases ok
  | consume q k mark ih =>
    intro t acc t' evs ctl ok valid h
    simp only [execRow] at ok
    split at ok
    · rename_i put
      have h' := ih _ _ _ _ _ _ ok valid h
      exact (HandleSteps.Edit.apart put fun c =>
        HandleSteps.Edit.none_under (StateProof.get?_put_self put) c h').mp h'
    · cases ok
  | write q v next ih =>
    intro t acc t' evs ctl ok valid h
    simp only [execRow] at ok
    split at ok
    · rename_i defined put
      refine (HandleSteps.Edit.apart put fun c => ?_).mp (ih _ _ _ _ _ ok valid h)
      exact (ChildEvents.admitted_write_not_object rfl rfl (ChildWrites.defined_admitted defined)).2
        ((covers_root c).symm.trans root)
    · cases ok
  | claim q update k ih =>
    intro t acc t' evs ctl ok valid h
    simp only [execRow] at ok
    split at ok
    · split at ok
      · exact ih _ _ _ _ _ _ ok valid h
      · split at ok
        · rename_i put
          have h' := ih _ _ _ _ _ _ ok valid h
          obtain ⟨more, eq, _⟩ := HandleSteps.row_edit (o := o) (F := fun _ => False) (G := fun _ => False)
            _ _ _ _ _ _ ok
          exact claim_leaves put (List.all_eq_true.mp valid _ (by rw [eq]; simp)) root h'
        · cases ok
    · cases ok
  | outside why =>
    intro t acc t' evs ctl ok
    simp only [execRow] at ok
    cases ok
  | finish ctl' =>
    intro t acc t' evs ctl ok _ h
    simp only [execRow] at ok
    cases ok
    exact h

/-- A row's claim of a word leaves no handle in it. -/
theorem claimed_word (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m (.strand s) = some n)
    (look : m.strand? s = some x) {f : Frame P} {callers : List (Frame P)} {store : Store}
    {evs : List RowEvent} {ctl : Control P} (ran : Ran c m x f callers store evs ctl)
    (valid : evs.all (RowEvent.validOrigin m.store f.act) = true) (live : m.liveAt w = true) {p : Place}
    (root : p.root = .word w) (h : In n.store p o) : In m.store p o := by
  obtain ⟨u, es, raw, done⟩ := ReplaySteps.rowNextOf (step : stepBy c env m s = some n) look ran.owes ran.mode
    ran.frames ran.row
  obtain ⟨ob, found, was⟩ := there_of_live live
  have ok := (ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) reach).2 w (.word w) (.inr rfl)
  have after := HandleSteps.recorded reach step found
  have now : ((stepEvents m n).foldl (Obj.after w) ob).live = true := by
    refine HandleSteps.fold_lives (fun e he r kind => ?_) was
    obtain ⟨j, low, hj⟩ := step_index he
    obtain ⟨s', x', r', rest, _, eq, look', owes, _⟩ := life_new reach step low hj kind
    cases eq
    obtain rfl : x = x' := Option.some.inj (look.symm.trans look')
    rw [ran.owes] at owes
    cases owes
  have same := ObjectPlaces.rowLeaves (c := c) ok (Lineage.lookupSelf look) ran.frames raw
    (by simp [ObjectPlaces.life, found])
    (by
      have here : u.obj? w = n.obj? w := by rw [done]; rfl
      simp [ObjectPlaces.life, here, after, now])
  have stay : n.store.root? p.root = store.root? p.root := by
    rw [root, done]
    exact same
  exact row_word root _ _ _ _ _ _ ran.row valid ((FrameStep.get?_of_root stay).symm.trans h)

/-- A step puts no handle in the word of a cell: neither its creation nor a
claim stores one [SHARE-3]. -/
theorem word_next (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (rows : RowsStayLocalIn c env n) {p : Place} (root : p.root = .word w) (h : In n.store p o) :
    In m.store p o := by
  rcases (HandleSteps.placed reach step o).gain p h with old | ⟨a, mem, writes, covers⟩ | ⟨act, _, eq, _⟩
  · exact old
  · obtain ⟨e, he, kind⟩ := List.mem_map.mp mem
    obtain ⟨i, low, hi⟩ := step_index he
    have root' : a.place.root = .word w := (covers_root covers).symm.trans root
    obtain ⟨s, x, earlier, rfl, look, here, seen, _⟩ := HandleOrder.origin (o := w) reach step low hi
      (by rw [kind]; exact access_uses (.inr root'))
    have step' : stepBy c env m x.id = some n := by
      rw [StepWalk.found_id look]
      exact step
    have from' := here.src
    rw [kind] at from'
    cases from' with
    | idle q =>
      have := q w
      rw [access_uses (.inr root')] at this
      cases this
    | row _ ran split _ =>
      obtain ⟨_, valid, sources, _⟩ := rows.1 m x _ _ _ _ _ ⟨reach, n, step', .refl _⟩
        (List.mem_of_find?_eq_some look) ran.mode ran.owes ran.frames ran.row
      have source := sources.1 _ _ _ split
      simp only [HandleSource, root'] at source
      exact (claimed_word reach step look ran valid (live_of_root source.2) root h)
    | made kind' after _ ran =>
      obtain ⟨given, _⟩ := rows.1 m x _ _ _ _ _ ⟨reach, n, step', .refl _⟩
        (List.mem_of_find?_eq_some look) ran.mode ran.owes ran.frames ran.row
      obtain ⟨o', dest, t, creation⟩ := creation_of_row reach step look ran
      obtain ⟨l, d, low', _, hd, made⟩ := seen _ after
      obtain ⟨rfl, _⟩ := creation.kinds low' hd made
      cases kind' with
      | word =>
        obtain rfl := Root.word.inj root'
        obtain ⟨hs, adm⟩ := creation.admitted
        have stored : In t p o := (HandleSteps.Edit.apart creation.put fun c =>
          (ChildEvents.admitted_write_not_object rfl rfl adm).2 ((covers_root c).symm.trans root)).mp h
        have mem := handle_at_root (by rw [root]; exact creation.root) stored
        simp only [Control.receivesValue, List.isEmpty_iff] at given
        rw [given] at mem
        cases mem
      | _ => cases root'
    | word _ _ _ _ => cases writes
    | test _ _ _ tested split _ =>
      have reads := writes.symm.trans (test_kind _ tested (fun _ h => by cases h) _
        (by rw [split]; exact List.mem_append_right _ List.mem_cons_self))
      cases reads
    | release _ => cases writes
    | emptied _ _ => cases writes
  · rw [root] at eq
    cases eq

/-- A handle in a word was there at each earlier machine. -/
theorem word_back {u : Machine P} (start : Reaches c env (Machine.start c) u) (path : Reaches c env u m)
    (rows : RowsStayLocalIn c env m) {p : Place} (root : p.root = .word w) (h : In m.store p o) :
    In u.store p o := by
  have key : RowsStayLocalIn c env m → In m.store p o → In u.store p o := by
    refine reaches_invariant (c := c) (env := env) (fun x : Machine P => RowsStayLocalIn c env x →
      In x.store p o → In u.store p o) (fun _ h => h) ?_ path
    intro x y src before ih step rows h
    exact ih (MemberRestriction.localRows (.step _ _ _ _ step (.refl _)) rows)
      (word_next (Lineage.append start before) step rows root h)
  exact key rows h

end HolderOrder
end Kernel
