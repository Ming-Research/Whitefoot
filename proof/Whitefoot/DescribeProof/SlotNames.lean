module

public import Whitefoot.ConcurrencyProof.CopiesUnnamed

/-!
# No binding is created under an opened state's name (part L8, #2350)

The symbolic code names the state an atomic statement opens by a key no binding
has (`namesOpened`). The machine makes a binding only for an argument of a new
activation, for an accumulation copy, and at a place a row or the control it
ends with writes. Where none of those has such a name, no store of an execution
has a slot under one (`Machine.Unopened.step`). A definition the library supplies
may name its parameters as it likes: the activations `X` that run one are left
out, and so are the arguments of a call whose entry `Y` says is one's.

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine.
-/

@[expose] public section


namespace Kernel

variable {C P : Type} {X : ActId → Prop} {Y : P → Prop}

/-- A place whose root is no binding under an opened state's name. -/
def Place.Unopened (p : Place) : Prop := ∀ a n, p.root = .binding a n → namesOpened n = false

theorem Place.Open.unopened {p : Place} (h : p.Open) : p.Unopened := fun a n is => (h.named a n is).bound

/-- A name that has not both marks of an opened state's name keeps so behind
a start that has no position. -/
theorem unopened_append {w x : String} (no : '@' ∉ w.toList) (h : namesOpened x = false) :
    namesOpened (w ++ x) = false := by
  unfold namesOpened at h ⊢
  rw [Bool.and_eq_false_iff] at h ⊢
  rw [String.toList_append]
  by_cases mark : '@' ∈ x.toList
  · refine .inr ?_
    rcases h with none_ | last
    · rw [List.contains_iff_mem.mpr mark] at none_
      cases none_
    · rw [List.getLast?_append]
      cases end_ : x.toList.getLast? with
      | none => rw [List.getLast?_eq_none_iff.mp end_] at mark; cases mark
      | some c =>
        rw [end_] at last
        exact last
  · refine .inl (Bool.eq_false_iff.mpr fun yes => ?_)
    exact (List.mem_append.mp (List.contains_iff_mem.mp yes)).elim no mark

/-- A name with no position is no opened state's. -/
theorem unopened_plain {x : String} (no : '@' ∉ x.toList) : namesOpened x = false := by
  unfold namesOpened
  exact Bool.and_eq_false_iff.mpr (.inl (Bool.eq_false_iff.mpr fun yes => no (List.contains_iff_mem.mp yes)))

/-- A binding's key ends with its position. -/
theorem binder_unopened (x : String) (pos : SPos) : namesOpened (binderName x pos) = false := by
  obtain ⟨u, closed⟩ := position_closed pos
  have last : (binderName x pos).toList.getLast? = some ']' := by
    rw [binderName, String.toList_append, closed, ← List.append_assoc, List.getLast?_concat]
  unfold namesOpened
  rw [last, show (some ']' == some '^') = false by decide, Bool.and_false]

/-- What a call keeps of what a reference parameter selected has the parameter's name behind a start. -/
theorem entry_unopened {x : String} (h : namesOpened x = false) : namesOpened (entryName x) = false := by
  show namesOpened (toString "$in" ++ toString x) = false
  exact unopened_append (by decide +kernel) h

theorem Place.unopened_of {p q : Place} (e : q.root = p.root) (h : p.Unopened) : q.Unopened :=
  fun a n is => h a n (e.symm.trans is)

theorem binding_unopened {act : ActId} {n : String} (h : namesOpened n = false) : (Place.binding act n).Unopened := by
  intro a m is
  cases is
  exact h

/-- No binding under an opened state's name holds anything, but in the activations `X`. -/
def SlotsUnopened (X : ActId → Prop) (s : Store) : Prop :=
  ∀ a n, namesOpened n = true → ¬ X a → s.root? (.binding a n) = none

namespace SlotsUnopened

variable {s t : Store}

theorem setRoot (h : SlotsUnopened X s) (r : Root) (w : Option Held)
    (ok : w ≠ none → ∀ a n, r = .binding a n → namesOpened n = false) : SlotsUnopened X (s.setRoot r w) := by
  intro a n opened out
  by_cases e : Root.binding a n = r
  · subst e
    rw [Store.root?_setRoot_self]
    cases w with
    | none => rfl
    | some v => exact absurd opened (by rw [ok (Option.some_ne_none v) a n rfl]; exact Bool.false_ne_true)
  · rw [Store.root?_setRoot_other _ _ e]
    exact h a n opened out

private theorem put_is {p : Place} {w : Option Held} (put : s.put p w = some t) :
    ∃ v, t = s.setRoot p.root v := by
  unfold Store.put at put
  split at put
  · cases put
    exact ⟨_, rfl⟩
  · split at put
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp put
      exact ⟨_, rfl⟩
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp put
      exact ⟨_, rfl⟩
    · cases put

theorem put (h : SlotsUnopened X s) {p : Place} {w : Option Held} (eq : s.put p w = some t)
    (ok : w ≠ none → p.Unopened) : SlotsUnopened X t := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    have eq : some (s.setRoot r w) = some t := eq
    cases eq
    exact h.setRoot r w ok
  | cons i is =>
    intro a n opened out
    have old := h a n opened out
    by_cases e : Root.binding a n = r
    · subst e
      cases w <;> simp [Store.put, old] at eq
    · obtain ⟨v, rfl⟩ := put_is eq
      rw [Store.root?_setRoot_other _ _ e]
      exact old

theorem bind (h : SlotsUnopened X s) {act : ActId} {args : List (String × Held)}
    (ok : (∀ a ∈ args, namesOpened a.1 = false) ∨ X act) : SlotsUnopened X (bindArgs s act args) := by
  intro a n opened out
  cases found : (bindArgs s act args).root? (.binding a n) with
  | none => rfl
  | some x =>
    rcases FrameReach.bind_root found with old | ⟨m, is, mem⟩
    · exact absurd (h a n opened out) (by rw [old]; exact Option.some_ne_none x)
    · obtain ⟨rfl, rfl⟩ := Root.binding.inj is
      rcases ok with names | foreign
      · exact absurd opened (by rw [names _ mem]; exact Bool.false_ne_true)
      · exact absurd foreign out

theorem drops (h : SlotsUnopened X s) (acts : List ActId) : SlotsUnopened X (acts.foldl Store.dropActivation s) := by
  intro a n opened out
  cases found : (acts.foldl Store.dropActivation s).root? (.binding a n) with
  | none => rfl
  | some x =>
    exact absurd (h a n opened out) (by rw [FrameReach.drops_root acts s found]; exact Option.some_ne_none x)

/-! ## The machine's own writes -/

variable {m n : Machine P} {y : StrandId} {hs : List ObjId} {p : Place} {v : Held} {ps : List Pending}

theorem emit (h : SlotsUnopened X m.store) (y : StrandId) (ks : List EvKind) : SlotsUnopened X (m.emit y ks).store := by
  rw [Machine.emit_store]
  exact h

theorem ofWrite (h : SlotsUnopened X m.store) (ok : lifecycleWrite m y hs p v = .ok n) (to : p.Unopened) :
    SlotsUnopened X n.store := by
  unfold lifecycleWrite at ok
  dsimp only at ok
  split at ok
  · rename_i t _ put
    cases ok
    rw [Machine.emit_store]
    exact h.put put fun _ => to
  · cases ok

theorem ofPairs : ∀ {ws : List (Place × Held)} {m : Machine P}, SlotsUnopened X m.store →
    writePairs m y hs ws = .ok n → (∀ w ∈ ws, w.1.Unopened) → SlotsUnopened X n.store
  | [], _, h, ok, _ => by
    rw [writePairs] at ok
    cases ok
    exact h
  | (p, v) :: ws, m, h, ok, to => by
    rw [writePairs] at ok
    split at ok
    · rename_i b hw
      exact ofPairs (h.ofWrite hw (to (p, v) List.mem_cons_self)) ok fun w hw => to w (List.mem_cons_of_mem _ hw)
    · cases ok

theorem ofCreate {o : ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned} (h : SlotsUnopened X m.store)
    (ok : Kernel.create m y hs o k w v p = .ok n) (to : p.Unopened) : SlotsUnopened X n.store := by
  unfold Kernel.create at ok
  dsimp only at ok
  refine ofWrite (emit ?_ _ _) ok to
  exact h.setRoot (k.root o) _ fun _ a n is => by cases k <;> cases is

theorem ofShare {o : ObjId} (h : SlotsUnopened X m.store) (ok : Kernel.share m y hs o p = .ok n)
    (to : p.Unopened) : SlotsUnopened X n.store := by
  unfold Kernel.share at ok
  split at ok
  · split at ok
    · refine ofWrite (emit ?_ _ _) ok to
      exact h
    · cases ok
  · cases ok

theorem ofBegin {o : ObjId} (h : SlotsUnopened X m.store) (ok : beginStatement m y o = .ok n) :
    SlotsUnopened X n.store := by
  unfold beginStatement at ok
  split at ok
  · split at ok
    · cases ok
      rw [Machine.emit_store]
      exact h
    · cases ok
  · cases ok

theorem ofBegins {os : List ObjId} (h : SlotsUnopened X m.store) (ok : beginStatements m y os = .ok n) :
    SlotsUnopened X n.store :=
  beginStatements_keeps (R := fun u => SlotsUnopened X u.store) (fun _ kept one => kept.ofBegin one) h ok

/-- What a list of owed steps receives a closed object's state at. -/
def Receives (ok : Place → Prop) (ps : List Pending) : Prop := ∀ o d, .endOfLife o (some d) ∈ ps → ok d

theorem ofEnd {o : ObjId} {r : Option Place} (h : SlotsUnopened X m.store) (ok : endHandle m y o r = .ok (n, ps)) :
    SlotsUnopened X n.store ∧ Receives (fun d => r = some d) ps := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
        refine ⟨?_, fun x d mem => ?_⟩
        · rw [Machine.emit_store]
          exact h
        · have is := List.mem_singleton.mp mem
          have same := (Pending.endOfLife.inj is).2
          split at same
          · exact same.symm
          · cases same
      · cases ok
        refine ⟨?_, fun x d mem => absurd mem List.not_mem_nil⟩
        rw [Machine.emit_store]
        exact h

theorem Receives.append {ok : Place → Prop} {ps qs : List Pending} (h : Receives ok ps) (k : Receives ok qs) :
    Receives ok (ps ++ qs) :=
  fun o d mem => (List.mem_append.mp mem).elim (h o d) (k o d)

private theorem Receives.nowhere {ok : Place → Prop} {ps : List Pending}
    (h : Receives (fun d => (none : Option Place) = some d) ps) : Receives ok ps :=
  fun o d mem => nomatch h o d mem

theorem ofEnds {ok' : Place → Prop} : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    SlotsUnopened X m.store → endHandles m y os = .ok (n, ps) → SlotsUnopened X n.store ∧ Receives ok' ps
  | [], _, _, h, ok => by
    cases ok
    exact ⟨h, fun _ _ mem => absurd mem List.not_mem_nil⟩
  | o :: os, m, ps, h, ok => by
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        obtain ⟨one, owed⟩ := h.ofEnd first
        obtain ⟨all, more⟩ := ofEnds one rest
        exact ⟨all, owed.nowhere.append more⟩

theorem ofComplete {ok' : Place → Prop} : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    SlotsUnopened X m.store → completeStatement m y os = .ok (n, ps) → SlotsUnopened X n.store ∧ Receives ok' ps
  | [], _, _, h, ok => by
    cases ok
    exact ⟨h, fun _ _ mem => absurd mem List.not_mem_nil⟩
  | o :: os, m, ps, h, ok => by
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        obtain ⟨one, owed⟩ := (h.emit y _).ofEnd first
        obtain ⟨all, more⟩ := ofComplete one rest
        exact ⟨all, owed.nowhere.append more⟩

theorem ofClose {k d : Place} (h : SlotsUnopened X m.store) (ok : Kernel.close m y hs k d = .ok (n, ps))
    (to : d.Unopened) : SlotsUnopened X n.store ∧ Receives Place.Unopened ps := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i x t dfd adm get put
    have emptied : SlotsUnopened X t := h.put put fun no => absurd rfl no
    obtain ⟨all, owed⟩ := ofEnd (emit (m := { m with store := t }) emptied _ _) ok
    exact ⟨all, fun o q mem => by cases owed o q mem; exact to⟩
  all_goals cases ok

theorem ofRelease {ok' : Place → Prop} {walk : Owned → List ObjId} (h : SlotsUnopened X m.store)
    (ok : Kernel.release walk m y p = .ok (n, ps)) : SlotsUnopened X n.store ∧ Receives ok' ps := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i x t get put
    have emptied : SlotsUnopened X t := h.put put fun no => absurd rfl no
    have none_ : Receives ok' [] := fun _ _ mem => absurd mem List.not_mem_nil
    split at ok
    · cases ok
      exact ⟨emit (m := { m with store := t }) emptied _ _, none_⟩
    · cases ok
      exact ⟨emit (m := { m with store := t }) emptied _ _, none_⟩
    · refine ofEnds ?_ ok
      split
      · exact emit (m := { m with store := t }) emptied _ _
      · exact emit (emit (m := { m with store := t }) emptied _ _) _ _
  · cases ok

theorem ofLife {ok' : Place → Prop} {o : ObjId} {r : Option Place} (h : SlotsUnopened X m.store)
    (ok : endOfLife m y o r = .ok (n, ps)) (to : ∀ d, r = some d → d.Unopened) :
    SlotsUnopened X n.store ∧ Receives ok' ps := by
  unfold endOfLife at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · dsimp only at ok
      split at ok
      · split at ok
        · cases ok
          refine ⟨?_, fun x d mem => ?_⟩
          · rw [Machine.emit_store]
            exact h
          · cases List.mem_singleton.mp mem
        · cases ok
      · split at ok
        · cases ok
        · split at ok
          · cases ok
          · split at ok
            · cases ok
            · rename_i t put
              cases ok
              refine ⟨?_, fun _ _ mem => absurd mem List.not_mem_nil⟩
              rw [Machine.emit_store]
              rw [Machine.emit_store] at put
              exact (h.setRoot _ none fun no => absurd rfl no).put put fun _ => to _ rfl

theorem ofReduce {r : StrandReach} {acts : List ActId} {c : CellPart} (h : SlotsUnopened X m.store)
    (straight : r.redirect = []) (ok : reduceCell m y r acts c = .ok n) (to : c.cell.Unopened) :
    SlotsUnopened X n.store := by
  have to : (c.cell.redirectBy r.redirect).Unopened := by
    rw [straight]
    exact to
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · exact (h.emit _ _).ofWrite ok to
    · cases ok
  · split at ok
    · exact (h.emit _ _).ofWrite ok to
    · cases ok
      exact h.emit _ _

theorem ofReduces {r : StrandReach} {acts : List ActId} {cells : List Cell} (h : SlotsUnopened X m.store)
    (straight : r.redirect = []) (ok : reduceCells m y r acts 0 cells = .ok n)
    (to : ∀ c ∈ cells, c.cell.Unopened) : SlotsUnopened X n.store := by
  refine reduceCells_keeps (R := fun n => SlotsUnopened X n.store) ok (fun ks _ => h.emit _ ks) ?_
  rintro a b x ⟨j, c, at_, of_⟩ kept done
  refine kept.ofReduce straight done ?_
  exact Place.unopened_of (p := c.cell) of_.2.2.root (to c (List.mem_of_getElem? at_))

theorem ofResults {r : StrandReach} (straight : r.redirect = []) : ∀ {ids : List StrandId} {m : Machine P},
    SlotsUnopened X m.store → (∀ st ∈ m.strands, ∀ d, st.resultTo = some d → d.Unopened) →
    joinResults m y r ids = .ok n → SlotsUnopened X n.store
  | [], _, h, _, ok => by
    cases ok
    exact h
  | i :: is, m, h, to, ok => by
    rw [joinResults] at ok
    split at ok
    · rename_i x look
      split at ok
      · rename_i d v is_ _
        split at ok
        · rename_i b hw
          refine ofResults straight (h.ofWrite hw ?_) ?_ ok
          · rw [straight]
            exact to x (List.mem_of_find?_eq_some look) d is_
          · rw [lifecycleWrite_strands hw]
            exact to
        · cases ok
      · cases ok
      · exact ofResults straight h to ok
    · exact ofResults straight h to ok

end SlotsUnopened

/-! ## Strands -/

/-- Every binding a control creates has an unopened name, but for the arguments
of an entry `Y`. -/
def Control.Unopened (Y : P → Prop) : Control P → Prop
  | .call entry args dests _ => ((∀ a ∈ args, namesOpened a.1 = false) ∨ Y entry) ∧ ∀ d ∈ dests, d.Unopened
  | .tail _ args _ => ∀ a ∈ args, namesOpened a.1 = false
  | .start entry args dest _ _ =>
    ((∀ a ∈ args, namesOpened a.1 = false) ∨ Y entry) ∧ ∀ d, dest = some d → d.Unopened
  | .overlap ms cells _ => (∀ e ∈ ms, ∀ a ∈ e.2, namesOpened a.1 = false) ∧ ∀ c ∈ cells, c.cell.Unopened
  | .create _ _ _ dest _ => dest.Unopened
  | .share _ dest _ => dest.Unopened
  | .close _ dest _ => dest.Unopened
  | .input dest _ => dest.Unopened
  | .host _ _ _ dest writes _ => dest.Unopened ∧ ∀ p ∈ writes, p.Unopened
  | _ => True

/-- What a waiting strand still writes. -/
def Mode.Unopened : Mode P → Prop
  | .joining _ cells _ => ∀ c ∈ cells, c.cell.Unopened
  | .host _ dest writes _ _ => dest.Unopened ∧ ∀ p ∈ writes, p.Unopened
  | _ => True

structure Strand.Unopened (st : Strand P) : Prop where
  frames : ∀ f ∈ st.frames, ∀ d ∈ f.dests, d.Unopened
  result : ∀ d, st.resultTo = some d → d.Unopened
  owed : SlotsUnopened.Receives Place.Unopened st.pending
  mode : st.mode.Unopened

/-- No slot has an opened state's name, and no strand is about to make one, but
in the activations `X`. -/
structure Machine.Unopened (X : ActId → Prop) (m : Machine P) : Prop where
  store : SlotsUnopened X m.store
  strands : ∀ st ∈ m.strands, st.Unopened

namespace SlotNames

open FrameStep StepWalk ReadyArrivalsProof FrameReach

variable {m n : Machine P}

private theorem remade (h : m.Unopened X) (same : n.strands = m.strands) (store : SlotsUnopened X n.store) :
    n.Unopened X := ⟨store, fun st hst => h.strands st (same ▸ hst)⟩

private theorem keep (h : m.Unopened X) (same : n.strands = m.strands) (store : n.store = m.store) : n.Unopened X :=
  remade h same (store ▸ h.store)

private theorem emit (h : m.Unopened X) (y : StrandId) (ks : List EvKind) : (m.emit y ks).Unopened X :=
  keep h (Machine.emit_strands _ _ _) (Machine.emit_store _ _ _)

private theorem counted (h : m.Unopened X) (o : StrandId) (k : Counts) : (m.setCounts o k).Unopened X := keep h rfl rfl

private theorem noted (h : m.Unopened X) (o : StrandId) (site : Nat) (pt : P) : (m.noteLaunch o site pt).Unopened X :=
  keep h rfl rfl

private theorem set (h : m.Unopened X) {y : Strand P} (hy : y.Unopened) : (m.setStrand y).Unopened X := by
  refine ⟨h.store, fun x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  split
  · exact hy
  · exact h.strands z hz

private theorem append (h : m.Unopened X) {y : Strand P} (same : n.strands = m.strands ++ [y])
    (store : SlotsUnopened X n.store) (hy : y.Unopened) : n.Unopened X := by
  refine ⟨store, fun x hx => ?_⟩
  rw [same] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h.strands x hx
  · obtain rfl := List.mem_singleton.mp hx
    exact hy

/-- A strand put in the place of the one that has its number is there. -/
private theorem set_mem {y z : Strand P} (hz : z ∈ m.strands) (id : z.id = y.id) : y ∈ (m.setStrand y).strands :=
  List.mem_map.mpr ⟨z, hz, by rw [ite_eq_left (beq_iff_eq.mpr id)]⟩

/-- A strand of another number stays. -/
private theorem set_other {y z : Strand P} (hz : z ∈ m.strands) (id : z.id ≠ y.id) :
    z ∈ (m.setStrand y).strands :=
  List.mem_map.mpr ⟨z, hz, by rw [ite_eq_right fun same => id (beq_iff_eq.mp same)]⟩

private theorem set_ids (m : Machine P) (y : Strand P) :
    (m.setStrand y).strands.map (·.id) = m.strands.map (·.id) := by
  unfold Machine.setStrand
  dsimp only
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  show (if x.id == y.id then y else x).id = x.id
  split
  · rename_i same
    exact (beq_iff_eq.mp same).symm
  · rfl

private theorem goto {st : Strand P} {next : P} (h : st.Unopened) : (Strand.goto st next).Unopened := by
  unfold Strand.goto
  split
  · rename_i f rest eq
    refine ⟨fun g hg => ?_, h.result, h.owed, h.mode⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact h.frames f (by rw [eq]; exact List.mem_cons_self)
    · exact h.frames g (by rw [eq]; exact List.mem_cons_of_mem _ hg)
  · exact h

private theorem copy_unopened (i : Nat) : namesOpened (copyName i) = false := by
  refine unopened_plain ?_
  unfold copyName copyPrefix
  rw [String.toList_append]
  intro mem
  rcases List.mem_append.mp mem with mem | mem
  · exact absurd mem (by decide)
  · have digits : ∀ c ∈ (toString i).toList, c.isDigit = true := fun c hc => by
      rw [Nat.toString_eq_repr, Nat.toList_repr] at hc
      exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    exact absurd (digits _ mem) (by decide)

private theorem launch (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), m.Unopened X →
      (∀ e ∈ entries, ∀ a ∈ e.2, namesOpened a.1 = false) →
        (startMembers m s o site cells r i entries).1.Unopened X
  | [], _, _, h, _ => h
  | (entry, args) :: rest, i, m, h, good => by
    rw [startMembers_cons]
    refine launch s o site cells r rest (i + 1) _ ?_ fun e he => good e (List.mem_cons_of_mem _ he)
    unfold startNext
    refine emit ?_ _ _
    unfold startBase
    refine append h rfl (h.store.bind (.inl fun a ha => ?_))
      ⟨fun f hf d hd => ?_, fun _ is => ?_, fun _ _ mem => ?_, True.intro⟩
    · rcases List.mem_append.mp ha with ha | ha
      · exact good _ List.mem_cons_self a ha
      · obtain ⟨⟨j, cl⟩, _, e⟩ := List.mem_filterMap.mp ha
        obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp e
        exact copy_unopened j
    · obtain rfl := List.mem_singleton.mp hf
      cases hd
    · cases is
    · cases mem

private theorem inOrder (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), m.Unopened X →
      (∀ e ∈ entries, ∀ a ∈ e.2, namesOpened a.1 = false) →
        (inOrderMembers m o site i entries).1.Unopened X ∧
          ∀ f ∈ (inOrderMembers m o site i entries).2, ∀ d ∈ f.dests, d.Unopened
  | [], _, _, h, _ => ⟨h, fun _ hf => absurd hf List.not_mem_nil⟩
  | (entry, args) :: rest, i, m, h, good => by
    rw [inOrderMembers_cons]
    obtain ⟨all, frames⟩ := inOrder o site rest (i + 1) (inOrderNext m o site i args)
      (by
        unfold inOrderNext
        exact remade h rfl (h.store.bind (.inl (good _ List.mem_cons_self))))
      fun e he => good e (List.mem_cons_of_mem _ he)
    refine ⟨all, fun f hf d hd => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · cases hd
    · exact frames f hf d hd

private theorem ended (h : m.Unopened X) (s : StrandId) (act : ActId) : (m.lastReturn s act).Unopened X := by
  refine remade h (Machine.lastReturn_strands _ _ _) ?_
  rw [Machine.lastReturn_store]
  split
  · exact h.store
  · exact h.store.drops [act]

private theorem moved {st : Strand P} (straight : st.reach.redirect = []) (p : Place) : st.reached p = p := by
  unfold Strand.reached
  rw [straight]
  rfl

private theorem zipped {st : Strand P} (straight : st.reach.redirect = []) {ds : List Place} {hs : List Held}
    (to : ∀ d ∈ ds, d.Unopened) : ∀ w ∈ (ds.map st.reached).zip hs, w.1.Unopened := by
  intro w hw
  obtain ⟨d, hd, eq⟩ := List.mem_map.mp (List.of_mem_zip hw).1
  rw [← eq, moved straight]
  exact to d hd

private theorem returned {st : Strand P} (straight : st.reach.redirect = []) {ds : List Place} {hs : List Held}
    {b : Bool} (to : ∀ d ∈ ds, d.Unopened) :
    ∀ w ∈ (if b = true then (ds.map st.reached).zip hs else []), w.1.Unopened := by
  intro w hw
  split at hw
  · exact zipped straight to w hw
  · cases hw

private theorem released {ok : Place → Prop} {rel : List (Place × (Owned → List ObjId))} :
    SlotsUnopened.Receives ok (rel.map fun (p, w) => Pending.release p w) := by
  intro o d mem
  obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
  cases eq

private theorem control {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff e : List Effect} (h : applyControl env m st f callers ctl accs eff = .next n e)
    (hm : m.Unopened X) (hst : st.Unopened) (eq : st.frames = f :: callers) (straight : st.reach.redirect = [])
    (good : ctl.Unopened Y) (mem : ∃ z ∈ m.strands, z.id = st.id) (runs : st.mode = .run)
    (ids : (n.strands.map (·.id)).Nodup)
    (births : ∀ x ∈ n.strands, x.mode = .run → ∀ g ∈ x.frames, Y g.point → X g.act) : n.Unopened X := by
  obtain ⟨frames, result, owes, mode⟩ := hst
  have own : ∀ d ∈ f.dests, d.Unopened := frames f (by rw [eq]; exact List.mem_cons_self)
  have rest_ : ∀ g ∈ callers, ∀ d ∈ g.dests, d.Unopened :=
    fun g hg => frames g (by rw [eq]; exact List.mem_cons_of_mem _ hg)
  have here : ∀ (g : Frame P), g.dests = f.dests → ∀ k ∈ g :: callers, ∀ d ∈ k.dests, d.Unopened := by
    intro g same k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [same]
      exact own
    · exact rest_ k hk
  have to : ∀ {p : Place}, p.Unopened → (st.reached p).Unopened := fun {p} ok => by
    rw [moved straight]
    exact ok
  have bound : ∀ (act : ActId) (as : List (String × Held)), (∀ a ∈ as, namesOpened a.1 = false) ∨ X act →
      Machine.Unopened X { m with store := bindArgs m.store act as } :=
    fun _ _ ok => ⟨hm.store.bind ok, hm.strands⟩
  obtain ⟨z, hz, sameId⟩ := mem
  cases ctl with
  | goto next =>
    simp only [applyControl] at h
    cases h
    exact set hm ⟨here _ rfl, result, owes, mode⟩
  | call entry args dests resume =>
    simp only [applyControl] at h
    cases h
    have fresh := births _ (set_mem (z := z) (by
      show z ∈ (Machine.emit _ _ _).strands
      rw [Machine.emit_strands]
      exact hz) sameId) runs _ List.mem_cons_self
    refine set (counted (emit (bound _ _ (good.1.imp id fresh)) _ _) _ _)
      ⟨fun g hg => ?_, result, owes, mode⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact good.2
    · exact here { f with point := resume } rfl g hg
  | ret results =>
    have sent := emit hm st.id (activationEnd m f.act)
    have gone : (Machine.dropActivation (m.emit st.id (activationEnd m f.act)) f.act).Unopened X :=
      ⟨sent.store.drops [f.act], sent.strands⟩
    cases callers with
    | cons g rest =>
      simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           have written := ‹writePairs _ _ _ _ = _›
           refine set (remade gone (writePairs_strands written) (SlotsUnopened.ofPairs gone.store written ?_))
             ⟨rest_, result, owes, mode⟩
           first
             | exact returned straight own
             | exact zipped straight own
             | exact fun _ no => absurd no List.not_mem_nil)
    | nil =>
      simp only [applyControl, List.isEmpty_nil, Bool.and_true, ↓reduceIte] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           refine emit ?_ _ _
           exact ⟨hm.store, hm.strands⟩)
        | (cases h
           have stored := ‹lifecycleWrite _ _ _ _ _ = _›
           refine set (remade hm (lifecycleWrite_strands stored) (hm.store.ofWrite stored
             (binding_unopened (by decide +kernel)))) ⟨fun _ no => absurd no List.not_mem_nil, result, ?_, mode⟩
           intro o d mem
           rcases List.mem_cons.mp mem with no | mem
           · cases no
           · cases List.mem_singleton.mp mem)
        | (cases h
           exact set (ended hm _ _) ⟨fun _ no => absurd no List.not_mem_nil, result, owes, mode⟩)
  | tail entry args rel =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine set (counted (emit (bound _ _ (.inl good)) _ _) _ _)
           ⟨fun g hg => ?_, result, ?_, mode⟩
         · rcases List.mem_cons.mp hg with rfl | hg
           · exact own
           · exact rest_ g hg
         · refine (owes.append released).append ?_
           intro o d mem
           cases List.mem_singleton.mp mem)
  | start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    let started : Strand P :=
      { id := f.origin ++ [(m.counts f.origin).started],
        frames := [
          { point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0),
            origin := f.origin ++ [(m.counts f.origin).started] }],
        resultTo := dest, resultRelease := walk }
    rw [set_ids, Machine.emit_strands] at ids
    have fresh : Y entry → X (f.origin ++ [(m.counts f.origin).started], 0) := by
      refine births started (set_other ?_ fun same => ?_) rfl _ List.mem_cons_self
      · rw [Machine.emit_strands]
        exact List.mem_append_right _ List.mem_cons_self
      · have ids : ((m.strands ++ [started]).map (·.id)).Nodup := ids
        rw [List.map_append] at ids
        exact (List.nodup_append.mp ids).2.2 _ (List.mem_map.mpr ⟨z, hz, sameId⟩) _ List.mem_cons_self same.symm
    refine set (emit (counted ?_ _ _) _ _) ⟨here _ rfl, result, owes, mode⟩
    refine append hm rfl (hm.store.bind (good.1.imp id fresh))
      ⟨fun g hg d hd => ?_, good.2, fun _ _ mem => ?_, True.intro⟩
    · obtain rfl := List.mem_singleton.mp hg
      cases hd
    · cases mem
  | join next =>
    simp only [applyControl] at h
    cases h
    exact set hm ⟨here _ rfl, result, owes, fun _ no => absurd no List.not_mem_nil⟩
  | joinOne dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set hm ⟨here _ rfl, result, owes, fun _ no => absurd no List.not_mem_nil⟩
    · cases h
  | overlap members cells next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (noted (launch _ _ _ _ _ members 0 _ (counted hm _ _) good.1) _ _ _) ⟨frames, result, owes, good.2⟩
    · cases h
      obtain ⟨all, fresh⟩ := inOrder f.origin (m.counts f.origin).sites members 0 _
        (counted hm f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) good.1
      refine set (noted (emit all _ _) _ _ _) ⟨fun g hg => ?_, result, owes, mode⟩
      rcases List.mem_append.mp hg with hg | hg
      · exact fresh g hg
      · exact here { f with point := next } rfl g hg
  | create kind walk v dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (counted (remade hm (create_strands (by assumption))
        (hm.store.ofCreate (by assumption) (to good))) _ _) ⟨here _ rfl, result, owes, mode⟩
    · cases h
  | share o dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (remade hm (OwnStep.share_strands (by assumption)) (hm.store.ofShare (by assumption) (to good)))
        ⟨here _ rfl, result, owes, mode⟩
    · cases h
  | close handle dest next =>
    simp only [applyControl] at h
    split at h
    · rename_i done
      cases h
      obtain ⟨store, more⟩ := hm.store.ofClose done (to good)
      exact set (remade hm (OwnStep.close_strands done) store) ⟨here _ rfl, result, more.append owes, mode⟩
    · cases h
  | scopeExit ends rel next =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine set ?_ ⟨here _ rfl, result, owes.append released, mode⟩
      split
      · exact hm
      · exact emit hm _ _
    · cases h
  | atomicBegin target header next =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact set (remade hm (OwnStep.begins_strands (by assumption)) (hm.store.ofBegins (by assumption)))
           ⟨frames, result, owes, True.intro⟩)
  | atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · rename_i done
      cases h
      obtain ⟨store, more⟩ := hm.store.ofComplete (ok' := Place.Unopened) done
      exact set (remade hm (OwnStep.complete_strands _ done) store) ⟨here _ rfl, result, more.append owes, mode⟩
    · cases h
  | host fn args waits dest writes next =>
    simp only [applyControl] at h
    split at h
    · split at h
      · cases h
      · cases h
        exact set (emit (counted hm _ _) _ _) ⟨here _ rfl, result, owes, good⟩
    · split at h
      · cases h
      · rename_i written
        split at h
        · rename_i stored
          cases h
          have wide := remade (emit (counted hm _ _) _ _) (writePairs_strands written)
            (SlotsUnopened.ofPairs (emit (counted hm _ _) _ _).store written (zipped straight good.2))
          exact set (remade wide (lifecycleWrite_strands stored) (wide.store.ofWrite stored (to good.1)))
            ⟨here _ rfl, result, owes, mode⟩
        · cases h
  | input dest next =>
    simp only [applyControl] at h
    split at h
    · rename_i stored
      cases h
      exact set (counted (remade hm (lifecycleWrite_strands stored) (hm.store.ofWrite stored (to good))) _ _)
        ⟨here _ rfl, result, owes, mode⟩
    · cases h
  | endExecution fn args status dest =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      refine counted (emit ?_ _ _) _ _
      exact ⟨hm.store, hm.strands⟩

private theorem owed {st : Strand P} {p : Pending} {e : List Effect} (h : pendingStep m st p = .next n e)
    (hm : m.Unopened X) (hst : st.Unopened) (to : ∀ o d, p = .endOfLife o (some d) → d.Unopened) :
    n.Unopened X := by
  obtain ⟨frames, result, owes, mode⟩ := hst
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · rename_i done
      cases h
      obtain ⟨store, more⟩ := hm.store.ofRelease (ok' := Place.Unopened) done
      exact set (remade hm (release_strands done) store) ⟨frames, result, more.append owes, mode⟩
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · rename_i done
      cases h
      obtain ⟨store, more⟩ := hm.store.ofLife (ok' := Place.Unopened) done fun d is => to o d (by rw [is])
      exact set (remade hm (endOfLife_strands done) store) ⟨frames, result, more.append owes, mode⟩
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      refine set ?_ ⟨frames, result, owes, mode⟩
      exact remade (emit hm _ _) rfl ((emit hm _ _).store.drops [act])

variable [Code C P] {c : C} {env : Env}

private theorem own {s : StrandId} {e : List Effect} (straight : ∀ st ∈ m.strands, st.reach.redirect = [])
    (rows : ∀ (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store) (evs : List RowEvent)
      (ctl : Control P), st ∈ m.strands → st.mode = .run → st.frames = f :: callers →
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' evs ctl →
      SlotsUnopened X s' ∧ ctl.Unopened Y)
    (ids : (n.strands.map (·.id)).Nodup)
    (births : ∀ x ∈ n.strands, x.mode = .run → ∀ g ∈ x.frames, Y g.point → X g.act)
    (h : stepStrand c env m s = .next n e) (hm : m.Unopened X) : n.Unopened X := by
  obtain ⟨live, ⟨st, hs, active⟩, room⟩ := stepStrand_next_shape h
  have mem := List.mem_of_find?_eq_some hs
  obtain ⟨frames, result, owes, mode⟩ := hm.strands st mem
  have plain := straight st mem
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i p rest owing
    refine owed h hm ⟨frames, result, fun o d hd => owes o d ?_, mode⟩ fun o d is => owes o d ?_
    · rw [owing]
      exact List.mem_cons_of_mem _ hd
    · rw [owing, ← is]
      exact List.mem_cons_self
  · rename_i owes_none
    split at h
    · rename_i run
      simp only [rowStep] at h
      split at h
      · cases h
      · rename_i f callers eq
        split at h
        · cases h
        · rename_i store evs ctl row
          obtain ⟨clean, good⟩ := rows st f callers store evs ctl mem run eq row
          refine control h ?_ ⟨frames, result, owes, mode⟩ eq plain good ?_ run ids births
          refine remade hm ?_ ?_
          · rw [Machine.noteClaims_strands, Machine.emit_strands]
          · rw [Machine.noteClaims_store, Machine.emit_store]
            exact clean
          · rw [Machine.noteClaims_strands, Machine.emit_strands]
            exact ⟨st, mem, rfl⟩
    · rename_i kids cells next joins
      have joins : st.mode = .joining kids cells next := joins
      rw [joins] at mode
      split at h
      · cases h
      · split at h
        · rename_i reduced
          split at h
          · rename_i results
            cases h
            have before : Machine.Unopened X _ := remade (emit hm _ _) (OwnStep.reduceCells_strands _ reduced)
              ((emit hm _ _).store.ofReduces plain reduced mode)
            have after : Machine.Unopened X _ := remade before (OwnStep.joinResults_strands _ results)
              (before.store.ofResults plain (fun x hx => (before.strands x hx).result) results)
            refine set ?_ (goto ⟨frames, result, owes, True.intro⟩)
            exact remade (emit after _ _) rfl ((emit after _ _).store.drops _)
          · cases h
        · cases h
    · rename_i k dest writes next produced waits
      have waits : st.mode = .host k dest writes next produced := waits
      rw [waits] at mode
      cases produced with
      | none => cases h
      | some v =>
        dsimp only at h
        split at h
        · rename_i stored
          cases h
          refine set (remade (emit hm _ _) (lifecycleWrite_strands stored) ((emit hm _ _).store.ofWrite stored ?_))
            (goto ⟨frames, result, owes, True.intro⟩)
          exact Place.unopened_of (p := dest) (congrArg Place.root (moved plain dest)) mode.1
        · cases h
    · simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact set (emit hm _ _) ⟨frames, result, owes, True.intro⟩)
        | (cases h
           exact set (emit hm _ _) (goto ⟨frames, result, owes, True.intro⟩))
        | (cases h
           exact set hm ⟨frames, result, owes, True.intro⟩)

private theorem produced {s : StrandId} (straight : ∀ st ∈ m.strands, st.reach.redirect = [])
    (h : produceStep env m s = some n) (hm : m.Unopened X) : n.Unopened X := by
  unfold produceStep at h
  split at h
  · cases h
  · rename_i st hs
    have mem := List.mem_of_find?_eq_some hs
    obtain ⟨frames, result, owes, mode⟩ := hm.strands st mem
    split at h
    · rename_i k dest writes next eq
      rw [eq] at mode
      split at h
      · dsimp only at h
        split at h
        · rename_i made
          cases h
          obtain ⟨u, written, rfl⟩ := produce_writes made
          have wide : u.Unopened X := remade (emit hm _ _) (writePairs_strands written)
            (SlotsUnopened.ofPairs (emit hm _ _).store written (zipped (straight st mem) mode.2))
          have marked : (u.markHost m.trace.size).Unopened X := keep wide rfl rfl
          exact keep (m := (u.markHost m.trace.size).setStrand
            { st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k)) })
            (set marked ⟨frames, result, owes, mode⟩) rfl rfl
        · cases h
      · cases h
    · cases h

end SlotNames

open SlotNames StepWalk in
/-- A step from a machine of which no strand accumulates into a copy makes no slot
under an opened state's name, where the row it runs makes none. The hypothesis
`births` says that each activation of an entry `Y` is one of `X`. -/
theorem Machine.Unopened.step [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource}
    (straight : ∀ st ∈ m.strands, st.reach.redirect = [])
    (rows : ∀ (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store) (evs : List RowEvent)
      (ctl : Control P), st ∈ m.strands → st.mode = .run → st.frames = f :: callers →
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' evs ctl →
      SlotsUnopened X s' ∧ ctl.Unopened Y)
    (ids : (n.strands.map (·.id)).Nodup)
    (births : ∀ x ∈ n.strands, x.mode = .run → ∀ g ∈ x.frames, Y g.point → X g.act)
    (step : stepAt c env m src = some n) (hm : m.Unopened X) : n.Unopened X := by
  cases src with
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact keep hm rfl rfl)
  | host s =>
    simp only [stepAt] at step
    split at step
    · exact produced straight step hm
    · cases step
  | strand s =>
    have step : stepBy c env m s = some n := step
    obtain ⟨n', e, next⟩ := stepBy_next step
    simp only [stepBy, next] at step
    split at step
    · cases step
      exact keep (own (n := n') straight rows ids births next hm) rfl rfl
    · cases step

private theorem kind_root (k : ObjKind) {o : ObjId} {a : ActId} {n : String} : k.root o ≠ .binding a n := by
  cases k <;> exact fun no => nomatch no

/-- An execution starts from such a machine. -/
theorem Machine.Unopened.start [Code C P] {c : C} (caller : (Code.entryStart (P := P) c).CallerPlain)
    (args : ∀ a ∈ (Code.entryStart (P := P) c).args, namesOpened a.1 = false) :
    (Machine.start c : Machine P).Unopened X := by
  refine ⟨fun a n opened _ => ?_, fun st hst => ?_⟩
  · cases found : (Machine.start c : Machine P).store.root? (.binding a n) with
    | none => rfl
    | some h =>
      refine absurd opened ?_
      rcases Machine.start_root?_some found with held | ⟨_, _, _, is, _⟩
      · generalize root : Root.binding a n = r at held
        cases held with
        | arg mem => cases root; rw [args _ mem]; exact Bool.false_ne_true
        | caller mem => cases root; rw [(caller _ (List.mem_map_of_mem mem)).bound]; exact Bool.false_ne_true
        | object => exact absurd root.symm (kind_root _)
      · cases is
  · obtain rfl := List.mem_singleton.mp hst
    refine ⟨fun f hf d hd => ?_, fun _ is => ?_, fun _ _ mem => ?_, True.intro⟩
    · obtain rfl := List.mem_singleton.mp hf
      cases hd
    · cases is
    · cases mem

#print axioms Machine.Unopened.step
#print axioms Machine.Unopened.start

end Kernel
