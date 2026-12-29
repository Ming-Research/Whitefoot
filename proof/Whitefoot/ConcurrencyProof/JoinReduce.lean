import Whitefoot.ConcurrencyLemmas
import Whitefoot.OwnProofs.Overlap
import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.ConcurrencyProof.StorePut

/-! # Reduction, removal of child activations and resumption (#1129)

The join takes its step from the available targets and returned copies.
A chain from the in-order execution identifies the value left at a target
but is not needed to produce the step.
-/

namespace Kernel
namespace JoinReduce

/-! ## Writing one target

Two targets can share a root. A write changes the values of their common
ancestors, but keeps what a later write to the other target needs
(`StorePut.Agrees`).
-/

open StorePut (Agrees)

private theorem flipApart {p q : Place} (h : p.overlaps q = false) : q.overlaps p = false := by
  simpa only [Place.overlaps, Bool.or_comm] using h

private theorem ownWrite {s : Store} {p : Place} (existsP : s.placeExists p = true) (x : Owned)
    (fits : s.takesAt p x = true) :
    ∃ t, s.put p (some (.owned x)) = some t ∧ t.get? p = some (.owned x) ∧ t.acts = s.acts ∧
      ∀ q : Place, q.overlaps p = false → Agrees s t q := by
  obtain ⟨t, put⟩ := StorePut.putDefined (x := some x) existsP
    (fun v eq => Option.some.inj eq ▸ fits)
  exact ⟨t, put, StateProof.get?_put_self put, PlaceFrame.put_acts put,
    fun _ apart => Agrees.apart put (flipApart apart)⟩

/-! ## One column of returned copies -/

private def operand (h : Option Held) : Option Owned :=
  match h with
  | some (.owned v) => some v
  | _ => none

private theorem allOperands {T : Owned → Prop} {e : Owned} {op : Owned → Owned → Owned}
    {copies : List (Option Held)} (full : ∀ h ∈ copies, (Family.op e op).Holds T h) :
    (copies.filterMap operand).length = copies.length := by
  induction copies with
  | nil => rfl
  | cons a tail ih =>
    have h := full a (by simp)
    have len := ih (fun b hb => full b (List.mem_cons_of_mem _ hb))
    cases a with
    | none => exact False.elim h
    | some v =>
      cases v with
      | owned x => simp [operand, len]
      | _ => exact False.elim h

private theorem foldClosed {T : Owned → Prop} {op : Owned → Owned → Owned}
    (closed : ∀ a b, T a → T b → T (op a b)) :
    ∀ (cs : List Owned) (v : Owned), T v → (∀ c ∈ cs, T c) → T (cs.foldl op v)
  | [], _, hv, _ => hv
  | c :: cs, v, hv, hc =>
    foldClosed closed cs (op v c) (closed v c hv (hc c List.mem_cons_self))
      (fun d hd => hc d (List.mem_cons_of_mem _ hd))

private theorem opChain {T : Owned → Prop} {e : Owned} {op : Owned → Owned → Owned}
    (law : (Family.op e op).Lawful T) {copies : List (Option Held)} {v : Owned} {last : Option Held}
    (chain : (Family.op e op).CopyChain T copies (some (.owned v)) last) :
    some (Held.owned ((copies.filterMap operand).foldl op v)) = last := by
  induction copies generalizing v with
  | nil => exact Eq.symm chain
  | cons copy tail ih =>
    obtain ⟨next, link, rest⟩ := chain
    simp only [Family.initialCopy, Family.Leaves] at link
    obtain ⟨d, typed, hc, hn⟩ := link
    have unit : op e d = d := law.2.2.2.2 d typed
    rw [unit] at hc
    subst copy next
    exact ih rest

private theorem markChain {T : Owned → Prop} {x : Owned} {copies : List (Option Held)}
    {v last : Option Held} (chain : (Family.mark x).CopyChain T copies v last) :
    (if copies.any Option.isSome then some (.owned x) else v) = last := by
  induction copies generalizing v with
  | nil => exact Eq.symm chain
  | cons copy tail ih =>
    obtain ⟨next, link, rest⟩ := chain
    simp only [Family.initialCopy, Family.Leaves] at link
    rcases link with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using ih rest
    · exact ih rest

/-- A column of copies that are all as they started leaves the value there. -/
private theorem idleChain {T : Owned → Prop} {f : Family} (law : f.Lawful T) :
    ∀ {copies : List (Option Held)} {v last : Option Held}, f.Holds T v →
      (∀ h ∈ copies, h = f.initialCopy) → f.CopyChain T copies v last → last = v
  | [], _, _, _, _, chain => chain
  | copy :: tail, v, last, held, idle, chain => by
    obtain ⟨next, link, rest⟩ := chain
    have start := idle copy List.mem_cons_self
    have more := fun h mem => idle h (List.mem_cons_of_mem copy mem)
    subst start
    have same : next = v := by
      cases f with
      | op e op =>
        cases v with
        | none => exact False.elim held
        | some v =>
          cases v with
          | owned v =>
            simp only [Family.initialCopy, Family.Leaves] at link
            obtain ⟨d, typed, copy, after⟩ := link
            have unit : op e d = d := law.2.2.2.2 d typed
            rw [unit] at copy
            have eq : e = d := Held.owned.inj (Option.some.inj copy)
            subst eq
            have back : op v e = v := (law.2.2.2.1 v e held typed).trans (law.2.2.2.2 v held)
            rw [after, back]
          | ref _ => exact False.elim held
          | range _ _ => exact False.elim held
      | mark x =>
        simp only [Family.initialCopy, Family.Leaves] at link
        rcases link with ⟨bad, _⟩ | ⟨_, eq⟩
        · cases bad
        · exact eq
    subst same
    exact idleChain law held more rest

private def actsOf (ids : List StrandId) : List ActId := ids.map fun z => (z, 0)

private theorem operands (s : Store) (ids : List StrandId) (x : CellPart) :
    ((actsOf ids).filterMap fun a =>
      match s.get? (x.copy a) with
      | some (.owned w) => some w
      | _ => none) = (returnedCopies s ids x).filterMap operand := by
  induction ids with
  | nil => rfl
  | cons z ids ih =>
    simp only [actsOf, returnedCopies, List.map_cons, List.filterMap_cons, operand] at ih ⊢
    rw [ih]

private theorem marked (s : Store) (ids : List StrandId) (x : CellPart) :
    ((actsOf ids).any fun a => (s.get? (x.copy a)).isSome) =
      (returnedCopies s ids x).any Option.isSome := by
  simp [actsOf, returnedCopies, List.any_map, Function.comp_def]

variable {P : Type} {m n u : Machine P} {st : Strand P} {ids : List StrandId}
  {T : CellDomain} {cl : CellPart}

private structure Preserved (m n : Machine P) : Prop where
  strands : n.strands = m.strands
  ended : n.ended = m.ended
  members : n.members = m.members
  origins : n.origins = m.origins
  acts : n.store.acts = m.store.acts

private theorem Preserved.refl (m : Machine P) : Preserved m m := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem Preserved.trans (a : Preserved m n) (b : Preserved n u) : Preserved m u :=
  ⟨b.strands.trans a.strands, b.ended.trans a.ended, b.members.trans a.members,
   b.origins.trans a.origins, b.acts.trans a.acts⟩

private theorem emit (m : Machine P) (y : StrandId) (ks : List EvKind) :
    Preserved m (m.emit y ks) ∧ (m.emit y ks).store = m.store := by
  unfold Machine.emit
  split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem write (m : Machine P) (y : StrandId) (ks : List EvKind) (holding : List ObjId)
    (p : Place) (v : Owned)
    (ok : ({kind := .write, place := p} : Access).defined m.store holding = true)
    (fits : m.store.takesAt p v = true) :
    ∃ n, lifecycleWrite (m.emit y ks) y holding p (.owned v) = .ok n ∧ Preserved m n ∧
      n.store.get? p = some (.owned v) ∧
      (∀ q : Place, q.overlaps p = false → Agrees m.store n.store q) ∧
      ∀ q : Place, p.covers q = false → m.store.observe q = n.store.observe q := by
  have existsP : m.store.placeExists p = true := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1
  obtain ⟨s, put, read, acts, kept⟩ := ownWrite existsP v fits
  let a : Access := {kind := .write, place := p}
  let mid : Machine P := { m.emit y ks with store := s }
  let events := EvKind.ofWrite a p (.owned v)
  obtain ⟨before, eq⟩ := emit m y ks
  obtain ⟨after, store⟩ := emit mid y events
  refine ⟨mid.emit y events, ?_, Preserved.trans (n := mid) ?_ after, ?_, ?_, ?_⟩
  · unfold lifecycleWrite
    simp only [eq, ok, put]
    rfl
  · exact ⟨before.strands, before.ended, before.members, before.origins, acts⟩
  · rw [store]
    exact read
  · rw [store]
    exact kept
  · rw [store]
    exact fun q away => PlaceFrame.put_observe put away

private structure Available (T : CellDomain) (st : Strand P) (ids : List StrandId)
    (s : Store) (cl : CellPart) : Prop where
  lawful : cl.family.Lawful (T cl)
  holds : cl.family.Holds (T cl) (s.get? (st.reached cl.cell))
  write : ({kind := .write, place := st.reached cl.cell} : Access).defined s st.writes = true
  separate : ∀ z ∈ ids, ∀ name, (st.reached cl.cell).root ≠ .binding (z, 0) name
  copies : ∀ h ∈ returnedCopies s ids cl, cl.family.Holds (T cl) h
  entries : cl.family.WritesTaken (s.takesAt (st.reached cl.cell)) (T cl)

private def Endpoint (T : CellDomain) (st : Strand P) (ids : List StrandId)
    (s t : Store) (cl : CellPart) : Prop :=
  ∀ last, cl.family.CopyChain (T cl) (returnedCopies s ids cl)
    (s.get? (st.reached cl.cell)) last → t.get? (st.reached cl.cell) = last

private theorem one (m : Machine P) (y : StrandId) (a : Available T st ids m.store cl) :
    ∃ n, reduceCell m y st.reach (actsOf ids) cl = .ok n ∧ Preserved m n ∧
      Endpoint T st ids m.store n.store cl ∧
      (∀ q : Place, q.overlaps (st.reached cl.cell) = false → Agrees m.store n.store q) ∧
      ∀ q : Place, (st.reached cl.cell).covers q = false →
        m.store.observe q = n.store.observe q := by
  let reads := (actsOf ids).map fun a => EvKind.access {kind := .read, place := cl.copy a}
  obtain ⟨i, below, cell, family⟩ := cl
  let p := st.reached cell
  cases family with
  | op e op =>
    have holds : (Family.op e op).Holds (T ⟨i, below, cell, .op e op⟩) (m.store.get? p) := a.holds
    obtain ⟨v, hv⟩ : ∃ v, m.store.get? p = some (.owned v) := by
      cases h : m.store.get? p with
      | none => rw [h] at holds; exact False.elim holds
      | some w =>
        cases w with
        | owned v => exact ⟨v, rfl⟩
        | _ => rw [h] at holds; exact False.elim holds
    let copies := (returnedCopies m.store ids ⟨i, below, cell, .op e op⟩).filterMap operand
    have len : copies.length = (actsOf ids).length := by
      rw [show copies.length = _ from allOperands a.copies]
      simp [returnedCopies, actsOf]
    let ks := EvKind.access {kind := .read, place := p} :: reads
    have typed : ∀ c ∈ copies, T ⟨i, below, cell, .op e op⟩ c := by
      intro c hc
      obtain ⟨h, hh, eq⟩ := List.mem_filterMap.mp hc
      have held := a.copies h hh
      cases h with
      | none => cases eq
      | some h =>
        cases h with
        | owned w =>
          cases eq
          exact held
        | _ => cases eq
    have current : T ⟨i, below, cell, .op e op⟩ v := by
      have h := holds
      rw [hv] at h
      exact h
    have result : T ⟨i, below, cell, .op e op⟩ (copies.foldl op v) :=
      foldClosed a.lawful.2.1 copies v current typed
    obtain ⟨n, step, keep, read, frame, shape⟩ :=
      write m y ks st.writes p (copies.foldl op v) a.write (a.entries _ result)
    refine ⟨n, ?_, keep, ?_, frame, shape⟩
    · simp only [reduceCell]
      change m.store.get? (cell.redirectBy st.reach.redirect) = _ at hv
      rw [hv]
      let vs := (actsOf ids).filterMap fun a => operand (m.store.get? (CellPart.copy ⟨i, below, cell, .op e op⟩ a))
      have eq : vs = copies := operands m.store ids ⟨i, below, cell, .op e op⟩
      change (if vs.length != (actsOf ids).length then _
        else lifecycleWrite (m.emit y ks) y st.writes p (.owned (vs.foldl op v))) = .ok n
      rw [eq, len]
      simpa using step
    · intro last chain
      change (Family.op e op).CopyChain (T ⟨i, below, cell, .op e op⟩) _ (m.store.get? p) last at chain
      rw [hv] at chain
      exact read.trans (opChain a.lawful chain)
  | mark x =>
    cases test : (returnedCopies m.store ids ⟨i, below, cell, .mark x⟩).any Option.isSome with
    | true =>
      obtain ⟨n, step, keep, read, frame, shape⟩ := write m y reads st.writes p x a.write a.entries
      refine ⟨n, ?_, keep, ?_, frame, shape⟩
      · simp only [reduceCell, marked, test, ite_true]
        exact step
      · intro last chain
        have h := markChain chain
        rw [test, ite_eq_left rfl] at h
        exact read.trans h
    | false =>
      obtain ⟨keep, store⟩ := emit m y reads
      refine ⟨m.emit y reads, ?_, keep, ?_, ?_, ?_⟩
      · simp only [reduceCell, marked, test, Bool.false_eq_true, ite_false]
        rfl
      · intro last chain
        have h := markChain chain
        simp only [test, Bool.false_eq_true, ite_false] at h
        rw [store]
        exact h
      · rw [store]
        exact fun _ _ => ⟨⟨rfl, fun _ _ => rfl⟩, rfl⟩
      · rw [store]
        exact fun _ _ => rfl

/-! ## A suffix of the cells, starting at any column -/

private theorem readEq {s t : Store} {p : Place} (h : PlaceAgrees s t p) :
    s.get? p = t.get? p := h.2 p (ov_covers_refl p)

private theorem compose {s t u : Store} {p : Place} (a : PlaceAgrees s t p)
    (b : PlaceAgrees t u p) : PlaceAgrees s u p :=
  ⟨a.1.trans b.1, fun q h => (a.2 q h).trans (b.2 q h)⟩

private theorem Available.move {s t : Store} (a : Available T st ids s cl)
    (target : Agrees s t (st.reached cl.cell))
    (col : returnedCopies s ids cl = returnedCopies t ids cl) : Available T st ids t cl := by
  have takes : s.takesAt (st.reached cl.cell) = t.takesAt (st.reached cl.cell) := by
    funext v
    simp only [Store.takesAt, target.2]
  refine ⟨a.lawful, ?_, ?_, a.separate, ?_, by rw [← takes]; exact a.entries⟩
  · rw [← readEq target.1]
    exact a.holds
  · have h := a.write
    simp [Access.defined, target.1.1] at h ⊢
    exact h
  · rw [← col]
    exact a.copies

private theorem suffix (m : Machine P) (y : StrandId) (st : Strand P) (ids : List StrandId)
    (cs : List CellPart)
    (apart : cs.Pairwise fun a b => (st.reached a.cell).overlaps (st.reached b.cell) = false)
    (inputs : ∀ cl ∈ cs, Available T st ids m.store cl) :
    ∃ n, reduceParts m y st.reach (actsOf ids) cs = .ok n ∧ Preserved m n ∧
      (∀ cl ∈ cs, Endpoint T st ids m.store n.store cl) ∧
      (∀ p : Place, (∀ cl ∈ cs, p.overlaps (st.reached cl.cell) = false) →
        Agrees m.store n.store p) ∧
      ∀ p : Place, (∀ cl ∈ cs, (st.reached cl.cell).covers p = false) →
        m.store.observe p = n.store.observe p := by
  induction cs generalizing m with
  | nil =>
    exact ⟨m, rfl, .refl m, by simp, fun p _ => .refl _ p, fun _ _ => rfl⟩
  | cons head tail ih =>
    obtain ⟨separate, pair⟩ := List.pairwise_cons.mp apart
    have first : Available T st ids m.store head := inputs head List.mem_cons_self
    obtain ⟨mid, step, kept, endpoint, frame, shape⟩ := one m y first
    have col (x : CellPart) : returnedCopies m.store ids x = returnedCopies mid.store ids x := by
      apply List.map_congr_left
      intro z hz
      exact readEq (frame (x.copy (z, 0)) (ov_overlaps_of_root
        (first.separate z hz (copyName x.index)).symm)).1
    have later (cl : CellPart) (h : cl ∈ tail) :=
      frame (st.reached cl.cell) (flipApart (separate cl h))
    have next : ∀ cl ∈ tail, Available T st ids mid.store cl := by
      intro cl hj
      exact (inputs cl (List.mem_cons_of_mem _ hj)).move (later cl hj) (col _)
    obtain ⟨n, steps, preserved, ends, rest, shapes⟩ := ih mid pair next
    refine ⟨n, ?_, kept.trans preserved, ?_, ?_, ?_⟩
    · rw [reduceParts, step]
      exact steps
    · intro cl hj
      rcases List.mem_cons.mp hj with rfl | hj
      · intro last chain
        exact (readEq (rest _ separate).1).symm.trans (endpoint last chain)
      · intro last chain
        rw [col, readEq (later cl hj).1] at chain
        exact ends cl hj last chain
    · intro p hp
      exact (frame p (hp head List.mem_cons_self)).compose
        (rest p (fun cl h => hp cl (List.mem_cons_of_mem _ h)))
    · intro p hp
      exact (shape p (hp head List.mem_cons_self)).trans
        (shapes p (fun cl h => hp cl (List.mem_cons_of_mem _ h)))

/-! ## Completion and removal of the child activations -/

private def Complete (m : Machine P) (ids : List StrandId) : Prop :=
  ∀ z ∈ ids, ∃ child, m.strand? z = some child ∧ child.completed = true ∧ child.resultTo = none

private theorem ready (done : Complete m ids) : waitingAtJoin m ids = none := by
  unfold waitingAtJoin
  induction ids with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨child, h, complete, _⟩ := done z List.mem_cons_self
    have rest := ih (fun x hx => done x (List.mem_cons_of_mem _ hx))
    simp [List.find?, h, complete, rest]

private theorem noResults (y : StrandId) (reach : StrandReach) (done : Complete m ids) :
    joinResults m y reach ids = .ok m := by
  induction ids with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨child, h, _, dest⟩ := done z List.mem_cons_self
    rw [joinResults, h]
    simp only [dest]
    exact ih (fun x hx => done x (List.mem_cons_of_mem _ hx))

private theorem dropActs (s : Store) (acts : List ActId) (a : ActId) :
    a ∈ (acts.foldl Store.dropActivation s).acts ↔ a ∈ s.acts ∧ a ∉ acts := by
  induction acts generalizing s with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih]
    simp [Store.dropActivation, and_assoc]

private def keep (a : ActId) : Root → Bool
  | .binding b _ => b != a
  | _ => true

private theorem dropRoot (s : Store) (a : ActId) (r : Root) :
    (s.dropActivation a).root? r = if keep a r then s.root? r else none := by
  change ((s.roots.filter fun x => keep a x.1).find? (·.1 == r)).map Prod.snd = _
  split
  · rename_i hk
    rw [own_find?_filter_of_keeps _ _ (fun x hx => by rw [beq_iff_eq.mp hx]; exact hk)]
    rfl
  · rename_i hk
    rw [own_find?_filter_of_drops _ _ (fun x hx => by rw [beq_iff_eq.mp hx]; simpa using hk)]
    rfl

private theorem dropRoots (s : Store) (acts : List ActId) (r : Root) :
    (acts.foldl Store.dropActivation s).root? r =
      if acts.all (fun a => keep a r) then s.root? r else none := by
  induction acts generalizing s with
  | nil => simp
  | cons a acts ih =>
    rw [List.foldl_cons, ih, dropRoot, List.all_cons]
    cases keep a r <;> simp <;> rfl

private theorem dropApart (s : Store) (ids : List StrandId) (p : Place)
    (sep : ∀ z ∈ ids, ∀ name, p.root ≠ .binding (z, 0) name) :
    PlaceAgrees s ((actsOf ids).foldl Store.dropActivation s) p := by
  obtain ⟨r, path⟩ := p
  change ∀ z ∈ ids, ∀ name, r ≠ .binding (z, 0) name at sep
  have kept : (actsOf ids).all (fun a => keep a r) = true := by
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    cases r with
    | binding b name =>
      have ne : b ≠ (z, 0) := fun he => sep z hz name (by rw [he])
      simp [keep, ne]
    | _ => rfl
  refine PlaceFrame.by_root (s := s) (t := (actsOf ids).foldl Store.dropActivation s)
    (p := ⟨r, path⟩) ?_ ?_
  · cases r with
    | binding b name =>
      have ne : b ∉ actsOf ids := by
        intro hb
        obtain ⟨z, hz, he⟩ := List.mem_map.mp hb
        exact sep z hz name (by rw [← he])
      simp [Store.rootExists, dropActs, ne]
    | _ => rfl
  · rw [dropRoots, ite_eq_left kept]

private theorem dropChild (s : Store) {z : StrandId} (hz : z ∈ ids) (name : String) :
    ((actsOf ids).foldl Store.dropActivation s).root? (.binding (z, 0) name) = none := by
  rw [dropRoots, ite_eq_right]
  intro h
  have kept := List.all_eq_true.mp h (z, 0) (List.mem_map_of_mem hz)
  simp [keep] at kept

private theorem lookupSet {y : StrandId} {t : Strand P} (found : m.strand? y = some st)
    (id : t.id = y) : (m.setStrand t).strand? y = some t := by
  unfold Machine.strand? at found ⊢
  simp only [Machine.setStrand, id]
  generalize m.strands = xs at found ⊢
  induction xs with
  | nil => simp at found
  | cons a rest ih =>
    by_cases he : a.id = y
    · simp [he, id]
    · have no : (a.id == y) = false := by simp [he]
      simp only [List.map_cons, List.find?, no, Bool.false_eq_true, ite_false] at found ⊢
      exact ih found

variable {C : Type} [Code C P] {c : C} {env : Env} {y : StrandId} {b : MemberSite P}

private theorem inputs (avail : JoinAvailable c env T m y st b ids)
    (cl : CellPart) (used : b.Uses c env cl) :
    Available T st ids m.store cl := by
  obtain ⟨law, held, _, sep, accesses⟩ := avail.targets cl used
  refine ⟨law, held, ?_, sep, ?_, avail.entries cl used⟩
  · let a : Access := {kind := .write, place := st.reached cl.cell}
    have ha : a ∈ cl.reductionAccesses st.reach := by
      cases hf : cl.family <;> simp [CellPart.reductionAccesses, hf, a, Strand.reached]
    exact accesses a ha
  · intro h hh
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hh
    obtain ⟨child, key, u, _, _, _, _, copies⟩ := avail.children z hz
    exact (copies cl used.1).2.1

private theorem join (avail : JoinAvailable c env T m y st b ids) :
    ∃ raw t, stepStrand c env m y = .next raw [] ∧
      JoinReduced c env T m y st b ids (commit raw []) t ∧
      ∀ p : Place, (∀ z ∈ ids, ∀ name, p.root ≠ .binding (z, 0) name) →
        (∀ x : CellPart, b.Uses c env x → (st.reached x.cell).covers p = false) →
        m.store.observe p = raw.store.observe p := by
  have done : Complete m ids := by
    intro z hz
    obtain ⟨child, key, u, completed, result, _, pos, _⟩ := avail.children z hz
    exact ⟨child, pos.strand, completed, result⟩
  let start := m.emit y (ids.map EvKind.join)
  have initial := emit m y (ids.map EvKind.join)
  have store : start.store = m.store := initial.2
  let parts := joinedParts m.store (actsOf ids) 0 b.cells
  have used : ∀ x ∈ parts, b.Uses c env x := avail.joined
  let begun := start.emit y (familyReads (actsOf ids) 0 b.cells)
  have again := emit start y (familyReads (actsOf ids) 0 b.cells)
  have begunStore : begun.store = m.store := again.2.trans store
  obtain ⟨n, steps, stable, ends, frame, shapes⟩ :=
    suffix (T := T) begun y st ids parts (by
      have distinct : parts.Nodup := joinedParts_nodup _ _ _ _
      exact List.Pairwise.imp_of_mem (fun {x x'} hx hx' ne => avail.apart x x' (used x hx) (used x' hx') ne)
        distinct) (by
      intro cl hj
      rw [begunStore]
      exact inputs avail cl (used cl hj))
  have steps : reduceCells start y st.reach (actsOf ids) 0 b.cells = .ok n := by
    unfold reduceCells
    rw [store]
    exact steps
  have kept := initial.1.trans (again.1.trans stable)
  have strands (z : StrandId) : n.strand? z = m.strand? z := by
    rw [Machine.strand?, kept.strands]
    rfl
  have results : joinResults n y st.reach ids = .ok n := by
    apply noResults
    intro z hz
    rw [strands]
    exact done z hz
  let acts := actsOf ids
  let events := acts.flatMap (activationEnd n)
  let before : Machine P := (n.emit y events).dropActivations acts
  let t := Strand.goto { st with mode := .run, steps := st.steps + 1 } b.next
  have finalFields := kept.trans (emit n y events).1
  have afterEvents : (n.emit y events).store = n.store := (emit n y events).2
  obtain ⟨fs, stack⟩ := avail.frame
  have resumed : t.id = y ∧ t.completed = false ∧
      ∃ f fs, t.frames = f :: fs ∧ f.point = b.next := by
    simp [t, Strand.goto, stack, avail.id, avail.running]
  refine ⟨before.setStrand t, t, ?_, ?_, ?_⟩
  · simp only [stepStrand, avail.live, avail.current, avail.running, avail.resources,
      Bool.false_eq_true, ite_false, avail.pending, avail.waiting, ready done]
    simp only [Strand.reach] at steps results ⊢
    unfold actsOf at steps
    unfold start at steps
    rw [steps]
    simp only [results, t, avail.pending, avail.running]
    all_goals rfl
  · have current : before.strand? y = some st := by
      change ((n.emit y events).strands.find? (·.id == y)) = some st
      rw [finalFields.strands]
      exact avail.current
    refine ⟨lookupSet current resumed.1, rfl, resumed.1, resumed.2.1, resumed.2.2,
      finalFields.ended.trans avail.live, finalFields.members, ?_, ?_, ?_, ?_, ?_⟩
    · intro o
      change (n.emit y events).counts o = m.counts o
      rw [Machine.counts, finalFields.origins]
      rfl
    · intro a
      change a ∈ (acts.foldl Store.dropActivation (n.emit y events).store).acts ↔ _
      rw [afterEvents, dropActs, kept.acts]
      rfl
    · intro z hz name
      change (acts.foldl Store.dropActivation (n.emit y events).store).root? (.binding (z, 0) name) = none
      rw [afterEvents]
      exact dropChild n.store hz name
    · intro p outside apart
      have h := frame p fun x hx => apart x (used x hx)
      rw [begunStore] at h
      change PlaceAgrees m.store (acts.foldl Store.dropActivation (n.emit y events).store) p
      rw [afterEvents]
      exact compose h.1 (dropApart n.store ids p outside)
    · intro cl hj
      have e : Endpoint T st ids m.store n.store cl := by
        by_cases combined : cl ∈ parts
        · have e := ends cl combined
          rw [begunStore] at e
          exact e
        · intro last chain
          have apart : ∀ x ∈ parts, (st.reached cl.cell).overlaps (st.reached x.cell) = false := fun x hx =>
            avail.apart cl x hj (used x hx) fun eq => combined (eq ▸ hx)
          have same := readEq (frame _ apart).1
          rw [begunStore] at same
          rw [← same]
          obtain ⟨law, held, _⟩ := avail.targets cl hj
          refine (idleChain law held (fun h mem => ?_) chain).symm
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
          exact avail.idle cl hj.1 combined z hz
      have sep := (avail.targets cl hj).2.2.2.1
      have h := dropApart n.store ids (st.reached cl.cell) sep
      exact fun last chain => by
        change (acts.foldl Store.dropActivation (n.emit y events).store).get? (st.reached cl.cell) = last
        rw [afterEvents]
        exact (readEq h).symm.trans (e last chain)
  · intro p outside uncovered
    have h := shapes p fun x hx => uncovered x (used x hx)
    rw [begunStore] at h
    change m.store.observe p =
      (acts.foldl Store.dropActivation (n.emit y events).store).observe p
    rw [afterEvents]
    exact h.trans (PlaceFrame.agrees_observe (dropApart n.store ids p outside))

/-- The join writes only the targets and ends only the children's first
activations, so it keeps the observation of every other path no target
covers, an enclosing record included. -/
theorem observes (avail : JoinAvailable c env T m y st b ids) {next : Machine P}
    (step : stepBy c env m y = some next) (p : Place)
    (outside : ∀ z ∈ ids, ∀ name, p.root ≠ .binding (z, 0) name)
    (uncovered : ∀ x : CellPart, b.Uses c env x → (st.reached x.cell).covers p = false) :
    m.store.observe p = next.store.observe p := by
  obtain ⟨raw, t, eq, _, shapes⟩ := join avail
  simp only [stepBy, eq] at step
  split at step
  · cases step
    exact shapes p outside uncovered
  · cases step

end JoinReduce

theorem memberJoinReduce : MemberJoinReduce := by
  intro C P inst c env T m y st b ids avail
  obtain ⟨raw, t, eq, reduced, _⟩ := JoinReduce.join avail
  exact ⟨raw, t, eq, reduced⟩

end Kernel
