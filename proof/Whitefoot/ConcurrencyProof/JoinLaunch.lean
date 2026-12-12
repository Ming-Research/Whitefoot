import Whitefoot.ConcurrencyLemmas
import Whitefoot.OwnProofs.RowNext
import Whitefoot.OpProof.WindowFacts

/-! # Correspondence of child strands and frames on the starter (#1127)

The two launch functions use the same sequence of origins. Their entries
come from running the same row with agreement on the places it reads.
-/

namespace Kernel
namespace Launch

variable {C P Q : Type} {m n u : Machine P} {o s : StrandId}

private abbrev Args := List (String × Held)
private abbrev Entries (P : Type) := List (P × Args)

private theorem countsSet (m : Machine P) (o : StrandId) (c : Counts) (x : StrandId) :
    (m.setCounts o c).counts x = if x = o then c else m.counts x := by
  by_cases eq : x = o
  · subst x
    simp [Machine.counts, Machine.setCounts]
  · have kept := own_find?_filter_of_keeps (fun e : StrandId × Counts => e.1 != o)
      (fun e => e.1 == x) (fun e he => by simp [beq_iff_eq.mp he, eq]) m.origins
    simp [Machine.counts, Machine.setCounts, eq, Ne.symm eq, kept]

private theorem emitCounts (m : Machine P) (s : StrandId) (es : List EvKind) :
    (m.emit s es).counts = m.counts := by
  funext x
  simp only [Machine.counts, Machine.emit_origins]

private theorem emitMembers (m : Machine P) (s : StrandId) (es : List EvKind) :
    (m.emit s es).members = m.members := by
  unfold Machine.emit
  split <;> rfl

private theorem emitEnded (m : Machine P) (s : StrandId) (es : List EvKind) :
    (m.emit s es).ended = m.ended := by
  unfold Machine.emit
  split <;> rfl

/-! ## Bindings in one new activation -/

private def writeArg (a : ActId) (t : Store) (arg : String × Held) :=
  t.setRoot (.binding a arg.1) (some arg.2)

private theorem bindActs (t : Store) (a : ActId) (args : Args) :
    (bindArgs t a args).acts = a :: t.acts := by
  suffices ∀ v : Store, (args.foldl (writeArg a) v).acts = v.acts from
    this (t.beginActivation a)
  induction args with
  | nil => intro v; rfl
  | cons arg args ih =>
    intro v
    rw [List.foldl_cons, ih]
    rfl

private theorem foldOther (t : Store) (a : ActId) (r : Root) (args : Args)
    (apart : ∀ arg ∈ args, r ≠ .binding a arg.1) :
    (args.foldl (writeArg a) t).root? r = t.root? r := by
  induction args generalizing t with
  | nil => rfl
  | cons arg args ih =>
    rw [List.foldl_cons, ih _ (fun b h => apart b (List.mem_cons_of_mem _ h))]
    exact Store.root?_setRoot_other _ _ (apart arg (by simp))

private theorem bindOther (t : Store) (a b : ActId) (name : String) (args : Args) (ne : b ≠ a) :
    (bindArgs t a args).root? (.binding b name) = t.root? (.binding b name) :=
  foldOther (t.beginActivation a) a _ args (by intros; simp [ne])

private theorem foldSame (t v : Store) (a : ActId) (name : String) (args : Args)
    (prior : t.root? (.binding a name) = v.root? (.binding a name)) :
    (args.foldl (writeArg a) t).root? (.binding a name) =
      (args.foldl (writeArg a) v).root? (.binding a name) := by
  induction args generalizing t v with
  | nil => exact prior
  | cons arg args ih =>
    apply ih
    unfold writeArg
    by_cases e : name = arg.1
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · have ne : Root.binding a name ≠ .binding a arg.1 := by simp [e]
      rw [Store.root?_setRoot_other _ _ ne, Store.root?_setRoot_other _ _ ne, prior]

private def copies (cells : List Cell) : Args :=
  ((List.range cells.length).zip cells).filterMap fun (i, cl) =>
    cl.family.initialCopy.map fun h => (copyName i, h)

private theorem copyNames (cells : List Cell) (arg : String × Held) (h : arg ∈ copies cells) :
    arg.1.startsWith copyPrefix = true := by
  obtain ⟨⟨i, cl⟩, _, e⟩ := List.mem_filterMap.mp h
  change cl.family.initialCopy.map (fun v => (copyName i, v)) = some arg at e
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e
  change (copyPrefix ++ toString i).startsWith copyPrefix = true
  rw [String.startsWith_string_iff, String.toList_append]
  exact ⟨_, rfl⟩

private theorem bound (t : Store) (a : ActId) (args extra : Args)
    (reserved : ∀ arg ∈ extra, arg.1.startsWith copyPrefix = true)
    (name : String) (plain : name.startsWith copyPrefix = false)
    (empty : t.root? (.binding a name) = none) :
    (bindArgs t a (args ++ extra)).root? (.binding a name) =
      (bindArgs {} a args).root? (.binding a name) := by
  change ((args ++ extra).foldl (writeArg a) (t.beginActivation a)).root? _ = _
  rw [List.foldl_append, foldOther]
  · exact foldSame (t.beginActivation a) (({} : Store).beginActivation a) a name args empty
  · intro arg h eq
    have same : name = arg.1 := (Root.binding.inj eq).2
    rw [same, reserved arg h] at plain
    contradiction

/-! ## What either launch adds at each index -/

private def records (o : StrandId) (site : Nat) (taken : Bool) :
    Nat → Nat → Nat → List (StrandId × MemberKey)
  | _, _, 0 => []
  | d, k, len + 1 =>
    (o ++ [d], ⟨o, site, k, taken⟩) :: records o site taken (d + 1) (k + 1) len

private theorem recordAt (o : StrandId) (site : Nat) (taken : Bool) (d k len j : Nat)
    (hj : j < len) :
    (records o site taken d k len)[j]? =
      some (o ++ [d + j], ⟨o, site, k + j, taken⟩) := by
  induction len generalizing d k j with
  | zero => omega
  | succ len ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [records, List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1] using
        ih (d + 1) (k + 1) j (by omega)

private theorem recordSize (o : StrandId) (site : Nat) (taken : Bool) (d k len : Nat) :
    (records o site taken d k len).length = len := by
  induction len generalizing d k <;> simp_all [records]

private def bump (c : Counts) (len : Nat) : Counts := { c with started := c.started + len }

private structure Batch (m n : Machine P) (o : StrandId) (site k : Nat)
    (taken : Bool) (es : Entries P) : Prop where
  count : n.counts o = bump (m.counts o) es.length
  other : ∀ x, x ≠ o → n.counts x = m.counts x
  members : n.members = m.members ++ records o site taken (m.counts o).started k es.length
  acts : ∀ a, a ∈ n.store.acts ↔ a ∈ m.store.acts ∨
    ∃ j, j < es.length ∧ a = (o ++ [(m.counts o).started + j], 0)
  roots : RootsExist m.store → RootsExist n.store
  keep : ∀ a name, (∀ j, j < es.length → a ≠ (o ++ [(m.counts o).started + j], 0)) →
    n.store.root? (.binding a name) = m.store.root? (.binding a name)
  args : ∀ j e, es[j]? = some e → ∀ name : String, name.startsWith copyPrefix = false →
    let a : ActId := (o ++ [(m.counts o).started + j], 0)
    m.store.root? (.binding a name) = none →
      n.store.root? (.binding a name) = (bindArgs {} a e.2).root? (.binding a name)
  record : n.record = m.record
  ended : n.ended = m.ended

variable {site k : Nat} {taken : Bool} {es : Entries P}

private theorem Batch.nil (m : Machine P) (o : StrandId) (site k : Nat) (taken : Bool) :
    Batch m m o site k taken [] := by
  constructor <;> simp [records, bump]

private theorem Batch.cons {e : P × Args} {extra : Args}
    (reserved : ∀ arg ∈ extra, arg.1.startsWith copyPrefix = true)
    (count : u.counts o = bump (m.counts o) 1)
    (other : ∀ x, x ≠ o → u.counts x = m.counts x)
    (members : u.members = m.members ++ [(o ++ [(m.counts o).started], ⟨o, site, k, taken⟩)])
    (store : u.store = bindArgs m.store (o ++ [(m.counts o).started], 0) (e.2 ++ extra))
    (record : u.record = m.record) (ended : u.ended = m.ended)
    (tail : Batch u n o site (k + 1) taken es) :
    Batch m n o site k taken (e :: es) := by
  have offset (j : Nat) : (u.counts o).started + j = (m.counts o).started + (j + 1) := by
    rw [count]; simp only [bump]; omega
  have apart (j : Nat) : ((o ++ [(m.counts o).started], 0) : ActId) ≠
      (o ++ [(u.counts o).started + j], 0) := by
    simp [offset]
  refine ⟨?_, fun x h => (tail.other x h).trans (other x h), ?_, ?_,
    ?_, ?_, ?_, tail.record.trans record,
    tail.ended.trans ended⟩
  · rw [tail.count, count]
    simp [bump, Nat.add_assoc, Nat.add_comm 1]
  · rw [tail.members, members, count, List.length_cons, records, List.append_assoc]
    rfl
  · intro a
    rw [tail.acts, store, bindActs, List.mem_cons, List.length_cons]
    constructor
    · rintro ((rfl | h) | ⟨j, hj, rfl⟩)
      · exact .inr ⟨0, Nat.zero_lt_succ _, rfl⟩
      · exact .inl h
      · exact .inr ⟨j+1, Nat.succ_lt_succ hj, by rw [offset]⟩
    · rintro (h | ⟨_ | j, hj, rfl⟩)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr ⟨j, Nat.lt_of_succ_lt_succ hj, by rw [offset]⟩
  · intro h
    apply tail.roots
    rw [store]
    exact h.bind _ _
  · intro a name away
    rw [tail.keep, store]
    · exact bindOther _ _ _ _ _ (away 0 (Nat.zero_lt_succ _))
    intro j hj
    rw [offset]
    exact away _ (Nat.succ_lt_succ hj)
  · intro j x hx name plain
    dsimp only
    cases j with
    | zero =>
      have eq : e = x := Option.some.inj hx
      subst x
      intro empty
      rw [tail.keep _ _ (fun j _ => apart j), store]
      exact bound _ _ _ _ reserved name plain empty
    | succ j =>
      intro empty
      have h := tail.args j x hx name plain
      dsimp only at h
      rw [offset] at h
      apply h
      rw [store, bindOther]
      · exact empty
      · rw [← offset]
        exact (apart j).symm

/-- The output of one constructor per entry, in entry order. -/
private def column {α : Type} (project : Nat → P × Args → α) : Nat → Entries P → List α
  | _, [] => []
  | d, e :: rest => project d e :: column project (d + 1) rest

private theorem columnSize {α : Type} (project : Nat → P × Args → α) (d : Nat) (es : Entries P) :
    (column project d es).length = es.length := by
  induction es generalizing d <;> simp_all [column]

private theorem columnAt {α : Type} (project : Nat → P × Args → α) (d : Nat)
    {j : Nat} {e : P × Args} (h : es[j]? = some e) :
    (column project d es)[j]? = some (project (d + j) e) := by
  induction es generalizing d j with
  | nil => simp at h
  | cons a es ih =>
    cases j with
    | zero =>
      cases Option.some.inj h
      rfl
    | succ j =>
      rw [column, List.getElem?_cons_succ, ih (d+1) (j := j) h]
      rw [show d + 1 + j = d + j.succ by omega]

private theorem columnMem {α : Type} {project : Nat → P × Args → α} {d : Nat} {v : α}
    (h : v ∈ column project d es) :
    ∃ j e, es[j]? = some e ∧ v = project (d + j) e := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  rw [columnSize] at lt
  have he := List.getElem?_eq_getElem lt
  exact ⟨j, _, he, Option.some.inj (hj.symm.trans (columnAt project d he))⟩

private def childId (o : StrandId) (d : Nat) (_ : P × Args) := o ++ [d]

private def childFrame (o : StrandId) (d : Nat) (e : P × Args) : Frame P :=
  { point := e.1, act := (o ++ [d], 0), origin := o ++ [d] }

private def childStrand (s o : StrandId) (cells : List Cell) (r : StrandReach)
    (d : Nat) (e : P × Args) : Strand P :=
  let z := o ++ [d]
  { id := z, frames := [childFrame o d e], member := true, starter := s,
    redirect := (((List.range cells.length).zip cells).map fun (i, cl) =>
      (cl.cell, copyPlace (z, 0) i)) ++ r.redirect,
    within := r.holding, withinReadOnly := r.readOnly }

private theorem started (m : Machine P) (s o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (es : Entries P) :
    let out := startMembers m s o site cells r k es
    Batch m out.1 o site k true es ∧
    out.1.strands = m.strands ++ column (childStrand s o cells r) (m.counts o).started es ∧
    out.2 = column (childId o) (m.counts o).started es := by
  induction es generalizing m k with
  | nil => exact ⟨Batch.nil _ _ _ _ _, (List.append_nil _).symm, rfl⟩
  | cons e rest ih =>
    obtain ⟨entry, args⟩ := e
    let c := m.counts o
    let z := o ++ [c.started]
    let a : ActId := (z, 0)
    let t := childStrand s o cells r c.started (entry, args)
    let v : Machine P :=
      { m with store := bindArgs m.store a (args ++ copies cells),
               strands := m.strands ++ [t], members := m.members ++ [(z, ⟨o, site, k, true⟩)] }
    let u := (v.setCounts o (bump c 1)).emit s (.start z :: bindEvents a args)
    have count : u.counts o = bump (m.counts o) 1 := by
      unfold u
      rw [emitCounts, countsSet, if_pos rfl]
    have other (x : StrandId) (ne : x ≠ o) : u.counts x = m.counts x := by
      unfold u
      rw [emitCounts, countsSet, if_neg ne]
      rfl
    obtain ⟨tail, strands, ids⟩ := ih u (k + 1)
    simp only [startMembers]
    refine ⟨Batch.cons (copyNames cells) count other ?_ ?_ ?_ ?_ tail, ?_, ?_⟩
    · exact emitMembers _ _ _
    · exact Machine.emit_store _ _ _
    · exact Machine.emit_record _ _ _
    · exact emitEnded _ _ _
    · have push : u.strands = m.strands ++ [t] := Machine.emit_strands _ _ _
      rw [count, push, List.append_assoc] at strands
      exact strands
    · rw [count] at ids
      exact congrArg (List.cons z) ids

private theorem ordered (m : Machine P) (o : StrandId) (site k : Nat) (es : Entries P) :
    let out := inOrderMembers m o site k es
    Batch m out.1 o site k false es ∧ out.1.strands = m.strands ∧
    out.2 = column (childFrame o) (m.counts o).started es := by
  induction es generalizing m k with
  | nil => exact ⟨Batch.nil _ _ _ _ _, rfl, rfl⟩
  | cons e rest ih =>
    obtain ⟨entry, args⟩ := e
    let c := m.counts o
    let z := o ++ [c.started]
    let v : Machine P :=
      { m with store := bindArgs m.store (z, 0) args,
               members := m.members ++ [(z, ⟨o, site, k, false⟩)] }
    let u := v.setCounts o (bump c 1)
    have count : u.counts o = bump (m.counts o) 1 := by
      unfold u
      rw [countsSet, if_pos rfl]
    have other (x : StrandId) (ne : x ≠ o) : u.counts x = m.counts x := by
      unfold u
      rw [countsSet, if_neg ne]
      rfl
    obtain ⟨tail, strands, frames⟩ := ih u (k + 1)
    simp only [inOrderMembers]
    refine ⟨Batch.cons (extra := []) (by simp) count other rfl ?_ rfl rfl tail, strands, ?_⟩
    · simp only [List.append_nil]; rfl
    · rw [count] at frames
      exact congrArg (List.cons (childFrame o c.started (entry, args))) frames

/-! ## Reading a row after earlier writes in the same row -/

private theorem deepEdit {v v' : Owned} {i j : Nat} {rest : Path} {x : Option Owned}
    (h : v.setAt (i :: j :: rest) x = some v') :
    ∃ h t ps ps' w w', v = .agg h t ps ∧ ps.get? i = some (some w) ∧
      w.setAt (j :: rest) x = some w' ∧ ps.set? i (some w') = some ps' ∧ v' = .agg h t ps' := by
  cases v <;> simp only [Owned.setAt] at h <;> try contradiction
  split at h <;> try contradiction
  rename_i w old
  split at h <;> try contradiction
  rename_i w' edit
  obtain ⟨ps', put, rfl⟩ := rel_map_some h
  exact ⟨_, _, _, _, _, _, rfl, old, edit, put, rfl⟩

/-- Follow the two paths until they separate or one ends. Equal old
subtrees are needed only when the observed path ends first. -/
private theorem pairedEdit {x : Option Owned} {v w v' w' : Owned} (p q : Path)
    (left : v.setAt p x = some v') (right : w.setAt p x = some w')
    (same : v.at? q = w.at? q) : v'.at? q = w'.at? q := by
  induction p generalizing v w v' w' q with
  | nil => cases v <;> simp [Owned.setAt] at left
  | cons i p ih =>
    cases q with
    | nil =>
      simp only [Owned.at?, Option.some.injEq] at same
      subst w
      rw [Option.some.inj (left.symm.trans right)]
    | cons j q =>
      cases p with
      | nil =>
        obtain ⟨_, _, _, _, rfl, a, rfl⟩ := WinFacts.setAt_one left
        obtain ⟨_, _, _, _, rfl, b, rfl⟩ := WinFacts.setAt_one right
        by_cases eq : j = i
        · subst j
          simp only [Owned.at?, WinFacts.get?_set?_self _ _ _ _ a,
            WinFacts.get?_set?_self _ _ _ _ b]
        · simpa only [Owned.at?, WinFacts.get?_set?_ne _ _ _ _ _ a eq,
            WinFacts.get?_set?_ne _ _ _ _ _ b eq] using same
      | cons k ks =>
        obtain ⟨_, _, _, _, _, _, rfl, ga, ea, a, rfl⟩ := deepEdit left
        obtain ⟨_, _, _, _, _, _, rfl, gb, eb, b, rfl⟩ := deepEdit right
        by_cases eq : j = i
        · subst j
          simp only [Owned.at?, ga, gb] at same
          simp only [Owned.at?, WinFacts.get?_set?_self _ _ _ _ a,
            WinFacts.get?_set?_self _ _ _ _ b]
          exact ih q ea eb same
        · simpa only [Owned.at?, WinFacts.get?_set?_ne _ _ _ _ _ a eq,
            WinFacts.get?_set?_ne _ _ _ _ _ b eq] using same

private theorem putOther {a b : Store} {p q : Place} {x : Option Held}
    (put : a.put p x = some b) (ne : q.root ≠ p.root) : b.get? q = a.get? q := by
  unfold Store.put at put
  split at put
  · cases put
    exact Store.get?_setRoot_other _ _ ne
  · split at put <;> try contradiction
    all_goals
      obtain ⟨_, _, rfl⟩ := rel_map_some put
      exact Store.get?_setRoot_other _ _ ne

private theorem putPart {a b : Store} {r : Root} {i : Nat} {path : Path} {x : Option Held}
    (ok : a.put ⟨r, i :: path⟩ x = some b) :
    ∃ v v' y, a.root? r = some (.owned v) ∧ x = y.map Held.owned ∧
      v.setAt (i :: path) y = some v' ∧ b.root? r = some (.owned v') := by
  simp only [Store.put] at ok
  split at ok <;> try contradiction
  · rename_i v prior
    obtain ⟨v', edit, rfl⟩ := rel_map_some ok
    exact ⟨v, v', none, prior, rfl, edit, Store.root?_setRoot_self _ _ _⟩
  · rename_i v w prior
    obtain ⟨v', edit, rfl⟩ := rel_map_some ok
    exact ⟨v, v', some w, prior, rfl, edit, Store.root?_setRoot_self _ _ _⟩

private theorem ownedInj {a b : Option Owned} (h : a.map Held.owned = b.map Held.owned) :
    a = b := by
  cases a <;> cases b <;> simp_all

private theorem pairedPut {a b a' b' : Store} {p q : Place} {x : Option Held}
    (left : a.put p x = some a') (right : b.put p x = some b')
    (same : a.get? q = b.get? q) : a'.get? q = b'.get? q := by
  by_cases eq : q.root = p.root
  · obtain ⟨r, path⟩ := p
    obtain ⟨t, rest⟩ := q
    change t = r at eq
    subst t
    cases path with
    | nil =>
      cases Option.some.inj left
      cases Option.some.inj right
      simp only [Store.get?, Store.root?_setRoot_self]
    | cons i path =>
      obtain ⟨v, v', y, h, hx, e, h'⟩ := putPart left
      obtain ⟨w, w', z, g, gx, f, g'⟩ := putPart right
      cases ownedInj (hx.symm.trans gx)
      cases rest with
      | nil =>
        simp only [Store.get?_root, h, g, Option.some.injEq, Held.owned.injEq] at same
        subst w
        rw [Store.get?_root, Store.get?_root, h', g', Option.some.inj (e.symm.trans f)]
      | cons j q =>
        simp only [Store.get?, h, g] at same
        simp only [Store.get?, h', g']
        exact congrArg (Option.map Held.owned) (pairedEdit _ _ e f (ownedInj same))
  · rw [putOther left eq, putOther right eq, same]

private def SameOperands (events : List RowEvent) (a b : Store) : Prop :=
  ∀ access ∈ RowEvent.accesses events, a.get? access.place = b.get? access.place

private theorem SameOperands.put {events : List RowEvent} {a b a' b' : Store}
    {p : Place} {x : Option Held} (same : SameOperands events a b)
    (left : a.put p x = some a') (right : b.put p x = some b') :
    SameOperands events a' b' :=
  fun access h => pairedPut left right (same access h)

private theorem SameOperands.read {events : List RowEvent} {a b t final : Store} {v w : Held}
    {r : StrandReach} {row : Row P} {acc : List RowEvent} {access : Access}
    {value : Option Held} {ctl : Control P} (same : SameOperands events a b)
    (left : a.get? access.place = some v) (right : b.get? access.place = some w)
    (run : execRow r row t (acc ++ [.access access value]) = .ok final events ctl) :
    v = w := by
  obtain ⟨more, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ run
  have mem : access ∈ RowEvent.accesses events := by rw [eq]; simp [RowEvent.accesses]
  exact Option.some.inj (left.symm.trans ((same access mem).trans right))


private theorem rowControl {r : StrandReach} {row : Row P} {a b a' b' : Store}
    {acc evs log : List RowEvent} {actual solo : Control P}
    (left : execRow r row a acc = .ok a' evs actual)
    (right : execRow r row b acc = .ok b' log solo)
    (same : SameOperands log a b) : actual = solo := by
  induction row generalizing a b acc with
  | outside => simp [execRow] at left
  | finish =>
    simp only [execRow, RowResult.ok.injEq] at left right
    exact left.2.2.symm.trans right.2.2
  | read p k ih =>
    rw [execRow] at left right
    split at left <;> try contradiction
    rename_i v _ hv
    split at right <;> try contradiction
    rename_i w _ hw
    cases same.read hv hw right
    exact ih _ left right same
  | consume p k mark ih =>
    rw [execRow] at left right
    split at left <;> try contradiction
    rename_i v t _ hv put
    split at right <;> try contradiction
    rename_i w u _ hw put'
    cases same.read hv hw right
    exact ih _ left right (same.put put put')
  | write p v next ih =>
    rw [execRow] at left right
    split at left <;> try contradiction
    rename_i t _ put
    split at right <;> try contradiction
    rename_i u _ put'
    exact ih left right (same.put put put')
  | claim p update k ih =>
    rw [execRow] at left right
    split at left <;> try contradiction
    rename_i v _ hv
    split at right <;> try contradiction
    rename_i w _ hw
    split at right
    · rename_i no
      cases same.read hv hw right
      rw [no] at left
      exact ih _ left right same
    · rename_i x changed
      split at right <;> try contradiction
      rename_i u put'
      cases same.read hv hw right
      simp only [changed] at left
      split at left <;> try contradiction
      rename_i t put
      exact ih _ left right (same.put put put')

private theorem putActs {a b : Store} {p : Place} {x : Option Held}
    (h : a.put p x = some b) : b.acts = a.acts := by
  unfold Store.put at h
  split at h
  · cases h; cases x <;> rfl
  · split at h <;> try contradiction
    all_goals
      obtain ⟨_, _, rfl⟩ := rel_map_some h
      rfl

private theorem rowFacts {r : StrandReach} {row : Row P} {a b : Store}
    {evs : List RowEvent} {ctl : Control P}
    (h : execRow r row a [] = .ok b evs ctl) :
    b.acts = a.acts ∧ ∀ x ∈ RowEvent.accesses evs,
      x.admitted r.holding = true ∨ x.admitted r.writeHolding = true := by
  refine execRow_induction _ _ _ _ _ _ h (fun t acc =>
    t.acts = a.acts ∧ ∀ x ∈ RowEvent.accesses acc,
      x.admitted r.holding = true ∨ x.admitted r.writeHolding = true) ⟨rfl, by simp [RowEvent.accesses]⟩ ?_
  intro row s acc x added next t _ advance _ prior
  constructor
  · refine Eq.trans ?_ prior.1
    cases advance with
    | read => rfl
    | consume _ _ _ put => exact putActs put
    | write _ _ put => exact putActs put
    | claim _ _ _ _ put =>
      split at put
      · cases put; rfl
      · exact putActs put
  · intro y hy
    have append : RowEvent.accesses (acc ++ added) = RowEvent.accesses acc ++ [x] := by
      rw [← advance.one_access]
      simp only [RowEvent.accesses, List.filterMap_append]
    rw [append, List.mem_append, List.mem_singleton] at hy
    rcases hy with old | rfl
    · exact prior.2 _ old
    cases advance with
    | read _ hd _ => exact .inl (Bool.and_eq_true_iff.mp hd).2
    | consume _ hd _ _ => exact .inr (Bool.and_eq_true_iff.mp hd).2
    | write _ hd _ => exact .inr (Bool.and_eq_true_iff.mp hd).2
    | claim _ hd _ _ _ => exact .inr (Bool.and_eq_true_iff.mp hd).2

private theorem selected {t : Strand P} {f : Frame P} {source : Place → Prop} {w : ObjId}
    (h : SelectsHandle n.store t f source w) :
    SelectsHandle n.store t f (fun _ => True) w := by
  induction h with
  | selected _ localTo get mem kind => exact .selected trivial localTo get mem kind
  | frozen _ _ root get mem ih => exact .frozen ih trivial root get mem

private theorem rowStorage {t : Strand P} {f : Frame P} {env : Env} {evs : List RowEvent}
    {row : Row P} {ctl : Control P} {store : Store} {a : Access}
    (run : execRow t.reach row n.store [] = .ok store evs ctl)
    (frame : f ∈ t.frames) (sources : RowSources env n t f evs ctl)
    (words : ∀ x ∈ RowEvent.accesses evs, x.shared = true → n.privateWord t.id x.place.root = true)
    (mem : a ∈ RowEvent.accesses evs) : MemberStorage n t a.place := by
  have allowed := (rowFacts run).2 a mem
  obtain ⟨prior, rest, eq⟩ := List.append_of_mem mem
  have source := sources.2.2.1.1 prior a rest eq
  unfold MemberStorage
  cases root : a.place.root with
  | state w =>
    rcases allowed with read | write
    · simpa [Access.admitted, root] using read
    · unfold StrandReach.writeHolding at write
      split at write <;> simp [Access.admitted, root] at write
      exact write
  | frozen w =>
    simp only [HandleSource, root] at source
    exact ⟨f, frame, selected source.1⟩
  | word w =>
    have shared : a.shared = true := by
      simp [Access.shared, root]
      simp [Access.admitted, root] at allowed
      grind
    simp only [HandleSource, root] at source
    exact ⟨by simpa only [root] using words a mem shared, by simpa only [root] using source.2⟩
  | _ => trivial

/-! ## Allocation along a path -/

/-- The last component of an origin has already been issued by its parent.
Activation zero alone is no evidence of that fact. -/
private def Used (m : Machine P) (z : StrandId) : Prop :=
  z = [] ∨ ∃ x i, z = x ++ [i] ∧ i < (m.counts x).started

private theorem Used.fresh {i : Nat} (le : (m.counts o).started ≤ i) :
    ¬ Used m (o ++ [i]) := by
  rintro (empty | ⟨x, j, eq, lt⟩)
  · simp at empty
  · have rev := congrArg List.reverse eq
    simp at rev
    obtain ⟨rfl, rfl⟩ := rev
    omega

private def Wider (m n : Machine P) := ∀ z, Used m z → Used n z

private theorem wider (h : ∀ x, (m.counts x).started ≤ (n.counts x).started) : Wider m n := by
  rintro z (rfl | ⟨x, i, eq, lt⟩)
  · exact .inl rfl
  · exact .inr ⟨x, i, eq, Nat.lt_of_lt_of_le lt (h x)⟩

private def Frames (m : Machine P) (s : StrandId) (fs : List (Frame P)) : Prop :=
  ∀ f ∈ fs, Used m f.origin ∧ s <+: f.origin

private def Thread (m : Machine P) (t : Strand P) : Prop :=
  Used m t.id ∧ Frames m t.id t.frames

private structure Valid (m : Machine P) : Prop where
  record : m.record = true
  roots : RootsExist m.store
  acts : ∀ a ∈ m.store.acts, Used m a.1
  strands : ∀ t ∈ m.strands, Thread m t

private theorem initial [Code C P] (c : C) : Valid (Machine.start c) := by
  refine ⟨rfl, by simp [RootsExist, Machine.start], ?_, ?_⟩
  · intro a h
    cases List.mem_singleton.mp h
    exact .inl rfl
  · intro t h
    cases List.mem_singleton.mp h
    refine ⟨.inl rfl, ?_⟩
    intro f hf
    cases List.mem_singleton.mp hf
    exact ⟨.inl rfl, ⟨[], rfl⟩⟩

private theorem Frames.cons {f : Frame P} {fs : List (Frame P)}
    (head : Used m f.origin ∧ s <+: f.origin) (tail : Frames m s fs) :
    Frames m s (f :: fs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | h
  · exact head
  · exact tail g h

private theorem Thread.later {t : Strand P} (ht : Thread m t) (h : Wider m n) : Thread n t :=
  ⟨h _ ht.1, fun f hf => ⟨h _ (ht.2 f hf).1, (ht.2 f hf).2⟩⟩

private theorem Thread.goto {t : Strand P} (h : Thread m t) (next : P) :
    Thread m (t.goto next) := by
  cases eq : t.frames with
  | nil => simpa only [Strand.goto, eq] using h
  | cons f fs =>
    simp only [Strand.goto, eq]
    refine ⟨h.1, Frames.cons (h.2 f (by rw [eq]; simp)) ?_⟩
    exact fun g hg => h.2 g (by rw [eq]; exact List.mem_cons_of_mem _ hg)

private theorem Valid.set (h : Valid m) (t : Strand P) (good : Thread m t) :
    Valid (m.setStrand t) := by
  refine ⟨h.record, h.roots, h.acts, ?_⟩
  intro u hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  split
  · exact good
  · exact h.strands v hv

private theorem Valid.commit (h : Valid m) (eff : List Effect) : Valid (commit m eff) :=
  ⟨h.record, h.roots, h.acts, h.strands⟩

/-- Intermediate operations that neither register members nor end execution. -/
private structure Keeps (m n : Machine P) : Prop where
  valid : Valid n
  up : Wider m n
  members : n.members = m.members
  live : n.ended = m.ended
  log : m.trace.toList <+: n.trace.toList

namespace Keeps

private theorem refl (h : Valid m) : Keeps m m :=
  ⟨h, fun _ hx => hx, rfl, rfl, ⟨[], List.append_nil _⟩⟩

private theorem trans (a : Keeps m n) (b : Keeps n u) : Keeps m u :=
  ⟨b.valid, fun z h => b.up z (a.up z h), b.members.trans a.members,
    b.live.trans a.live, a.log.trans b.log⟩

private theorem emit (h : Keeps m n) (s : StrandId) (ks : List EvKind) :
    Keeps m (n.emit s ks) := by
  unfold Machine.emit
  split
  · exact ⟨⟨h.valid.record, h.valid.roots, h.valid.acts, h.valid.strands⟩, h.up,
      h.members, h.live, h.log.trans ⟨ks.map (fun k => (⟨s, k, n.originOf s⟩ : Event)), by simp⟩⟩
  · exact h

private theorem set (h : Keeps m n) (t : Strand P) (ht : Thread m t) :
    Keeps m (n.setStrand t) :=
  ⟨h.valid.set t (ht.later h.up), h.up, h.members, h.live, h.log⟩

private theorem obj (h : Keeps m n) (x : ObjId) (ob : Obj) : Keeps m (n.setObj x ob) :=
  ⟨⟨h.valid.record, h.valid.roots, h.valid.acts, h.valid.strands⟩, h.up, h.members, h.live, h.log⟩

private theorem claims (h : Keeps m n) (xs : List Access) : Keeps m (n.noteClaims xs) := by
  induction xs generalizing n with
  | nil => exact h
  | cons a xs ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    apply ih
    split <;> try exact h
    split <;> first | exact h | exact h.obj _ _

private theorem store (h : Keeps m n) (v : Store) (roots : RootsExist v)
    (acts : ∀ a ∈ v.acts, Used n a.1) : Keeps m { n with store := v } :=
  ⟨⟨h.valid.record, roots, acts, h.valid.strands⟩, h.up, h.members, h.live, h.log⟩

private theorem put (h : Keeps m n) {p : Place} {v : Store} {x : Option Held}
    (ok : n.store.put p x = some v) (roots : RootsExist v) : Keeps m { n with store := v } :=
  h.store v roots (by rw [putActs ok]; exact h.valid.acts)

private theorem dropMany (h : Keeps m n) (acts : List ActId) :
    Keeps m { n with store := acts.foldl Store.dropActivation n.store } := by
  induction acts generalizing n with
  | nil => exact h
  | cons a rest ih =>
    have d := h.store (n.store.dropActivation a) (h.valid.roots.drop a)
      (fun x hx => h.valid.acts x (List.mem_filter.mp hx).1)
    exact ih d

private theorem count (h : Keeps m n) (x : StrandId) (c : Counts)
    (le : (n.counts x).started ≤ c.started) : Keeps m (n.setCounts x c) := by
  have w : Wider n (n.setCounts x c) := by
    apply wider
    intro y
    rw [countsSet]
    split
    · subst y; exact le
    · exact Nat.le_refl _
  exact ⟨⟨h.valid.record, h.valid.roots, fun a ha => w _ (h.valid.acts a ha),
    fun t ht => (h.valid.strands t ht).later w⟩, fun z hz => w z (h.up z hz),
    h.members, h.live, h.log⟩

private theorem write (h : Keeps m n) {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite n s hs p v = .ok u) : Keeps m u := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t hd hp
  cases ok
  exact (h.put hp (h.valid.roots.of_access hd hp)).emit _ _

private theorem creation (h : Keeps m n) {hs : List ObjId} {x : ObjId} {k : ObjKind}
    {walk : Owned → List ObjId} {v : Owned} {p : Place}
    (ok : create n s hs x k walk v p = .ok u) : Keeps m u := by
  unfold create at ok
  refine Keeps.write (Keeps.emit ?_ _ _) ok
  exact ⟨⟨h.valid.record, h.valid.roots.set (by cases k <;> intros <;> rfl),
    h.valid.acts, h.valid.strands⟩, h.up, h.members, h.live, h.log⟩

private theorem shared (h : Keeps m n) {hs : List ObjId} {x : ObjId} {p : Place}
    (ok : share n s hs x p = .ok u) : Keeps m u := by
  unfold share at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ((h.obj _ _).emit _ _).write ok

private theorem beginAtomic (h : Keeps m n) {x : ObjId}
    (ok : beginStatement n s x = .ok u) : Keeps m u := by
  unfold beginStatement at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact (h.obj _ _).emit _ _)

variable {ps : List Pending}

private theorem endOne (h : Keeps m n) {x : ObjId} {dest : Option Place}
    (ok : endHandle n s x dest = .ok (u, ps)) : Keeps m u := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact (h.obj _ _).emit _ _)

private theorem endMany (h : Keeps m n) {xs : List ObjId}
    (ok : endHandles n s xs = .ok (u, ps)) : Keeps m u := by
  induction xs generalizing n ps with
  | nil => cases ok; exact h
  | cons x xs ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i v a first
    split at ok <;> try contradiction
    rename_i w b rest
    cases ok
    exact ih (h.endOne first) rest

private theorem endAtomic (h : Keeps m n) {xs : List ObjId}
    (ok : completeStatement n s xs = .ok (u, ps)) : Keeps m u := by
  induction xs generalizing n ps with
  | nil => cases ok; exact h
  | cons x xs ih =>
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i v a first
    split at ok <;> try contradiction
    rename_i w b rest
    cases ok
    exact ih ((h.emit _ _).endOne first) rest

private theorem closed (h : Keeps m n) {hs : List ObjId} {handle dest : Place}
    (ok : close n s hs handle dest = .ok (u, ps)) : Keeps m u := by
  simp only [close] at ok
  split at ok <;> try contradiction
  rename_i x store hd _ _ put
  exact ((h.put put (h.valid.roots.of_access hd put)).emit _ _).endOne ok

private theorem released (h : Keeps m n) {p : Place} {walk : Owned → List ObjId}
    (ok : release walk n s p = .ok (u, ps)) : Keeps m u := by
  unfold release at ok
  split at ok <;> try contradiction
  rename_i v store hg hp
  have existsRoot : n.store.rootExists p.root = true := by
    cases he : n.store.root? p.root with
    | some x => exact h.valid.roots _ _ (ov_root?_mem he)
    | none => cases path : p.path <;> simp [Store.get?, path, he] at hg
  have changed := (h.put hp (h.valid.roots.put existsRoot hp)).emit s
    [.access {kind := .consume, place := p}]
  repeat' split at ok
  all_goals first | (cases ok; exact changed) | exact changed.endMany ok |
    exact (changed.emit _ _).endMany ok

private theorem life (h : Keeps m n) {x : ObjId} {dest : Option Place}
    (ok : endOfLife n s x dest = .ok (u, ps)) : Keeps m u := by
  unfold endOfLife at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · split at ok <;> try contradiction
    cases ok
    exact (h.obj _ _).emit _ _
  · split at ok <;> try contradiction
    rename_i hex
    simp [Store.placeExists] at hex
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i hp
    cases ok
    refine Keeps.emit (Keeps.store ((h.obj _ _).emit _ _) _ ?_ ?_) _ _
    · apply RootsExist.put_after_removal _ _ hp
      · exact ((h.obj _ _).emit _ _).valid.roots
      · exact hex.1.1
    · rw [putActs hp]
      exact ((h.obj _ _).emit _ _).valid.acts

private theorem reduce (h : Keeps m n) {r : StrandReach} {acts : List ActId} {i : Nat}
    {cells : List Cell} (ok : reduceCells n s r acts i cells = .ok u) : Keeps m u := by
  induction cells generalizing n i with
  | nil => cases ok; exact h
  | cons cl cells ih =>
    rw [reduceCells] at ok
    split at ok <;> try contradiction
    rename_i v first
    refine ih ?_ ok
    simp only [reduceCell] at first
    split at first
    · split at first <;> try contradiction
      split at first <;> try contradiction
      exact (h.emit _ _).write first
    · split at first
      · exact (h.emit _ _).write first
      · cases first; exact h.emit _ _

private theorem results (h : Keeps m n) {r : StrandReach} {ids : List StrandId}
    (ok : joinResults n s r ids = .ok u) : Keeps m u := by
  induction ids generalizing n with
  | nil => cases ok; exact h
  | cons id ids ih =>
    rw [joinResults] at ok
    split at ok <;> try exact ih h ok
    split at ok <;> try contradiction
    · split at ok <;> try contradiction
      rename_i v first
      exact ih (h.write first) ok
    · exact ih h ok

end Keeps

private theorem Batch.up (batch : Batch m n o site k taken es) : Wider m n := by
  apply wider
  intro x
  by_cases eq : x = o
  · rw [eq, batch.count]
    exact Nat.le_add_right _ _
  · rw [batch.other x eq]

private theorem Batch.issued (batch : Batch m n o site k taken es) {j : Nat}
    (lt : j < es.length) : Used n (o ++ [(m.counts o).started + j]) :=
  .inr ⟨o, _, rfl, by rw [batch.count]; exact Nat.add_lt_add_left lt _⟩

private theorem Batch.valid (batch : Batch m n o site k taken es) (ok : Valid m)
    (threads : ∀ t ∈ n.strands, Thread n t) : Valid n := by
  refine ⟨batch.record.trans ok.record, batch.roots ok.roots, ?_, threads⟩
  intro a ha
  rcases (batch.acts a).mp ha with old | ⟨j, lt, rfl⟩
  · exact batch.up _ (ok.acts _ old)
  · exact batch.issued lt

private theorem Batch.childThreads {cells : List Cell} {r : StrandReach}
    (batch : Batch m n o site k true es) (ok : Valid m)
    (strands : n.strands = m.strands ++ column (childStrand s o cells r) (m.counts o).started es) :
    Valid n := by
  apply batch.valid ok
  intro t h
  rw [strands] at h
  rcases List.mem_append.mp h with old | born
  · exact (ok.strands _ old).later batch.up
  obtain ⟨j, e, he, rfl⟩ := columnMem born
  have used := batch.issued (List.getElem?_eq_some_iff.mp he).1
  refine ⟨used, ?_⟩
  intro f hf
  cases List.mem_singleton.mp hf
  exact ⟨used, List.IsPrefix.refl _⟩

private theorem Batch.frames (batch : Batch m n o site k false es) (pre : s <+: o) :
    Frames n s (column (childFrame o) (m.counts o).started es) := by
  intro f h
  obtain ⟨j, e, he, rfl⟩ := columnMem h
  exact ⟨batch.issued (List.getElem?_eq_some_iff.mp he).1,
    pre.trans ⟨_, rfl⟩⟩

private theorem orderTrace (m : Machine P) (o : StrandId) (site k : Nat) (es : Entries P) :
    (inOrderMembers m o site k es).1.trace = m.trace := by
  induction es generalizing m k with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨entry, args⟩ := pair
    rw [inOrderMembers]
    exact ih _ _

private theorem Keeps.call (h : Valid m) {o : StrandId} (used : Used m o) (i : Nat)
    (args : Args) : Keeps m {m with store := bindArgs m.store (o, i) args} := by
  apply (Keeps.refl h).store _ (h.roots.bind _ _)
  intro a ha
  rw [bindActs] at ha
  rcases List.mem_cons.mp ha with rfl | old
  · exact used
  · exact h.acts _ old

private theorem spawn (h : Valid m) (o : StrandId) (entry : P) (args : Args) (dest : Option Place) :
    let c := m.counts o
    let z := o ++ [c.started]
    let child : Strand P :=
      { id := z, frames := [{ point := entry, act := (z, 0), origin := z }], resultTo := dest }
    let before : Machine P :=
      { m with store := bindArgs m.store (z, 0) args, strands := m.strands ++ [child] }
    Keeps m (before.setCounts o (bump c 1)) := by
  intro c z child before
  let after := before.setCounts o (bump c 1)
  have up : Wider m after := by
    apply wider
    intro x
    unfold after
    rw [countsSet]
    split
    · subst x; exact Nat.le_succ _
    · exact Nat.le_refl _
  have issued : Used after z :=
    .inr ⟨o, _, rfl, by unfold after; rw [countsSet, if_pos rfl]; exact Nat.lt_succ_self _⟩
  refine ⟨⟨h.record, h.roots.bind _ _, ?_, ?_⟩, up, rfl, rfl, List.IsPrefix.refl _⟩
  · intro a ha
    change a ∈ (bindArgs m.store (z, 0) args).acts at ha
    rw [bindActs] at ha
    rcases List.mem_cons.mp ha with rfl | old
    · exact issued
    · exact up _ (h.acts _ old)
  · intro t ht
    rcases List.mem_append.mp ht with old | new
    · exact (h.strands _ old).later up
    rw [List.mem_singleton.mp new]
    refine ⟨issued, ?_⟩
    intro f hf
    cases List.mem_singleton.mp hf
    exact ⟨issued, List.IsPrefix.refl _⟩

/-- Only a taken overlap can introduce a new taken pair. Recover its
index from the entire suffix, without assuming unique machine histories. -/
private structure ControlFacts (env : Env) (m n : Machine P) (t : Strand P) (f : Frame P)
    (ctl : Control P) : Prop where
  valid : Valid n
  keep : ∀ p ∈ m.members, p ∈ n.members
  birth : ∀ z key, (z, key) ∈ n.members → (z, key) ∉ m.members → key.taken = true →
    ∃ entries cells next, ctl = .overlap entries cells next ∧
      env.overlap f.origin (m.counts f.origin).sites = true ∧
      key.origin = f.origin ∧ key.site = (m.counts f.origin).sites ∧
      key.index < entries.length ∧ z ≠ []
  live : t.id ≠ [] → ctl.waits = false → n.ended = m.ended
  log : env.overlap f.origin (m.counts f.origin).sites = false → m.trace.toList <+: n.trace.toList

variable {env : Env} {t : Strand P} {f : Frame P} {fs : List (Frame P)}
  {ctl : Control P} {accs : List Access} {eff e : List Effect}

private theorem Keeps.control (h : Keeps m n) : ControlFacts env m n t f ctl := by
  refine ⟨h.valid, ?_, ?_, fun _ _ => h.live, fun _ => h.log⟩
  · rw [h.members]; exact fun _ hp => hp
  · rw [h.members]; exact fun _ _ hp absent => (absent hp).elim

private theorem stopped (ok : Valid m) (status : Held)
    (why : t.id = [] ∨ ctl.waits = true) :
    ControlFacts env m (({m with ended := some status} : Machine P).emit t.id [.ended]) t f ctl := by
  have valid : Valid ({m with ended := some status} : Machine P) :=
    ⟨ok.record, ok.roots, ok.acts, ok.strands⟩
  have endRun := (Keeps.refl valid).emit t.id [.ended]
  refine ⟨endRun.valid, ?_, ?_, ?_, fun _ => endRun.log⟩
  · rw [endRun.members]; exact fun _ h => h
  · rw [endRun.members]; exact fun _ _ hp absent => (absent hp).elim
  · intro ne no
    rcases why with eq | waits
    · exact (ne eq).elim
    · rw [no] at waits; contradiction

private theorem returned {result : Option Owned} (ok : Valid m) (id : Used m t.id)
    (rest : Frames m t.id fs)
    (step : applyControl env m t f fs (.ret result) accs eff = .next n e) :
    ControlFacts env m n t f (.ret result) := by
  simp only [applyControl] at step
  split at step <;> try contradiction
  split at step
  · rename_i ended
    cases step
    apply stopped ok
    left
    simpa using (Bool.and_eq_true_iff.mp ended).1
  split at step <;> try contradiction
  split at step <;> try contradiction
  cases fs with
  | nil =>
    cases step
    exact ((Keeps.refl ok).set _ ⟨id, rest⟩).control
  | cons g gs =>
    have before := ((Keeps.refl ok).emit t.id (activationEnd m.store f.act)).dropMany [f.act]
    simp only at step
    split at step
    · split at step <;> try contradiction
      rename_i v write
      cases step
      exact ((before.write write).set _ ⟨id, rest⟩).control
    · cases step
      exact (before.set _ ⟨id, rest⟩).control

private def incrementSite (m : Machine P) (o : StrandId) :=
  m.setCounts o {m.counts o with sites := (m.counts o).sites + 1}

private theorem incCount (m : Machine P) (o : StrandId) :
    (incrementSite m o).counts o = {m.counts o with sites := (m.counts o).sites + 1} := by
  rw [incrementSite, countsSet, if_pos rfl]

private theorem overlap {entries : Entries P} {cells : List Cell} {next : P}
    (ok : Valid m) (ht : Thread m t) (head : Used m f.origin ∧ t.id <+: f.origin)
    (rest : Frames m t.id fs)
    (step : applyControl env m t f fs (.overlap entries cells next) accs eff = .next n e) :
    ControlFacts env m n t f (.overlap entries cells next) := by
  let o := f.origin
  let site := (m.counts o).sites
  let v := incrementSite m o
  have inc : Keeps m v := (Keeps.refl ok).count _ _ (Nat.le_refl _)
  simp only [applyControl] at step
  split at step
  · rename_i choice
    cases step
    obtain ⟨batch, strands, _⟩ := started v t.id o site cells t.reach 0 entries
    have valid := batch.childThreads inc.valid strands
    refine ⟨valid.set _ ((ht.later inc.up).later batch.up), ?_, ?_,
      fun _ _ => batch.ended, fun no => by rw [choice] at no; contradiction⟩
    · intro p hp
      change p ∈ (startMembers v t.id o site cells t.reach 0 entries).1.members
      rw [batch.members]
      exact List.mem_append_left _ hp
    · intro z key hz absent taken
      change (z, key) ∈ (startMembers v t.id o site cells t.reach 0 entries).1.members at hz
      rw [batch.members] at hz
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ((List.mem_append.mp hz).resolve_left absent)
      have lt := (List.getElem?_eq_some_iff.mp hj).1
      rw [recordSize] at lt
      have eq := Option.some.inj (hj.symm.trans (recordAt _ _ _ _ _ _ j lt))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨entries, cells, next, rfl, choice, rfl, rfl, by simpa using lt, by simp⟩
  · cases step
    let out := inOrderMembers v o site 0 entries
    obtain ⟨batch, strands, frames⟩ := ordered v o site 0 entries
    have valid := batch.valid inc.valid (by
      rw [strands]
      exact fun x hx => (inc.valid.strands _ hx).later batch.up)
    let ks := (out.2.zip entries).flatMap fun (g, (_, args)) => bindEvents g.act args
    have noted : Keeps out.1 (out.1.emit t.id ks) := (Keeps.refl valid).emit _ _
    have up : Wider m out.1 := fun x hx => batch.up x (inc.up x hx)
    have stack : Frames out.1 t.id (out.2 ++ {f with point := next} :: fs) := by
      have added := batch.frames head.2
      change out.2 = _ at frames
      rw [frames]
      intro g hg
      rcases List.mem_append.mp hg with a | b
      · exact added _ a
      · have old : Frames m t.id ({f with point := next} :: fs) := Frames.cons head rest
        exact ⟨up _ (old g b).1, (old g b).2⟩
    have members : (out.1.emit t.id ks).members =
        m.members ++ records o site false (v.counts o).started 0 entries.length :=
      noted.members.trans batch.members
    refine ⟨noted.valid.set _ (Thread.later (t := {t with frames := out.2 ++ {f with point := next} :: fs})
      ⟨up _ ht.1, stack⟩ noted.up), ?_, ?_, fun _ _ => noted.live.trans batch.ended, ?_⟩
    · intro p hp
      change p ∈ (out.1.emit t.id ks).members
      rw [members]; exact List.mem_append_left _ hp
    · intro z key hz absent taken
      change (z, key) ∈ (out.1.emit t.id ks).members at hz
      rw [members] at hz
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ((List.mem_append.mp hz).resolve_left absent)
      have lt := (List.getElem?_eq_some_iff.mp hj).1
      rw [recordSize] at lt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hj.symm.trans (recordAt _ _ _ _ _ _ j lt)))
      cases taken
    · intro _
      have eq : out.1.trace = m.trace := orderTrace v o site 0 entries
      rw [← eq]
      exact noted.log

private theorem writeCount {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m s hs p v = .ok n) : n.counts = m.counts := by
  unfold lifecycleWrite at ok
  split at ok <;> try contradiction
  cases ok
  exact emitCounts _ _ _

private theorem control (ok : Valid m) (ht : Thread m t) (frames : t.frames = f :: fs)
    (step : applyControl env m t f fs ctl accs eff = .next n e) :
    ControlFacts env m n t f ctl := by
  have head := ht.2 f (by rw [frames]; simp)
  have rest : Frames m t.id fs := fun g hg => ht.2 g (by rw [frames]; exact List.mem_cons_of_mem _ hg)
  have here : ∀ next, Thread m {t with frames := {f with point := next} :: fs} :=
    fun _ => ⟨ht.1, Frames.cons head rest⟩
  have h := Keeps.refl ok
  cases ctl with
  | ret => exact returned ok ht.1 rest step
  | overlap => exact overlap ok ht head rest step
  | endExecution =>
    cases step
    exact stopped ok _ (.inr rfl)
  | goto next =>
    cases step
    exact (h.set _ (here next)).control
  | call entry args dest next =>
    simp only [applyControl] at step
    cases step
    refine Keeps.control (Keeps.set (Keeps.count ((Keeps.call ok head.1 _ args).emit _ _) _ _ ?_)
      _ ⟨ht.1, Frames.cons head (here next).2⟩)
    rw [emitCounts]; exact Nat.le_refl _
  | start entry args dest next =>
    simp only [applyControl] at step
    cases step
    exact (((spawn ok f.origin entry args dest).emit _ _).set _
      ⟨ht.1, Frames.cons head rest⟩).control
  | join | joinOne =>
    simp only [applyControl] at step
    try split at step <;> try contradiction
    cases step
    exact (h.set _ ⟨ht.1, Frames.cons head rest⟩).control
  | create kind walk value dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i u created
    cases step
    refine Keeps.control (Keeps.set ((h.creation created).count _ _ ?_) _ (here next))
    unfold create at created
    rw [writeCount created, emitCounts]
    exact Nat.le_refl _
  | share obj dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i u shared
    cases step
    exact ((h.shared shared).set _ (here next)).control
  | close handle dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i u ps closed
    cases step
    exact ((h.closed closed).set _ (here next)).control
  | scopeExit ends rel next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    cases step
    refine Keeps.control (Keeps.set ?_ _ (here next))
    split
    · exact h
    · exact h.emit _ _
  | atomicBegin =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    rename_i u begun
    cases step
    exact ((h.beginAtomic begun).set _ ht).control
  | atomicEnd next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i u ps ended
    cases step
    exact ((h.endAtomic ended).set _ (here next)).control
  | host =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    cases step
    refine Keeps.control (Keeps.set ((h.emit _ _).count _ _ ?_) _ ht)
    rw [emitCounts]; exact Nat.le_refl _
  | hostNow dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i u written
    cases step
    refine Keeps.control (Keeps.set (((h.emit _ _).write written).count _ _ ?_) _ (here next))
    rw [writeCount written, emitCounts]; exact Nat.le_refl _
  | input dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i u written
    cases step
    refine Keeps.control (Keeps.set ((h.write written).count _ _ ?_) _ (here next))
    rw [writeCount written]; exact Nat.le_refl _

private theorem pending {owed : Pending} (ok : Valid m) (ht : Thread m t)
    (step : pendingStep m t owed = .next n e) : Keeps m n := by
  cases owed <;> simp only [pendingStep] at step <;> split at step <;> try contradiction
  · rename_i u ps run
    cases step
    exact ((Keeps.refl ok).released run).set _ ht
  · rename_i u ps run
    cases step
    exact ((Keeps.refl ok).life run).set _ ht

private theorem atomic {i : ObjId} {header : Atomic} {seen : List (Held × Nat)}
    {next : P} (ok : Valid m) (ht : Thread m t)
    (step : atomicStep m t i header seen next = .next n e) : Keeps m n := by
  have h := Keeps.refl ok
  simp only [atomicStep] at step
  split at step
  · split at step <;> try contradiction
    cases step
    exact (h.emit _ _).set _ ht
  · split at step <;> try contradiction
    split at step <;> try contradiction
    · cases step
      exact (h.emit _ _).set _ (Thread.goto (t := {t with
        mode := .run, holding := [i], readOnly := header.readOnly}) ht next)
    · split at step <;> try contradiction
      cases step
      exact h.set _ ht

private theorem afterRow {row : Row P} {r : StrandReach} {store : Store} {evs : List RowEvent}
    (ok : Valid m) (run : execRow r row m.store [] = .ok store evs ctl) (s : StrandId) :
    Keeps m (m.afterRow s store evs) := by
  have a := (Keeps.refl ok).store store (ok.roots.row run) (by rw [(rowFacts run).1]; exact ok.acts)
  exact (a.emit _ _).claims _

end Launch
end Kernel
