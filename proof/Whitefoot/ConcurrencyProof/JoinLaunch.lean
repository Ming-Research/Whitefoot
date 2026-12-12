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
    rw [tail.keep, store, bindOther _ _ _ _ _ (away 0 (Nat.zero_lt_succ _))]
    intro j hj
    rw [offset]
    exact away _ (Nat.succ_lt_succ hj)
  · intro j x hx name plain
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
    let v : Machine P := { m with store := bindArgs m.store a (args ++ copies cells),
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
    let v : Machine P := { m with store := bindArgs m.store (z, 0) args,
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
  · rename_i v prior _
    obtain ⟨v', edit, rfl⟩ := rel_map_some ok
    exact ⟨v, v', none, prior, by assumption, edit, Store.root?_setRoot_self _ _ _⟩
  · rename_i v w prior _
    obtain ⟨v', edit, rfl⟩ := rel_map_some ok
    exact ⟨v, v', some w, prior, by assumption, edit, Store.root?_setRoot_self _ _ _⟩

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

end Launch
end Kernel
