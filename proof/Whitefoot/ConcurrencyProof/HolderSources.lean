module

public import Whitefoot.ConcurrencyProof.HolderSteps

/-! # The holder a use of an object comes from (#1950)

A step that uses an object creates it, or releases what is left of it after its
end of life, or ends a handle of it, or reaches it through a holder of one of
its handles, and then each leading use of the step is seen at the holder, or
reads a frozen value that the frame keeps by a borrow (`source`). `Seen` is what the proof of `HoldersKeepOrder` carries
from step to step: for a holder under a frozen value it also says that the
value's object had not ended when the witness used it.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace HolderOrder

open HandleOrder HandlePlaces StepUses StepHistory
open StrandTrace (inside mem_events)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {m m' : Machine P} {src : StepSource} {i j l : Nat} {d e : Event} {p : Place} {o u : ObjId} {s : StrandId}

/-! ## What is seen at a holder -/

/-- No event of the trace ends the life of `o`. -/
def Unended (m : Machine P) (o : ObjId) : Prop :=
  ∀ (q : Nat) (d : Event) (b : Bool), m.trace[q]? = some d → d.kind ≠ .endOfLife o b

theorem unended_live (reach : Reaches c env (Machine.start c) m) (live : m.liveAt o = true) : Unended m o :=
  fun _ _ _ hq ends => no_end reach live hq ends

theorem unended_new (reach : Reaches c env (Machine.start c) m) (fresh : m.obj? o = none) : Unended m o :=
  fun _ _ _ hq ends => life_old reach hq ends fresh

/-- Event `i` is, or happens before, a leading use of a step that used `u`
before the end of its life. -/
def UsedUnended (c : C) (env : Env) (m : Machine P) (u : ObjId) (i : Nat) : Prop :=
  ∃ (m₀ m₁ : Machine P) (src : StepSource) (k : Nat), StepOn c env m m₀ m₁ src ∧
    (∃ e ∈ stepEvents m₀ m₁, e.kind.usesObject u = true) ∧ LeadingUse m₀ m₁ k ∧ AtOrBefore m.trace i k ∧
    Unended m₀ u

/-- Event `i` is seen at the holder, and at a place of a frozen value by a use
of the value's object before the end of its life. -/
def Seen (c : C) (env : Env) (m : Machine P) (o : ObjId) (i : Nat) (h : HandleHolder) : Prop :=
  SeenAt c env m o i h ∧ ∀ p u, h = .place p → p.root = .frozen u → UsedUnended c env m u i

/-- The holder is no place in the word of a one-word cell. No step reads a
handle there or puts one there. -/
def Plain (h : HandleHolder) : Prop := ∀ p u, h = .place p → p.root ≠ .word u

theorem plain_place (h : ∀ u, p.root ≠ .word u) : Plain (.place p) := fun _ u eq => by
  cases eq
  exact h u

/-- What is settled for a holder is seen at it, for an event of a step. -/
theorem seen_of_settled (reach : Reaches c env (Machine.start c) m) {h : HandleHolder}
    (first : (Machine.start c : Machine P).trace.size ≤ i)
    (w : SettledFor c env m i h) : Seen c env m o i h := by
  have access {p : Place} (w : BeforeAccessOf c env m (·.writes = true) p i) :
      BeforeAccessOf c env m (fun _ => True) p i := by
    obtain ⟨m₀, m₁, s, l, k, e, a, on, low, hl, kl, _, rest⟩ := w
    exact ⟨m₀, m₁, s, l, k, e, a, on, low, hl, kl, trivial, rest⟩
  have used {u : ObjId} (w : ∃ (k : Nat) (e : Event), m.trace[k]? = some e ∧ e.kind = .create u ∧
      AtOrBefore m.trace i k) : UsedUnended c env m u i := by
    obtain ⟨k, e, hk, made, before⟩ := w
    obtain ⟨m₀, m₁, s, on, low, there⟩ :=
      locate reach k e (Nat.le_trans first (before.elim (fun eq => Nat.le_of_eq eq)
        fun hb => Nat.le_of_lt (StrandOrder.hb_lt hb))) hk
    exact ⟨m₀, m₁, s, k, on, ⟨e, mem_events low there, by rw [made]; exact create_uses u⟩,
      leading_create on.before on.step low there made, before,
      unended_new on.before (create_new on.before on.step low there made).1⟩
  cases h with
  | place p =>
    cases r : p.root with
    | binding act name =>
      simp only [SettledFor, r] at w
      refine ⟨?_, fun p' u eq r' => ?_⟩
      · simp only [SeenAt, r]
        exact w.imp access .inl
      · cases eq
        rw [r] at r'
        cases r'
    | state t =>
      simp only [SettledFor, r] at w
      refine ⟨?_, fun p' u eq r' => ?_⟩
      · simp only [SeenAt, r]
        exact access w
      · cases eq
        rw [r] at r'
        cases r'
    | constant name => simp only [SettledFor, r] at w
    | frozen t =>
      simp only [SettledFor, r] at w
      refine ⟨?_, fun p' u eq r' => ?_⟩
      · simp only [SeenAt, r]
        obtain ⟨m₀, m₁, s, k, on, uses, lead, before, _⟩ := used w
        exact ⟨m₀, m₁, s, k, on, uses, lead, before⟩
      · cases eq
        rw [r] at r'
        cases r'
        exact used w
    | word t =>
      simp only [SettledFor, r] at w
      refine ⟨?_, fun p' u eq r' => ?_⟩
      · simp only [SeenAt, r]
        obtain ⟨m₀, m₁, s, k, on, uses, lead, before, _⟩ := used w
        exact ⟨m₀, m₁, s, k, on, uses, lead, before⟩
      · cases eq
        rw [r] at r'
        cases r'
  | result s => exact ⟨w, fun _ _ eq => by cases eq⟩
  | statement s => exact ⟨w, fun _ _ eq => by cases eq⟩
  | status => exact w.elim

/-! ## The holder a step reads -/

/-- A step that reads a handle in a live frozen value is a use of that value.
How it reached the value does not matter. -/
theorem field_seen (t : Turn c env J V den m m' src) (root : p.root = .frozen u)
    (seen : ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ m'.trace[l]? = some d ∧
      d.kind = .access { kind := .read, place := p })
    (live : m.liveAt u = true) {h : Held} (get : m.store.get? p = some h) (has : o ∈ h.handleList) :
    ∃ h, m.heldAt o h = true ∧ Plain h ∧ ∀ i, LeadingUse m m' i → Seen c env m' o i h := by
  have on : StepOn c env m' m m' src := ⟨t.reach, t.step, .refl _⟩
  obtain ⟨q, cov, held⟩ := handle_place get has
  obtain ⟨l, d, low, hl, kl⟩ := seen
  have r : q.root = .frozen u := (covers_root cov).trans root
  have used : ∃ e ∈ stepEvents m m', e.kind.usesObject u = true :=
    ⟨d, mem_events low hl, by rw [kl]; exact access_uses (.inl root)⟩
  refine ⟨.place q, held, plain_place fun u r' => ?_, fun i lead => ⟨?_, fun p' u' same root' => ?_⟩⟩
  · rw [r] at r'
    cases r'
  · simp only [SeenAt, r]
    exact ⟨m, m', src, i, on, used, lead, .inl rfl⟩
  · cases same
    rw [r] at root'
    cases root'
    exact ⟨m, m', src, i, on, used, lead, .inl rfl, unended_live t.reach live⟩

/-- A step whose reads select a handle of `o` read a holder of one, and each
leading use of the step is seen there, whichever way the frame reached a
container. -/
theorem selected_seen (t : Turn c env J V den m m' src) {kept : ObjId → Prop} {st : Strand P} {f : Frame P}
    {source : Place → Prop} (sel : SelectsHandle kept m.store st f source o)
    (seen : ∀ p, source p → ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ m'.trace[l]? = some d ∧
      d.kind = .access { kind := .read, place := p })
    (links : ∀ p u, source p → p.root = .frozen u → m.liveAt u = true) :
    ∃ h, m.heldAt o h = true ∧ Plain h ∧ ∀ i, LeadingUse m m' i → Seen c env m' o i h := by
  have on : StepOn c env m' m m' src := ⟨t.reach, t.step, .refl _⟩
  cases sel with
  | @selected p h _ from' _ get has root =>
    obtain ⟨q, cov, held⟩ := handle_place get has
    obtain ⟨l, d, low, hl, kl⟩ := seen p from'
    have eq := covers_root cov
    refine ⟨.place q, held, plain_place fun u r' => ?_, fun i lead => ?_⟩
    · rcases root with ⟨_, _, r⟩ | ⟨_, r, _⟩ <;>
      · rw [eq, r] at r'
        cases r'
    have w : BeforeAccessOf c env m' (fun _ => True) q i :=
      ⟨m, m', src, l, i, d, _, on, low, hl, kl, trivial, cov, lead, .inl rfl⟩
    rcases root with ⟨act, name, r⟩ | ⟨s, r, _⟩
    · have r' := eq.trans r
      refine ⟨?_, fun p' u same root => ?_⟩
      · simp only [SeenAt, r']
        exact .inl w
      · cases same
        rw [r'] at root
        cases root
    · have r' := eq.trans r
      refine ⟨?_, fun p' u same root => ?_⟩
      · simp only [SeenAt, r']
        exact w
      · cases same
        rw [r'] at root
        cases root
  | @frozen u p h _ _ from' root get has | @field u p h _ _ from' root get has =>
    exact field_seen t root (seen p from') (links p _ from' root) get has

/-- A step that reads the word of `o` for a guard has a binding its frame
selects that holds a handle of `o`, and each leading use of the step is seen
there. -/
theorem guard_seen (t : Turn c env J V den m m' (.strand s)) {x : Strand P} {f : Frame P}
    {callers : List (Frame P)} {target : ObjId} {header : Atomic} {seen : List (Held × Nat)} {next : P}
    (look : m.strand? s = some x) (mode : x.mode = .atomic target header seen next) (owes : x.pending = [])
    (frames : x.frames = f :: callers) (here : header.words[seen.length]? = some p) (root : p.root = .word o)
    (source : m.guardWordSource f.act p = true) :
    ∃ h, m.heldAt o h = true ∧ Plain h ∧ ∀ i, LeadingUse m m' i → Seen c env m' o i h := by
  have pick : ∃ q act name, m.heldAt o (.place q) = true ∧ m.selects f.act q ∧ q.root = .binding act name := by
    simp only [Machine.guardWordSource, root, Bool.and_eq_true] at source
    obtain ⟨⟨r, v⟩, mem, ok⟩ := List.any_eq_true.mp source.2
    have stored := Store.root?_of_mem (FrameReads.roots_nodup t.reach) mem
    cases r with
    | binding a name =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
      obtain ⟨eq, ok⟩ := ok
      subst eq
      rcases ok with has | over
      · obtain ⟨q, cov, held⟩ := handle_place (m := m) (p := ⟨.binding f.act name, []⟩) (h := v) stored
          (List.contains_iff_mem.mp has)
        exact ⟨q, _, _, held, .inl ⟨name, covers_root cov⟩, covers_root cov⟩
      · obtain ⟨w, listed, ok⟩ := List.any_eq_true.mp over
        split at ok
        · rename_i b k r
          cases get : m.store.get? w with
          | none => simp [get] at ok
          | some g =>
            have has : o ∈ g.handleList := by simpa [get] using ok
            obtain ⟨q, cov, held⟩ := handle_place get has
            exact ⟨q, _, _, held, .inr ⟨name, v, w, stored, listed, cov⟩, (covers_root cov).trans r⟩
        · cases ok
    | _ => simp at ok
  obtain ⟨q, act, name, held, selects, r⟩ := pick
  refine ⟨.place q, held, plain_place fun u r' => ?_, fun i lead => ⟨?_, fun p' u same root' => ?_⟩⟩
  · rw [r] at r'
    cases r'
  · obtain ⟨low, e, hi, use, _⟩ := lead
    simp only [SeenAt, r]
    exact .inr (.inr ⟨m, m', s, x, f, callers, target, header, seen, next, p, i, e, ⟨t.reach, t.step, .refl _⟩,
      look, mode, owes, frames, here, root, held, selects, low, hi, use, .inl rfl⟩)
  · cases same
    rw [r] at root'
    cases root'

/-- A leading use of a step is a use of the strand the step concerns. -/
theorem lead_use (t : Turn c env J V den m m' src) (lead : LeadingUse m m' i) : BeforeUseOf m' src.concerns i := by
  obtain ⟨low, e, hi, use, _⟩ := lead
  exact ⟨i, e, hi, (own_use t.step low hi use).1, use, .inl rfl⟩

/-! ## The source of a use -/

/-- A step that uses `o` creates it, or `o` had a record before the step. In
the second case, where `o` still lives after the step, each leading use of the
step is seen at a holder that had a handle of `o`, or the step ends a handle of
`o`. A read of the frozen value of `o` with no read of a handle has what `kept`
says of `o` instead. -/
theorem source (t : Turn c env J V den m m' src) {kept : Machine P → StrandId → ObjId → Prop}
    (rows : RowsKeptBy kept c env m') (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e)
    (uses : e.kind.usesObject o = true) :
    (∃ (q : Nat) (d : Event), m.trace.size ≤ q ∧ m'.trace[q]? = some d ∧ d.kind = .create o) ∨
    (m.obj? o ≠ none ∧ ((m'.liveAt o = true →
      (∃ h, m.heldAt o h = true ∧ Plain h ∧ ∀ i, LeadingUse m m' i → Seen c env m' o i h) ∨
        ∃ (q : Nat) (d : Event), m.trace.size ≤ q ∧ m'.trace[q]? = some d ∧ d.kind = .handleEnd o) ∨
      kept m src.concerns o)) := by
  obtain ⟨s, x, before, rfl, look, here, seen, _, _⟩ := origin t.reach t.step low hj uses
  have id : x.id = s := StepWalk.found_id look
  have mem := List.mem_of_find?_eq_some look
  have taken : StepTaken c env m' m x.id := by
    rw [id]
    exact ⟨t.reach, m', t.step, .refl _⟩
  have reads {prior : List Access} (all : StepUses.ReadsIn before prior) (q : Place) (h : ReadIn prior q) :
      ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ m'.trace[l]? = some d ∧
        d.kind = .access { kind := .read, place := q } := by
    obtain ⟨l, d, low', _, rest⟩ := seen _ (all _ h)
    exact ⟨l, d, low', rest⟩
  have dead {q : Nat} {d : Event} {b : Bool} (hq : m'.trace[q]? = some d) (ends : d.kind = .endOfLife o b)
      (live : m'.liveAt o = true) : False := no_end t.next live hq ends
  have there (live : m.liveAt o = true) : m.obj? o ≠ none := by
    obtain ⟨ob, found, _⟩ := there_of_live live
    rw [found]
    simp
  have holds (h : HeldLive.Holds x o) : m.liveAt o = true := by
    obtain ⟨ob, found, live⟩ := HeldLive.All.passed t.before.counted ⟨t.reach, .refl _⟩ x mem o h
    exact live_of_there found live
  have statement (h : HeldLive.Holds x o) :
      ∃ h, m.heldAt o h = true ∧ Plain h ∧ ∀ i, LeadingUse m m' i → Seen c env m' o i h :=
    ⟨_, HandleSteps.statement_iff.mpr ⟨x, look, h⟩, (fun _ _ eq => by cases eq),
      fun i lead => ⟨lead_use t lead, fun _ _ eq => by cases eq⟩⟩
  have reached {f : Frame P} {t' : Strand P} {accs prior rest : List Access} {a : Access} {words : List Place}
      (sources : HandleSources (kept m x.id) m t' f accs words) (split : accs = prior ++ a :: rest)
      (reads : ∀ q, ReadIn prior q → ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ m'.trace[l]? = some d ∧
        d.kind = .access { kind := .read, place := q }) (uses : (EvKind.access a).usesObject o = true) :
      (∃ (q : Nat) (d : Event), m.trace.size ≤ q ∧ m'.trace[q]? = some d ∧ d.kind = .create o) ∨
      (m.obj? o ≠ none ∧ ((m'.liveAt o = true →
        (∃ h, m.heldAt o h = true ∧ Plain h ∧ ∀ i, LeadingUse m m' i → Seen c env m' o i h) ∨
          ∃ (q : Nat) (d : Event), m.trace.size ≤ q ∧ m'.trace[q]? = some d ∧ d.kind = .handleEnd o) ∨
        kept m s o)) := by
    have here := sources.1 _ _ _ split
    have links := links_of sources
    have live := there (live_of_root (here.live (root_of_use uses)))
    have pick (sel : SelectsHandle (kept m x.id) m.store t' f (ReadIn prior) o) :
        ∃ h, m.heldAt o h = true ∧ Plain h ∧ ∀ i, LeadingUse m m' i → Seen c env m' o i h :=
      selected_seen t sel reads fun q u h r => links q u
        (by unfold ReadIn at h ⊢; rw [split]; exact List.mem_append_left _ h) r
    refine .inr ⟨live, ?_⟩
    rcases root_of_use uses with r | r <;> simp only [HandleSource, r] at here
    · rcases here.1 with sel | lent
      · exact .inl fun _ => .inl (pick sel)
      · exact .inr (id ▸ lent)
    · exact .inl fun _ => .inl (pick here.1)
  have from' := here.src
  generalize kind : e.kind = ks at from' uses
  have named {x : ObjId} {b : Bool} (h : ks.objectUse = some (x, b)) (no : ∀ a, ks ≠ .access a) : x = o := by
    unfold EvKind.usesObject at uses
    split at uses
    · exact absurd rfl (no _)
    · simpa [h] using uses
  have some' (h : m.obj? o ≠ none ∨ o ∈ x.holding) : m.obj? o ≠ none :=
    h.elim (fun h => h) fun h => there (holds (.inl h))
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | row _ ran split all =>
    have sources := (rows.1 m x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row).1
    exact reached sources split (reads all) uses
  | made kind' after =>
    obtain ⟨l, d, low', _, hd, dk⟩ := seen _ after
    obtain rfl := object_root (root_of_use uses)
    exact .inl ⟨l, d, low', hd, dk⟩
  | @word o' h seen' next p w owes mode at_ root' =>
    obtain rfl : w = o := by
      rcases root_of_use uses with r | r
      · cases root'.symm.trans r
      · exact Root.word.inj (root'.symm.trans r)
    obtain ⟨_, _, _, _, f, callers, _, _, _, _, _, frames⟩ := beganAt t.reach s x _ _ _ _ look mode
    have source := t.faithful.stayLocal.2.2.1 m x f callers _ _ _ _ _ taken mem mode owes frames at_
    have live := source
    simp only [Machine.guardWordSource, root', Bool.and_eq_true] at live
    exact .inr ⟨there (live_of_root live.1), .inl fun _ => .inl
      (guard_seen t look mode owes frames at_ root' source)⟩
  | @test o' h seen' next reads' prior _ rest owes mode all tested split sn =>
    obtain ⟨le, _, _, _, f, callers, _, _, _, _, _, frames⟩ := beganAt t.reach s x _ _ _ _ look mode
    have size : seen'.length = h.words.length := Nat.le_antisymm le (List.getElem?_eq_none_iff.mp all)
    have sources := rows.2 m x f callers o' h seen' next true reads' taken mem mode frames size tested
    exact reached sources split (reads sn) uses
  | @release p walk rest owes =>
    obtain ⟨e₂, mem₂, _, b, ends⟩ := lifeEnded t.reach x mem p walk (by rw [owes]; exact List.mem_cons_self)
      o (root_of_use uses)
    obtain ⟨k, hk⟩ := List.getElem?_of_mem mem₂
    rw [Array.getElem?_toList] at hk
    exact .inr ⟨life_old t.reach hk ends, .inl fun live => (dead (at_longer t.pre hk) ends live).elim⟩
  | @emptied o' b ob found after =>
    obtain ⟨l, d, _, _, hd, dk⟩ := seen _ after
    obtain rfl := object_root (root_of_use uses)
    exact .inr ⟨by rw [found]; simp, .inl fun live => (dead hd dk live).elim⟩
  | share ran counted all =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    have row := rows.1 m x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row
    obtain ⟨ob, found, _⟩ := counted
    exact .inr ⟨by rw [found]; simp, .inl fun _ => .inl
      (selected_seen t row.2 (reads all) (links_of row.1))⟩
  | begin ran named' all =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    have row := rows.1 m x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row
    have picks := row.2 _ named'
    exact .inr ⟨there (live_of_root picks.2), .inl fun _ => .inl
      (selected_seen t picks.1 (reads all) (links_of row.1))⟩
  | create fresh =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact .inl ⟨j, e, low, hj, kind⟩
  | effect mode named' =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact .inr ⟨there (holds (.inr (by rw [mode]; exact List.contains_iff_mem.mpr named'))), .inl fun _ => .inl
      (statement (.inr (by rw [mode]; exact List.contains_iff_mem.mpr named')))⟩
  | complete h =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact .inr ⟨there (holds (.inl h)), .inl fun _ => .inl (statement (.inl h))⟩
  | close o' h =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact .inr ⟨some' h, .inl fun _ => .inr (close_ends t.reach t.step low hj kind)⟩
  | handleEnd o' h =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact .inr ⟨some' h, .inl fun _ => .inr ⟨j, e, low, hj, kind⟩⟩
  | life owes found live =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact .inr ⟨by rw [found]; simp, .inl fun live => (dead hj kind live).elim⟩

/-- An object a step uses has a record after the step. -/
theorem there_after (t : Turn c env J V den m m' src) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e)
    (uses : e.kind.usesObject o = true) : m'.obj? o ≠ none := by
  rcases source t t.faithful.layered low hj uses with ⟨q, d, low', hq, made⟩ | ⟨there, _⟩
  · exact (create_new t.reach t.step low' hq made).2
  · exact stays t.reach (.step _ _ _ _ t.step (.refl _)) there

end HolderOrder
end Kernel
