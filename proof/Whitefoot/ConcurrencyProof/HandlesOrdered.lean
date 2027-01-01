module

public import Whitefoot.ConcurrencyProof.BorrowLasting

/-!
# The orders on handles, frozen values and words (#1931, #2288)

Proves `HandlesOrdered` and `FrozenWordsOrdered`. A use of the program reaches
an object through a handle that the same step read or took, through one that
the strand's atomic statement stands for, or, for the value of a frozen object,
through a route that the frame keeps by a borrow. `HoldersKeepOrder` puts the
creation of an object that a step made before the use that put the handle where
it is, and the step's read or taking of it comes after that use
(`HandleWitness.lean`). For a route the same holds of its last placement
(`BorrowCreation.lean`). At the end of an object's life no handle is left, so
`HoldersKeepOrder` puts each use before the end of a handle.
-/

@[expose] public section


namespace Kernel
namespace HandleOrder

open HandlePlaces StepUses StepHistory
open FrozenBorrow.Order (Supported)
open StrandTrace (inside mem_events)
open StrandOrder (hb_trans same_hb)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {m m' m₀ m₁ : Machine P} {src : StepSource} {i j k l N : Nat} {d e e' : Event} {a a' : Access}
  {p : Place} {o : ObjId}

/-- The statements the two orders rest on. -/
structure Premises : Prop where
  uses : StatementUsesOrdered
  moves : HandlesMove
  keeps : HoldersKeepOrder

/-- What `HoldersKeepOrder` says of the creation. -/
theorem settled (g : Premises) (t : Turn c env J V den m m' src) (live : m.liveAt o = true)
    (first : (Machine.start c : Machine P).trace.size ≤ i)
    (hi : m.trace[i]? = some e) (made : e.kind = .create o) {h : HandleHolder} (held : m.heldAt o h = true) :
    SettledFor c env m i h :=
  (g.keeps C P Q c env J V den m t.sound t.permitted t.values t.reach t.before t.free t.order t.running o
    live).1 i e first hi made h held

/-! ## From a handle a step reads to the step's later uses -/

/-- Where the reads of `source` select a handle of `o`, the creation of `o`
happens before one of them. A container that the frame keeps by a borrow has
its own creation before the read under it. -/
theorem select_then (g : Premises) (t : Turn c env J V den m m' src) {n : Machine P} {st : Strand P}
    {f : Frame P} {source : Place → Prop} (path : Reaches c env m' n)
    (sel : SelectsHandle (Supported c env V den n m src.concerns) m.store st f source o)
    (seen : ∀ p, source p → ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < N ∧ m'.trace[l]? = some d ∧
      d.kind = .access { kind := .read, place := p })
    (links : ∀ p t', source p → p.root = .frozen t' → m.liveAt t' = true) :
    m.liveAt o = true → ∀ i e, m.trace[i]? = some e → e.kind = .create o →
      ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < N ∧ m'.trace[l]? = some d ∧ d.kind.isUse = true ∧
        HappensBefore m'.trace i l := by
  -- A handle in a frozen value was placed at the creation of the value.
  have inner {u x : ObjId} {p : Place} {h : Held} (root : p.root = .frozen u) (get : m.store.get? p = some h)
      (has : x ∈ h.handleList) (there : m.liveAt u = true) (live : m.liveAt x = true) {i : Nat} {e : Event}
      (hi : m.trace[i]? = some e) (made : e.kind = .create x)
      (outer : ∀ k b, m.trace[k]? = some b → b.kind = .create u →
        ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < N ∧ m'.trace[l]? = some d ∧ d.kind.isUse = true ∧
          HappensBefore m'.trace k l) :
      ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < N ∧ m'.trace[l]? = some d ∧ d.kind.isUse = true ∧
        HappensBefore m'.trace i l := by
    obtain ⟨q, cov, held⟩ := handle_place get has
    have eq : q.root = .frozen u := (covers_root cov).trans root
    rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
    · obtain ⟨ob, found, _⟩ := there_of_live there
      obtain ⟨k, e', hk, made'⟩ := creation_of t.reach (by rw [found]; simp : m.obj? u ≠ none)
      obtain ⟨l, d, low, less, hl, use, _⟩ := outer k e' hk made'
      exact ⟨l, d, low, less, hl, use, early t old hi low hl⟩
    have w := settled g t live first hi made held
    simp only [SettledFor, eq] at w
    obtain ⟨k, e', hk, made', before⟩ := w
    obtain ⟨l, d, low, less, hl, use, order⟩ := outer k e' hk made'
    exact ⟨l, d, low, less, hl, use, (before.longer t.pre).to order⟩
  induction sel with
  | @selected p h o from' _ get has root =>
    intro live i e hi made
    obtain ⟨q, cov, held⟩ := handle_place get has
    obtain ⟨l, d, low, less, hl, kl⟩ := seen p from'
    have eq := covers_root cov
    have changeable : Changeable q := by
      rcases root with ⟨act, name, r⟩ | ⟨s, r, _⟩
      · exact .inl ⟨act, name, eq.trans r⟩
      · exact .inr ⟨s, eq.trans r⟩
    refine ⟨l, d, low, less, hl, use_of_access kl, ?_⟩
    rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
    · exact early t old hi low hl
    · exact settled_then g.uses t changeable
        (settled g t live first hi made held) low hl kl (by simp [Place.overlaps, cov])
  | @frozen u p h o _ from' root get has ih =>
    exact fun live i e hi made => inner root get has (links p u from' root) live hi made
      (ih (links p u from' root))
  | @field u p h o lent from' root get has =>
    intro live i e hi made
    refine inner root get has (links p u from' root) live hi made fun k b hk container => ?_
    obtain ⟨l, d, low, less, hl, kl⟩ := seen p from'
    exact ⟨l, d, low, less, hl, use_of_access kl,
      (MemberRestriction.supportedBack lent ⟨t.next, path⟩).created t low hl kl hk container⟩

theorem select_before (g : Premises) (t : Turn c env J V den m m' src) {st : Strand P} {f : Frame P}
    {source : Place → Prop} (sel : SelectsHandle (Supported c env V den m' m src.concerns) m.store st f source o)
    (seen : ∀ p, source p → ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < j ∧ m'.trace[l]? = some d ∧
      d.kind = .access { kind := .read, place := p })
    (links : ∀ p t', source p → p.root = .frozen t' → m.liveAt t' = true) (live : m.liveAt o = true)
    (hi : m.trace[i]? = some e) (made : e.kind = .create o) (hj : m'.trace[j]? = some e')
    (use : e'.kind.isUse = true) : HappensBefore m'.trace i j := by
  obtain ⟨l, d, low, less, hl, ul, order⟩ := select_then g t (.refl _) sel seen links live i e hi made
  exact hb_trans order (own_before t low hl ul hj use less)

/-- The creation of the object of a place that a row or a test names happens
before the access, by the reads of handles or by the frame's own route. -/
theorem source_before (g : Premises) (t : Turn c env J V den m m' src) {st : Strand P} {f : Frame P}
    {accs prior rest : List Access} {words : List Place}
    (sources : HandleSources (Supported c env V den m' m src.concerns) m st f accs words)
    (deferred : List Root) (split : accs = prior ++ { a with deferred } :: rest)
    (seen : ∀ p, ReadIn prior p → ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < j ∧
      m'.trace[l]? = some d ∧ d.kind = .access { kind := .read, place := p })
    (root : a.place.root = .frozen o ∨ a.place.root = .word o)
    (hi : m.trace[i]? = some e) (made : e.kind = .create o) (low : m.trace.size ≤ j)
    (hj : m'.trace[j]? = some e') (kind : e'.kind = .access a) : HappensBefore m'.trace i j := by
  have here : HandleSource _ _ _ _ prior a.place := sources.1 prior { a with deferred } rest split
  have links := links_of sources
  have live := live_of_root (here.live root)
  have pick (sel : SelectsHandle (Supported c env V den m' m src.concerns) m.store st f (ReadIn prior) o) :=
    select_before g t sel seen (fun q t' h r => links q t'
      (by unfold ReadIn at h ⊢; rw [split]; exact List.mem_append_left _ h) r) live hi made hj
      (use_of_access kind)
  rcases root with r | r <;> simp only [HandleSource, r] at here
  · exact here.1.elim pick fun lent => lent.created t low hj kind hi made
  · exact pick here.1

/-! ## The end of an object's life -/

/-- A leading use of a step that used an object happens before the later end
of the object's life. -/
theorem leading_life (g : Premises) (t : Turn c env J V den m m' src) {s : StepSource}
    (on : StepOn c env m m₀ m₁ s) (lead : LeadingUse m₀ m₁ i)
    (uses : ∃ e ∈ stepEvents m₀ m₁, e.kind.usesObject o = true) (low : m.trace.size ≤ j)
    (hj : m'.trace[j]? = some e') {b : Bool} (ends : e'.kind = .endOfLife o b) :
    HappensBefore m'.trace i j := by
  exact life_of_holder_or_end t (fun live => (g.keeps C P Q c env J V den m t.sound t.permitted t.values t.reach t.before t.free
    t.order t.running o live).2 m₀ m₁ s i on uses lead) low hj ends

/-- The creation of an object happens before the end of its life. -/
theorem create_life (g : Premises) (t : Turn c env J V den m m' src) (hi : m.trace[i]? = some e)
    (made : e.kind = .create o) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e') {b : Bool}
    (ends : e'.kind = .endOfLife o b) : HappensBefore m'.trace i j := by
  rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
  · exact early t old hi low hj
  obtain ⟨m₀, m₁, s, on, low₀, there⟩ := locate t.reach i e first hi
  exact leading_life g t on (leading_create on.before on.step low₀ there made)
    ⟨e, mem_events low₀ there, by rw [made]; exact create_uses o⟩ low hj ends

/-- Each use of an object happens before the end of its life. -/
theorem use_life (g : Premises) (t : Turn c env J V den m m' src) (hi : m.trace[i]? = some e)
    (uses : e.kind.usesObject o = true) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e') {b : Bool}
    (ends : e'.kind = .endOfLife o b) : HappensBefore m'.trace i j := by
  rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
  · exact early t old hi low hj
  obtain ⟨m₀, m₁, s, on, low₀, there⟩ := locate t.reach i e first hi
  have hi' := at_longer t.pre hi
  have lt : i < j := Nat.lt_of_lt_of_le (inside hi) low
  rcases leading_cases on.before on.step low₀ there uses with
    lead | kind | kind | ⟨l, d, eq, low₁, hl, made⟩
  · exact leading_life g t on lead ⟨e, mem_events low₀ there, uses⟩ low hj ends
  · exact end_before_life hi' hj lt kind ends
  · obtain ⟨w, hw, closes, same⟩ := ended_next on.before on.step low₀ there kind
    have hw' := at_longer (StepOn.pre on) hw
    have hw'' := at_longer t.pre hw'
    exact hb_trans (same_hb (Nat.lt_succ_self i) hi' hw'' same.symm)
      (end_before_life hw'' hj (Nat.lt_of_lt_of_le (inside hw') low) closes ends)
  · subst eq
    have hl' := at_longer (StepOn.pre on) hl
    have same : d.strand = e.strand :=
      (own_use on.step low₁ hl (by rw [made]; rfl)).1.trans
        (own_use on.step low₀ there (use_of_object uses)).1.symm
    rcases before_from_creation (at_longer t.pre hl') hi' made same (create_life g t hl' made low hj ends) with
      eq | order
    · omega
    · exact order

/-! ## The guard's read of a word -/

/-- The accesses of a row that begins a statement are events of its step. -/
theorem row_in {s : StrandId} {x : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
    {evs : List RowEvent} {ctl : Control P} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m (.strand s) = some m') (look : m.strand? s = some x)
    (ran : Ran c m x f callers store evs ctl)
    (made : ∀ kind walk value dest next, ctl ≠ .create kind walk value dest next) :
    ∀ a ∈ RowEvent.accesses evs, ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ m'.trace[l]? = some d ∧
      d.kind = .access ((rowStamp c m store { x with steps := x.steps + 1 } f callers ctl).access a) := by
  have recs := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env m s = some m')
  rw [ReplaySteps.commitOf step raw]
  obtain ⟨hend, ⟨y, look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = y := Option.some.inj (look.symm.trans look')
  rw [stepStrand_row hend look active room ran.owes ran.mode] at raw
  unfold rowStep at raw
  split at raw
  · cases raw
  rename_i f' callers' frames
  obtain ⟨rfl, rfl⟩ := List.cons.inj (ran.frames.symm.trans frames)
  split at raw
  · cases raw
  rename_i store' evs' ctl' row
  cases ran.row.symm.trans row
  dsimp only at raw
  let stamp := rowStamp c m store { x with steps := x.steps + 1 } f callers ctl
  rw [← Machine.afterStampedRow_eq] at raw
  obtain ⟨es₀, tr₀, kinds⟩ := stamped_lists recs x.id store evs stamp
  obtain ⟨es₁, tr₁, _⟩ := controls made raw
  intro a mem
  obtain ⟨d, hd, kind⟩ := List.mem_map.mp (kinds.symm ▸ row_seen stamp mem : EvKind.access (stamp.access a) ∈ es₀.map (·.kind))
  obtain ⟨q, hq⟩ := List.getElem?_of_mem hd
  refine ⟨m.trace.size + q, d, Nat.le_add_right _ _, ?_, kind⟩
  show b.trace[m.trace.size + q]? = some d
  have less := (List.getElem?_eq_some_iff.mp hq).1
  rw [← Array.getElem?_toList, tr₁, tr₀, List.append_assoc,
    List.getElem?_append_right (by rw [Array.length_toList]; omega), Array.length_toList,
    Nat.add_sub_cancel_left, List.getElem?_append_left less]
  exact hq

/-- The creation of a word happens before each read of it by a guard. The row
that began the statement read its handle. -/
theorem create_word (g : Premises) {s : StrandId} (t : Turn c env J V den m m' (.strand s)) {x : Strand P}
    (look : m.strand? s = some x) {o' : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P}
    (mode : x.mode = .atomic o' h seen next) (here : h.words[seen.length]? = some p) (root : p.root = .word o)
    (hi : m.trace[i]? = some e) (made : e.kind = .create o) (low : m.trace.size ≤ j)
    (hj : m'.trace[j]? = some e') (use : e'.kind.isUse = true) : HappensBefore m'.trace i j := by
  obtain ⟨_, m₀, m₁, y, f, callers, store, evs, on, look₀, ran, _⟩ :=
    beganAt t.reach s x o' h seen next look mode
  have T := t.earlier on
  have id : y.id = s := StepWalk.found_id look₀
  have rows := T.faithful.layered.1 m₀ y f callers store evs _
    (by rw [id]; exact ⟨on.before, m₁, on.step, .refl _⟩) (List.mem_of_find?_eq_some look₀) ran.mode ran.owes
    ran.frames ran.row
  rw [id] at rows
  have sources := rows.1
  have word := sources.2 p (List.mem_of_getElem? here)
  simp only [HandleSource, root] at word
  have live := live_of_root word.2
  obtain ⟨ob, found, _⟩ := there_of_live live
  obtain ⟨i₀, e₀, hi₀, made₀⟩ := creation_of on.before (by rw [found]; simp : m₀.obj? o ≠ none)
  have pre₀ := prefix_of_reaches on.before (.step _ _ _ _ on.step on.after)
  obtain rfl := create_once t.reach hi (at_longer pre₀ hi₀) made made₀
  obtain ⟨l, d, low', _, hl, ul, order⟩ := select_then (N := m₁.trace.size) g T (.refl _) word.1 (fun q mem => by
    obtain ⟨l, d, low, hl, kind⟩ := row_in on.before on.step look₀ ran (fun _ _ _ _ _ eq => by cases eq) _ mem
    exact ⟨l, d, low, inside hl, hl, kind⟩) (links_of sources) live _ _ hi₀ made₀
  have hl' := at_longer (StepOn.pre on) hl
  refine hb_trans (before_longer t.pre (before_longer (StepOn.pre on) order)) ?_
  exact same_hb (Nat.lt_of_lt_of_le (inside hl') low) (at_longer t.pre hl') hj
    ((own_use on.step low' hl ul).1.trans (own_use t.step low hj use).1.symm)

/-! ## The creation before each use -/

/-- The creation of an object happens before each later access to its frozen
value or word. -/
theorem create_access (g : Premises) (t : Turn c env J V den m m' src) (hi : m.trace[i]? = some e)
    (made : e.kind = .create o) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e')
    (kind : e'.kind = .access a) (root : a.place.root = .frozen o ∨ a.place.root = .word o) :
    HappensBefore m'.trace i j := by
  have uses : e'.kind.usesObject o = true := by rw [kind]; exact access_uses root
  have use := use_of_object uses
  have there := create_old t.reach hi made
  obtain ⟨s, x, before, rfl, look, here, seen, _, _⟩ := origin t.reach t.step low hj uses
  have id : x.id = s := StepWalk.found_id look
  have mem := List.mem_of_find?_eq_some look
  have taken : StepTaken c env m' m x.id := by
    rw [id]
    exact ⟨t.reach, m', t.step, .refl _⟩
  have reads {prior : List Access} (all : ReadsIn before prior) (q : Place) (h : ReadIn prior q) :
      ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < j ∧ m'.trace[l]? = some d ∧
        d.kind = .access { kind := .read, place := q } := seen _ (all _ h)
  have from' := here.src
  rw [kind] at from' uses
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | row deferred ran split all =>
    have sources := (t.faithful.layered.1 m x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row).1
    rw [id] at sources
    exact source_before g t sources deferred split (reads all) root hi made low hj kind
  | made kind' after =>
    obtain ⟨l, d, low', _, hd, dk⟩ := seen _ after
    obtain rfl := object_root root
    exact absurd (create_new t.reach t.step low' hd dk).1 there
  | @word o' h seen' next p w owes mode at_ root' =>
    obtain rfl : w = o := by
      rcases root with r | r
      · cases root'.symm.trans r
      · exact Root.word.inj (root'.symm.trans r)
    exact create_word g t look mode at_ root' hi made low hj use
  | @test o' h seen' next reads' prior _ rest owes mode all tested split sn =>
    obtain ⟨le, _, _, _, f, callers, _, _, _, _, _, frames⟩ := beganAt t.reach s x _ _ _ _ look mode
    have size : seen'.length = h.words.length := Nat.le_antisymm le (List.getElem?_eq_none_iff.mp all)
    have sources := t.faithful.layered.2 m x f callers o' h seen' next true reads' taken mem mode frames
      size tested
    rw [id] at sources
    exact source_before g t sources a.deferred split (reads sn) root hi made low hj kind
  | @release p walk rest owes =>
    obtain ⟨e₂, mem₂, strand, b, ends⟩ := lifeEnded t.reach x mem p walk (by rw [owes]; exact List.mem_cons_self)
      o root
    obtain ⟨k, hk⟩ := List.getElem?_of_mem mem₂
    rw [Array.getElem?_toList] at hk
    have lt := create_first t.reach hi hk made ends
    refine hb_trans (before_longer t.pre ((t.order o i k e e₂ lt hi hk).1 made
      (by rw [ends]; exact life_uses o b))) ?_
    exact same_hb (Nat.lt_of_lt_of_le (inside hk) low) (at_longer t.pre hk) hj
      ((strand.trans id).trans (own_use t.step low hj use).1.symm)
  | @emptied o' b ob found after =>
    obtain ⟨l, d, low', less, hd, dk⟩ := seen _ after
    obtain rfl := object_root root
    exact hb_trans (create_life g t hi made low' hd dk)
      (own_before t low' hd (by rw [dk]; rfl) hj use less)

/-- The creation of an object happens before a later end or close of one of
its handles. -/
theorem create_end (g : Premises) (t : Turn c env J V den m m' src) (hi : m.trace[i]? = some e)
    (made : e.kind = .create o) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e')
    (kind : e'.kind = .handleEnd o ∨ e'.kind = .close o) : HappensBefore m'.trace i j := by
  rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
  · exact early t old hi low hj
  have use : e'.kind.isUse = true := by rcases kind with k | k <;> (rw [k]; rfl)
  obtain ⟨live, held⟩ := (g.moves C P c env m m' src t.reach t.step (t.before.counted m ⟨t.reach, .refl _⟩)
    (t.faithful.counted m' ⟨t.next, .refl _⟩) o).2.2.2.2 (create_old t.reach hi made) j e' low hj kind
  rcases held with held | ⟨p, l, d, a, held, low', less, hl, dk, _, cov⟩
  · obtain ⟨k, d, hk, strand, _, before⟩ := settled g t live first hi made held
    exact (before.longer t.pre).to (same_hb (Nat.lt_of_lt_of_le (inside hk) low) (at_longer t.pre hk) hj
      (strand.trans (own_use t.step low hj use).1.symm))
  · have w := settled g t live first hi made held
    refine hb_trans ?_ (own_before t low' hl (use_of_access dk) hj use less)
    have eq := covers_root cov
    have over : p.overlaps a.place = true := by simp [Place.overlaps, cov]
    have under {k : Nat} {e₂ : Event} {t' : ObjId} (hk : m.trace[k]? = some e₂) (made' : e₂.kind = .create t')
        (before : AtOrBefore m.trace i k) (r : a.place.root = .frozen t' ∨ a.place.root = .word t') :
        HappensBefore m'.trace i l :=
      (before.longer t.pre).to (create_access g t hk made' low' hl dk r)
    have direct (changeable : Changeable p) : HappensBefore m'.trace i l :=
      settled_then g.uses t changeable w low' hl dk over
    cases r : p.root with
    | binding act name => exact direct (.inl ⟨act, name, r⟩)
    | state s => exact direct (.inr ⟨s, r⟩)
    | constant name => simp only [SettledFor, r] at w
    | frozen t' =>
      simp only [SettledFor, r] at w
      obtain ⟨k, e₂, hk, made', before⟩ := w
      exact under hk made' before (.inl (eq.symm.trans r))
    | word t' =>
      simp only [SettledFor, r] at w
      obtain ⟨k, e₂, hk, made', before⟩ := w
      exact under hk made' before (.inr (eq.symm.trans r))

/-- The creation of an object happens before a later use through the strand's
atomic statement on it. -/
theorem create_statement (g : Premises) {s : StrandId} (t : Turn c env J V den m m' (.strand s)) {x : Strand P}
    (look : m.strand? s = some x) (holds : HeldLive.Holds x o) (hi : m.trace[i]? = some e)
    (made : e.kind = .create o) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e')
    (use : e'.kind.isUse = true) : HappensBefore m'.trace i j := by
  rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
  · exact early t old hi low hj
  obtain ⟨ob, found, live⟩ := HeldLive.All.passed t.before.counted ⟨t.reach, .refl _⟩ x
    (List.mem_of_find?_eq_some look) o holds
  have held : m.heldAt o (.statement s) = true := by
    simp only [Machine.heldAt, look, Option.any_some]
    simpa using holds
  obtain ⟨k, d, hk, strand, _, before⟩ := settled g t (live_of_there found live) first hi made held
  exact (before.longer t.pre).to (same_hb (Nat.lt_of_lt_of_le (inside hk) low) (at_longer t.pre hk) hj
    (strand.trans (own_use t.step low hj use).1.symm))

/-- The creation of an object happens before each later use of it. -/
theorem create_use (g : Premises) (t : Turn c env J V den m m' src) (hi : m.trace[i]? = some e)
    (made : e.kind = .create o) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e')
    (uses : e'.kind.usesObject o = true) : HappensBefore m'.trace i j := by
  have use := use_of_object uses
  by_cases acc : ∃ a, e'.kind = .access a
  · obtain ⟨a, kind⟩ := acc
    exact create_access g t hi made low hj kind (root_of_use (kind ▸ uses))
  have there := create_old t.reach hi made
  obtain ⟨s, x, before, rfl, look, here, seen, _, _⟩ := origin t.reach t.step low hj uses
  have id : x.id = s := StepWalk.found_id look
  have mem := List.mem_of_find?_eq_some look
  have taken : StepTaken c env m' m x.id := by
    rw [id]
    exact ⟨t.reach, m', t.step, .refl _⟩
  have from' := here.src
  generalize kind : e'.kind = ks at from' uses acc
  have named {x : ObjId} {b : Bool} (h : ks.objectUse = some (x, b)) (no : ∀ a, ks ≠ .access a) : x = o := by
    unfold EvKind.usesObject at uses
    split at uses
    · exact absurd rfl (no _)
    · simpa [h] using uses
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | row | made | word | test | release | emptied => exact absurd ⟨_, rfl⟩ acc
  | share ran counted all =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    have rows := t.faithful.layered.1 m x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row
    rw [id] at rows
    obtain ⟨ob, found, pos⟩ := counted
    have inv : OtherStep.Inv m := OtherStep.Inv.path t.reach (OtherStep.Inv.start c)
    have live : ob.live = true := by
      cases h : ob.live
      · exact absurd (inv.dead _ ob found h) pos
      · rfl
    exact select_before g t rows.2 (fun q h => seen _ (all _ h)) (links_of rows.1)
      (live_of_there found live) hi made hj use
  | begin ran selected all =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    have rows := t.faithful.layered.1 m x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row
    rw [id] at rows
    have picks := rows.2 _ selected
    exact select_before g t picks.1 (fun q h => seen _ (all _ h)) (links_of rows.1)
      (live_of_root picks.2) hi made hj use
  | create fresh =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact absurd fresh there
  | effect mode selected =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact create_statement g t look (.inr (by rw [mode]; exact List.contains_iff_mem.mpr selected)) hi made low hj use
  | complete held =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact create_statement g t look (.inl held) hi made low hj use
  | close o' =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact create_end g t hi made low hj (.inr kind)
  | handleEnd o' =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact create_end g t hi made low hj (.inl kind)
  | life owes found live =>
    obtain rfl := named rfl (fun _ eq => by cases eq)
    exact create_life g t hi made low hj kind

/-- Every object's uses are in order after a step. -/
theorem order_next (g : Premises) (t : Turn c env J V den m m' src) : HandlesInOrder m' := by
  intro o i j e e' lt hi hj
  by_cases old : j < m.trace.size
  · have hi' := (getElem?_of_prefix t.pre (Nat.lt_trans lt old)).symm.trans hi
    have hj' := (getElem?_of_prefix t.pre old).symm.trans hj
    have w := t.order o i j e e' lt hi' hj'
    exact ⟨fun a b => before_longer t.pre (w.1 a b), fun a b => before_longer t.pre (w.2 a b)⟩
  have low : m.trace.size ≤ j := Nat.le_of_not_lt old
  by_cases first : i < m.trace.size
  · have hi' := (getElem?_of_prefix t.pre first).symm.trans hi
    exact ⟨fun made uses => create_use g t hi' made low hj uses,
      fun uses ⟨_, ends⟩ => use_life g t hi' uses low hj ends⟩
  · have low' : m.trace.size ≤ i := Nat.le_of_not_lt first
    exact ⟨fun made uses => own_before t low' hi (by rw [made]; rfl) hj (use_of_object uses) lt,
      fun uses ⟨_, ends⟩ => own_before t low' hi (use_of_object uses) hj (by rw [ends]; rfl) lt⟩

/-! ## The two statements -/

end HandleOrder

open HandleOrder in
/-- An object is created before it is used and used before its life ends,
however its handles move. -/
theorem handlesOrdered_of (uses : StatementUsesOrdered) (moves : HandlesMove) (keeps : HoldersKeepOrder) :
    HandlesOrdered := by
  intro C P Q _ c env J V den m m' src sound permitted values reach step faithful free order
  exact order_next ⟨uses, moves, keeps⟩
    ⟨sound, permitted, values, reach, step, faithful, free, order⟩

open HandleOrder in
/-- Two conflicting accesses to a frozen value or a one-word cell are in
order. -/
theorem frozenWordsOrdered_of (handles : HandlesOrdered) : FrozenWordsOrdered := by
  intro C P Q _ c env J V den m m' src sound permitted values reach step faithful free order
  intro i j e a lt _ hi ki root clash
  have next := reach.tail step
  have order' := handles C P Q c env J V den m m' src sound permitted values reach step faithful free order
  obtain ⟨e', a', hj, kj, other, over⟩ := conflict_elim clash hi ki
  have writes : (a.writes || a'.writes) = true := by
    rw [conflict_eq_conflictE hi hj] at clash
    unfold conflictE at clash
    rw [ki, kj] at clash
    simp only [Bool.and_eq_true] at clash
    exact clash.2
  obtain ⟨o, rooti⟩ : ∃ o, a.place.root = .frozen o ∨ a.place.root = .word o := by
    cases r : a.place.root with
    | frozen o => exact ⟨o, .inl rfl⟩
    | word o => exact ⟨o, .inr rfl⟩
    | binding _ _ => rw [r] at root; exact root.elim
    | state _ => rw [r] at root; exact root.elim
    | constant _ => rw [r] at root; exact root.elim
  have same := roots_eq over
  exact classes_ordered next order' lt hi hj ki kj rooti same other writes
    (classify next faithful.stayLocal hi ki rooti)
    (classify next faithful.stayLocal hj kj (same ▸ rooti))

/-! ## The statements proved -/

/-- The creation of a live object comes before whoever holds a handle of it.
Each use of it has a holder left or comes before the end of a handle, also a
use of a value that the frame only borrows. -/
theorem holdersKeepOrder : HoldersKeepOrder := by
  intro C P Q _ c env J V den m sound permitted values reach faithful free order runs o live
  have g : HolderOrder.Good c env J V den m := ⟨sound, permitted, values, reach, faithful, free, order⟩
  exact ⟨fun _ _ first hi made _ held => HolderOrder.creations_settled g runs live first hi made held,
    fun m₀ m₁ s i on used lead => FrozenBorrow.Order.usesLast g runs o live m₀ m₁ s i on used lead⟩

namespace HolderOrder

theorem handlesOrdered : HandlesOrdered :=
  handlesOrdered_of statementUsesOrdered handlesMove holdersKeepOrder

theorem frozenWordsOrdered : FrozenWordsOrdered :=
  frozenWordsOrdered_of handlesOrdered

theorem chapterTwelveRaceFree : ChapterTwelveRaceFree :=
  chapterTwelveRaceFree_of bindingsOrdered statesOrdered handlesOrdered frozenWordsOrdered

#print axioms handlesOrdered
#print axioms frozenWordsOrdered
#print axioms chapterTwelveRaceFree

end HolderOrder

end Kernel
