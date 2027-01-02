module

public import Whitefoot.ContextParts
public import Whitefoot.SourceNames
public import Whitefoot.SourceRowsProof
public import Whitefoot.ConcurrencyProof.CopiesUnnamed
public import Whitefoot.MemberRowsProof

/-!
# A source's rows name no member's copy, and refer to no temporary

Each row of a source's code names the bindings its statement writes or has in
scope, places under them, places that what it reads selects, and the places
the reader's releases give. Where the names of the source and of the
parameters its instances have, and those releases, are none of the machine's
copies, and no name of the source is a temporary of the construct table's
or an opened state's (`OpenName`, `ReaderNames`), each row is plain (`SiteCode.rowAt_plain`): a temporary is
written and taken whole, and no reference is formed of one. What the host
supplies selects no place (`RowsNameTheirPlaces`), so no strand of an
execution names a member's copy (`siteCode_copiesUnnamed`).
-/

@[expose] public section


namespace Kernel

/-- The names of a source are none the machine keeps for its copies, none the
construct table keeps for its temporaries and none the symbolic code gives an
opened state (`OpenName`), the names of the parameters of each
instance a reader gives of a function with no source body are no copies', and
the releases it gives for bindings that are no copies are of such places. -/
structure ReaderNames (prm : RowParams) (src : Source) : Prop where
  source : ∀ f ∈ src.fns, FnNames f
  target : ∀ caller at_ t, prm.target caller at_ = some t → ∀ p ∈ t.params, PlainName p.1
  release : ∀ pt act gone, NamesPlain gone → ∀ e ∈ prm.release pt act gone, e.1.outsideCopies = true
  remaining : ∀ pt act gone rest, NamesPlain gone → prm.remaining pt act gone = some rest →
    ∀ e ∈ rest, e.1.outsideCopies = true

namespace SourceCopies

open SourceNames

variable {P : Type}

/-! ## Controls -/

private theorem named {x : String} (h : PlainName x) : (!x.startsWith copyPrefix) = true := by
  rw [show x.startsWith copyPrefix = false from h]
  rfl

/-- Arguments with plain names and plain values. -/
def ArgsPlain (args : List (String × Held)) : Prop := ∀ a ∈ args, PlainName a.1 ∧ a.2.Plain

private theorem argPlaces {args : List (String × Held)} (h : ArgsPlain args) :
    ∀ p ∈ (args.map (·.2)).flatMap Held.places, p.outsideCopies = true := by
  intro p hp
  obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  exact (h a ha).2.outside p hp

private theorem argNames {args : List (String × Held)} (h : ArgsPlain args) :
    (args.all fun a => !a.1.startsWith copyPrefix) = true :=
  List.all_eq_true.mpr fun a ha => named (h a ha).1

/-- A destination, if there is one, is no copy. -/
def DestPlain (dest : Option Place) : Prop := ∀ p, dest = some p → p.outsideCopies = true

private theorem destNone : DestPlain none := fun _ e => by cases e

private theorem destSome {p : Place} (h : p.outsideCopies = true) : DestPlain (some p) := fun _ e => by
  cases e
  exact h

private theorem noDests : ∀ p ∈ ([] : List Place), p.outsideCopies = true := fun _ mem => by cases mem

private theorem oneDest {q : Place} (h : q.outsideCopies = true) : ∀ p ∈ [q], p.outsideCopies = true := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact h

private theorem destList {dest : Option Place} (h : DestPlain dest) :
    ∀ p ∈ dest.toList, p.outsideCopies = true := fun p hp => h p (Option.mem_toList.mp hp)

private theorem noValues : ∀ v ∈ ([] : List Held), v.Plain := fun _ mem => by cases mem

private theorem argValues {args : List (String × Held)} (h : ArgsPlain args) : ∀ v ∈ args.map (·.2), v.Plain := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  exact (h a ha).2

private theorem finishCall {e r : P} {args : List (String × Held)} {dests : List Place} (h : ArgsPlain args)
    (hd : ∀ p ∈ dests, p.outsideCopies = true) : RowPlain (.finish (.call e args dests r)) := by
  refine .finish ?_ rfl (argValues h)
  simp only [Control.outsideCopies, Control.places, Control.passes, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun p hp => ?_, argNames h⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact hd p hp
  · exact argPlaces h p hp

private theorem finishStart {e r : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} (h : ArgsPlain args) (hd : DestPlain dest) :
    RowPlain (.finish (.start e args dest r walk)) := by
  refine .finish ?_ rfl (argValues h)
  simp only [Control.outsideCopies, Control.places, Control.passes, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun p hp => ?_, argNames h⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact destList hd p hp
  · exact argPlaces h p hp

private theorem finishExit {ends : List String} {rel : List (Place × (Owned → List ObjId))} {next : P}
    (hr : ∀ e ∈ rel, e.1.outsideCopies = true) : RowPlain (.finish (.scopeExit ends rel next)) := by
  refine .finish ?_ rfl noValues
  simp only [Control.outsideCopies, Control.places, Control.passes, List.flatMap_nil, List.append_nil,
    Bool.and_true]
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact hr e he

private theorem finishDest {ctl : Control P} {dest : Place} (places : ctl.places = [dest])
    (passes : ctl.passes = []) (kind : ctl.takesInput = false)
    (others : ctl.outsideCopies = (ctl.places ++ ctl.passes.flatMap Held.places).all Place.outsideCopies)
    (h : dest.outsideCopies = true) : RowPlain (.finish ctl) := by
  refine .finish ?_ kind (by rw [passes]; exact noValues)
  rw [others, places, passes]
  simp only [List.flatMap_nil, List.append_nil, List.all_cons, List.all_nil, Bool.and_true]
  exact h

private theorem finishCreate {kind : ObjKind} {walk : Owned → List ObjId} {v : Owned} {dest : Place} {next : P}
    (h : dest.outsideCopies = true) : RowPlain (.finish (.create kind walk v dest next)) :=
  finishDest rfl rfl rfl (Bool.and_true _) h

private theorem finishShare {o : ObjId} {dest : Place} {next : P} (h : dest.outsideCopies = true) :
    RowPlain (.finish (.share o dest next)) :=
  finishDest rfl rfl rfl (Bool.and_true _) h

private theorem finishJoinOne {dest : Place} {next : P} (h : dest.outsideCopies = true) :
    RowPlain (.finish (.joinOne dest next)) :=
  finishDest rfl rfl rfl (Bool.and_true _) h

private theorem finishRet {vs : List Owned} : RowPlain (P := P) (.finish (.ret vs)) := by
  have values : ∀ v ∈ vs.map Held.owned, v.Plain := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact owned_plain w
  refine .finish ?_ rfl values
  simp only [Control.outsideCopies, Control.places, Control.passes, Bool.and_true, List.nil_append]
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp hp
  exact (values v hv).outside p hp

private theorem finishBegin {o : ObjId} {h : Atomic} {next : P} (words : h.words = []) :
    RowPlain (.finish (.atomicBegin o h next)) := by
  refine .finish ?_ rfl noValues
  simp only [Control.outsideCopies, Control.places, Control.passes, words, List.flatMap_nil, List.append_nil,
    List.all_nil, Bool.and_self]

private theorem finishTail {e : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (h : ArgsPlain args) (hr : ∀ e ∈ rel, e.1.outsideCopies = true) : RowPlain (.finish (.tail e args rel)) := by
  refine .finish ?_ rfl (argValues h)
  simp only [Control.outsideCopies, Control.places, Control.passes, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun p hp => ?_, argNames h⟩
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact hr e he
  · exact argPlaces h p hp

private theorem finishHost {fn : HostFn} {vs : List Owned} {waits : Bool} {dest : Place} {writes : List Place}
    {next : P} (hd : dest.outsideCopies = true) (hw : ∀ p ∈ writes, p.outsideCopies = true) :
    RowPlain (.finish (.host fn vs waits dest writes next)) := by
  refine .finish ?_ rfl noValues
  simp only [Control.outsideCopies, Control.places, Control.passes, List.flatMap_nil, List.append_nil,
    Bool.and_true]
  refine List.all_eq_true.mpr fun p hp => ?_
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hd
  · exact hw p hp

private theorem finishEnd {fn : HostFn} {vs : List Owned} {status : Held} {dest : Option Place} :
    RowPlain (P := P) (.finish (.endExecution fn vs status dest)) := .finish rfl rfl noValues

private theorem finishing {c : Control P} (h : RowPlain (.finish c)) : RowPlain (.finish c) := h

private theorem plain_ite {c : Prop} [Decidable c] {a b : Row P} (yes : RowPlain a) (no : RowPlain b) :
    RowPlain (if c then a else b) := by
  split
  · exact yes
  · exact no

/-! ## Evaluating operands -/

section Operands

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}

private theorem plain_writeAll {writes : List (Place × Held)} {next : Row P}
    (hw : ∀ w ∈ writes, (w.1.outsideCopies = true ∧ ¬ w.1.Displaced) ∧ w.2.Plain) (h : RowPlain next) :
    RowPlain (writeAll writes next) := by
  induction writes with
  | nil => exact h
  | cons w ws ih =>
    obtain ⟨p, v⟩ := w
    have one := hw (p, v) List.mem_cons_self
    exact .write one.1.1 one.2 (fun is => absurd is one.1.2) (ih fun x hx => hw x (List.mem_cons_of_mem _ hx))

private theorem plain_fromResult {r : Except String Owned} {k : Held → Row P}
    (hk : ∀ h : Held, h.Plain → RowPlain (k h)) : RowPlain (fromResult r k) := by
  cases r with
  | ok v => exact hk _ (owned_plain v)
  | error why => exact .outside why

/-- A property of rows that a walk over operands keeps: it holds of one that
stops, and of a read or a consumption of an open place that goes on so with
each plain value. -/
structure WalkClosed (G : Row P → Prop) : Prop where
  outside : ∀ why, G (.outside why)
  read : ∀ {p : Place} {k : Held → Row P}, p.Open → (∀ h : Held, h.Plain → G (k h)) → G (.read p k)
  consume : ∀ {p : Place} {mark : Bool} {k : Held → Row P}, p.Open → (∀ h : Held, h.Plain → G (k h)) →
    G (.consume p k mark)

private theorem plain_closed : WalkClosed (RowPlain (P := P)) :=
  ⟨.outside, fun open_ => .read open_.outside, fun open_ => .consume open_.outside⟩

variable {G : Row P → Prop}

private theorem plain_runBase (cl : WalkClosed G) {held : Bool} {p : KeyedPlace} {k : Held → Row P}
    (hp : p.borrowed.Plain) (hk : ∀ h : Held, h.Plain → G (k h)) : G (withRunBase held p k) := by
  cases held with
  | true => exact cl.read (ref_place hp) hk
  | false => exact hk _ hp

/-- A place an expression names is no copy, and neither is a key it is reached by. -/
private theorem keyed_plain {q : Place} {ks : List Place} (h : q.Open)
    (hks : ∀ p ∈ ks, p.Open) : (KeyedPlace.borrowed ⟨q, ks⟩).Plain := ref_plain_keys h hks

private theorem plain_run (cl : WalkClosed G) {sub? : Option Subscript} {base lo hi : Held} {k : Held → Row P}
    (hb : base.Plain) (hk : ∀ h : Held, h.Plain → G (k h)) : G (withRun sub? base lo hi k) := by
  cases base with
  | owned v =>
    simp only [withRun]
    repeat' first
      | exact cl.outside _
      | split
  | range b es ks =>
    simp only [withRun]
    repeat' first
      | exact cl.outside _
      | exact hk _ (cut_plain hb _ _)
      | split
  | ref q ks =>
    have hq := ref_place hb
    simp only [withRun]
    repeat' first
      | exact cl.outside _
      | exact hk _ (slots_plain hb _ _ _ _ _)
      | (refine cl.read (Place.open_of_root (p := q) rfl hq) ?_; intro _ _)
      | split

private theorem plain_count (cl : WalkClosed G) {k : Held → Row P} (hk : ∀ h : Held, h.Plain → G (k h))
    (h : Held) : G (withCount k h) := by
  simp only [withCount]
  split
  · exact hk _ (owned_plain _)
  · exact cl.outside _

private theorem plain_entries (cl : WalkClosed G) {k : Place → List Place → Row P}
    (hk : ∀ q ks, q.Open → (∀ p ∈ ks, p.Open) → G (k q ks)) {h : Held}
    (hh : h.Plain) : G (withEntriesLength k h) := by
  cases h with
  | owned v => exact cl.outside _
  | ref q ks => exact cl.outside _
  | range b es ks =>
    obtain ⟨m, keyed⟩ := b
    cases keyed with
    | some _ => exact cl.outside _
    | none =>
      exact hk _ _ (Place.open_of_root (p := m) rfl (hh m (range_places.mpr (.inr (.inl rfl)))))
        fun p hp => hh p (range_places.mpr (.inr (.inr hp)))

private theorem plain_keyBytes (cl : WalkClosed G) {ps : List Place} {k : Prelude.MapKey → Row P} (hp : ∀ p ∈ ps, p.Open)
    (hk : ∀ key, G (k key)) : G (Row.readKeyBytes ps k) := by
  induction ps generalizing k with
  | nil => exact hk []
  | cons p ps ih =>
    refine cl.read (hp p List.mem_cons_self) fun h _ => ?_
    cases h with
    | owned v =>
      dsimp only
      cases Prelude.KeySet.byte (some v) with
      | some b => exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) fun key => hk (b :: key)
      | none => exact cl.outside _
    | ref | range => exact cl.outside _

/-- The entries selected lie in the map, and the reference to them carries the
key sets both places are reached by, and the selecting one. -/
private theorem plain_mapEntries (cl : WalkClosed G) {p q : KeyedPlace} {k : Held → Row P}
    (hp : p.borrowed.Plain) (hq : q.borrowed.Plain)
    (hk : ∀ h : Held, h.Plain → G (k h)) : G (Row.mapEntries p.borrowed q.borrowed k) := by
  refine cl.read (ref_place hq) fun h _ => ?_
  cases h with
  | owned v =>
    dsimp only
    cases Prelude.KeySet.ofOwned v with
    | some keys =>
      refine hk _ fun r hr => ?_
      rcases range_places.mp hr with hr | rfl | hr
      · obtain ⟨key, _, rfl⟩ := List.mem_map.mp hr
        exact Place.open_of_root (p := p.place) rfl (ref_place hp)
      · exact ref_place hp
      · rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · exact keys_plain hp r hr
          · exact keys_plain hq r hr
        · obtain rfl := List.mem_singleton.mp hr
          exact ref_place hq
    | none => exact cl.outside _
  | ref | range => exact cl.outside _

/-- What a row does with the value of a held offset it reads. An open name and
a temporary can hold one. -/
private abbrev SlotClosed (G : Row P → Prop) (act : ActId) (scope : List (String × String)) : Prop :=
  ∀ {x r : String}, List.lookup x scope = some r → ∀ {k : Held → Row P}, (∀ h : Held, h.Plain → G (k h)) →
    G (.read (Place.binding act r) k)

private theorem closed_operands (cl : WalkClosed G) (prm : RowParams) (src : Source) (act : ActId)
    {scope : List (String × String)} (slots : SlotClosed G act scope) (fuel : Nat) :
    (∀ n (k : Held → Row P), n.Every (Finds scope) → (∀ h : Held, h.Plain → G (k h)) →
      G (withAtom prm src act scope fuel n k)) ∧
    (∀ n (k : KeyedPlace → Row P), n.Every (Finds scope) → (∀ q : KeyedPlace, q.borrowed.Plain → G (k q)) →
      G (withPlace prm src act scope fuel n k)) ∧
    (∀ (p : KeyedPlace) ss (k : KeyedPlace → Row P), (∀ s ∈ ss, s.Every (Finds scope)) → p.borrowed.Plain →
      (∀ q : KeyedPlace, q.borrowed.Plain → G (k q)) →
      G (withSteps prm src act scope fuel p ss k)) ∧
    (∀ r (k : Held → Row P), (r.holder.getD r.base).Every (Finds scope) ∧ r.lo.Every (Finds scope) ∧
        r.hi.Every (Finds scope) → (∀ h : Held, h.Plain → G (k h)) →
      G (withRunOf prm src act scope fuel r k)) ∧
    (∀ (h : Held) s ss (k : KeyedPlace → Row P), s.Every (Finds scope) → (∀ s ∈ ss, s.Every (Finds scope)) →
      h.Plain → (∀ q : KeyedPlace, q.borrowed.Plain → G (k q)) →
      G (withRangeStep prm src act scope fuel h s ss k)) ∧
    (∀ (h : Held) ss (k : KeyedPlace → Row P), (∀ s ∈ ss, s.Every (Finds scope)) → h.Plain →
      (∀ q : KeyedPlace, q.borrowed.Plain → G (k q)) →
      G (withElement prm src act scope fuel h ss k)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;> exact cl.outside _
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k hn hk
      rw [withAtom]
      split
      · split
        · exact hk _ (owned_plain _)
        · exact cl.outside _
      · rename_i w p kids
        split
        · split
          · exact slots (by assumption) hk
          · exact cl.outside _
        · exact place _ _ (kid hn (by rw [kids]; simp)) fun q hq => cl.consume (ref_place hq) hk
      · rename_i w p kids
        have hp : p.Every (Finds scope) := kid (first hn kids) (by simp [Tree.kids])
        cases run : runBorrow? p with
        | none =>
          dsimp only
          cases entries : entriesBorrow? (prm.key src) p with
          | some ends =>
            exact place _ _ (entriesParts hp entries).1 fun q hq =>
              place _ _ (entriesParts hp entries).2 fun s hs => plain_mapEntries cl hq hs hk
          | none =>
            dsimp only
            split
            · rename_i measured
              split
              · rename_i holder
                exact place _ _ (referentPart (measuredBase hp measured) holder) fun q hq =>
                  cl.read (ref_place hq) fun h hh =>
                    plain_entries cl (fun _ _ hm hks => hk _ (ref_plain_keys hm hks)) hh
              · exact cl.outside _
            · split
              · rename_i d descriptor
                have parts := descriptorParts hp descriptor
                refine place _ _ parts.1 fun q hq => ?_
                have next (i : Held) : G (withDescriptor d q i k) := by
                  unfold withDescriptor
                  repeat' first
                    | exact cl.outside _
                    | exact plain_run cl hq hk
                    | (refine cl.read (Place.open_of_root (p := q.place) rfl (ref_place hq)) ?_; intro _ _)
                    | split
                split
                · rename_i index
                  exact atom _ _ (parts.2 _ index) fun i _ => next i
                · exact next _
              · exact place _ _ hp fun q hq => hk _ hq
        | some r => exact runOf _ _ (runParts hp run) hk
      · rename_i p _ kids
        have hp : p.Every (Finds scope) := first hn kids
        split
        · rename_i measured
          exact place _ _ (measuredBase hp measured) fun q hq =>
            cl.read (Place.open_of_root (p := q.place) rfl (ref_place hq)) hk
        · rename_i measured
          have hb := measuredBase hp measured
          split
          · rename_i run
            exact runOf _ _ (runParts hb run) fun h _ => plain_count cl hk h
          · split
            · rename_i holder
              exact place _ _ (referentPart hb holder) fun q hq => cl.read (ref_place hq) fun h _ => plain_count cl hk h
            · exact cl.outside _
        · rename_i measured
          split
          · rename_i holder
            exact place _ _ (referentPart (measuredBase hp measured) holder) fun q hq =>
              cl.read (ref_place hq) fun h hh => plain_entries cl (fun _ _ hm _ => cl.read hm hk) hh
          · exact cl.outside _
        · exact place _ _ hp fun q hq => cl.read (ref_place hq) hk
      · exact cl.outside _
    · intro n k hn hk
      rw [withPlace]
      split
      · rename_i x ss kids
        have rest : ∀ s ∈ ss, s.Every (Finds scope) := fun s hs =>
          kid hn (by rw [kids]; exact List.mem_cons_of_mem _ hs)
        have word : Finds scope x.text := leaf (kid (first hn kids) List.mem_cons_self)
        split
        · exact steps _ _ _ rest (ref_plain (binding_open (word _ (by assumption)))) hk
        · split
          · exact steps _ _ _ rest (ref_plain ⟨fun _ _ h => nomatch h⟩) hk
          · exact cl.outside _
      · exact cl.outside _
    · intro p ss k hss hp hk
      cases ss with
      | nil =>
        rw [withSteps]
        exact hk p hp
      | cons s rest =>
        have one : s.Every (Finds scope) := hss s List.mem_cons_self
        have more : ∀ t ∈ rest, t.Every (Finds scope) := fun t ht => hss t (List.mem_cons_of_mem _ ht)
        simp only [withSteps, withField, withSlot]
        repeat' first
          | exact cl.outside _
          | exact steps _ _ _ more (keyed_plain (q := ⟨.frozen _, []⟩) ⟨fun _ _ eq => nomatch eq⟩ (keys_plain hp)) hk
          | exact steps _ _ _ more
              (keyed_plain (Place.open_of_root (p := p.place) rfl (ref_place hp)) (keys_plain hp)) hk
          | exact steps _ _ _ more
              (keyed_plain (deref_plain (by assumption) (by assumption)) (keys_plain (by assumption))) hk
          | exact range _ _ _ _ one more (by assumption) hk
          | exact range _ _ _ _ (more _ List.mem_cons_self) (fun t ht => more t (List.mem_cons_of_mem _ ht))
              (by assumption) hk
          | exact element _ _ _ more (by assumption) hk
          | (refine cl.read (Place.open_of_root (p := p.place) rfl (ref_place hp)) ?_; intro h hh)
          | (refine plain_keyBytes cl
              (fun q hq => (by assumption : Held.Plain _) q (range_places.mpr (.inl hq))) ?_; intro _)
          | (refine atom _ _ ?_ ?_
             · exact kid one (by rw [(by assumption : s.kids = _)]; simp)
             intro _ _)
          | split
    · intro r k hr hk
      rw [withRunOf]
      exact place _ _ hr.1 fun q hq => plain_runBase cl hq fun base hb =>
        atom _ _ hr.2.1 fun lo _ => atom _ _ hr.2.2 fun hi _ => plain_run cl hb hk
    · intro h s ss k hs hss hh hk
      rw [withRangeStep]
      split
      · rename_i ends
        have parts := rangeParts hs ends
        exact atom _ _ parts.1 fun lo _ => atom _ _ parts.2 fun hi _ => plain_run cl hh fun run hr =>
          element _ _ _ hss hr hk
      · exact cl.outside _
    · intro h ss k hss hh hk
      cases ss with
      | nil =>
        rw [withElement]
        exact cl.outside _
      | cons s rest =>
        have one : s.Every (Finds scope) := hss s List.mem_cons_self
        have more : ∀ t ∈ rest, t.Every (Finds scope) := fun t ht => hss t (List.mem_cons_of_mem _ ht)
        rw [withElement]
        repeat' first
          | exact cl.outside _
          | exact steps _ _ _ more (keyed_plain (deref_plain (by assumption) hh) (keys_plain hh)) hk
          | (refine atom _ _ ?_ ?_
             · exact kid one (by rw [(by assumption : s.kids = _)]; simp)
             intro _ _)
          | split

/-- Before its continuation an operand only reads and consumes. Keep
the stronger information about consumed places for reserved slots. -/
inductive OperandPrefix (post : Row P → Prop) : Row P → Prop where
  | done {row} : post row → OperandPrefix post row
  | outside (why : String) : OperandPrefix post (.outside why)
  | read {p : Place} {k : Held → Row P} : p.outsideCopies = true →
      (∀ h : Held, h.Plain → OperandPrefix post (k h)) → OperandPrefix post (.read p k)
  | consume {p : Place} {mark : Bool} {k : Held → Row P} : p.Open →
      (∀ h : Held, h.Plain → OperandPrefix post (k h)) → OperandPrefix post (.consume p k mark)

private theorem prefix_closed {post : Row P → Prop} : WalkClosed (OperandPrefix post) :=
  ⟨.outside, fun open_ => .read open_.outside, .consume⟩

private theorem slots_prefix {post : Row P → Prop} (hs : ScopePlain scope) :
    SlotClosed (OperandPrefix post) act scope := fun look _ hk => .read (binding_plain (hs.found look).plain) hk

private theorem slots_read (hs : ScopePlain scope) : SlotClosed (RowPlain (P := P)) act scope :=
  fun look _ hk => .read (binding_plain (hs.found look).plain) hk

theorem atom_prefix {post : Row P → Prop} (hs : ScopePlain scope) {n : Tree} (hn : n.Clean) {k : Held → Row P}
    (hk : ∀ h : Held, h.Plain → post (k h)) : OperandPrefix post (withAtom prm src act scope fuel n k) :=
  (closed_operands prefix_closed prm src act (slots_prefix hs) fuel).1 n k (hs.finds hn) fun h hh => .done (hk h hh)

theorem place_prefix {post : Row P → Prop} (hs : ScopePlain scope) {n : Tree} (hn : n.Clean) {k : KeyedPlace → Row P}
    (hk : ∀ q : KeyedPlace, q.place.Open → q.borrowed.Plain → post (k q)) :
    OperandPrefix post (withPlace prm src act scope fuel n k) :=
  (closed_operands prefix_closed prm src act (slots_prefix hs) fuel).2.1 n k (hs.finds hn) fun q hq => .done (hk q (ref_place hq) hq)

theorem plain_withAtom (hs : ScopePlain scope) {n : Tree} (hn : n.Clean) {k : Held → Row P}
    (hk : ∀ h : Held, h.Plain → RowPlain (k h)) : RowPlain (withAtom prm src act scope fuel n k) :=
  (closed_operands plain_closed prm src act (slots_read hs) fuel).1 n k (hs.finds hn) hk

theorem plain_withPlace (hs : ScopePlain scope) {n : Tree} (hn : n.Clean) {k : KeyedPlace → Row P}
    (hk : ∀ q : KeyedPlace, q.place.Open → q.borrowed.Plain → RowPlain (k q)) :
    RowPlain (withPlace prm src act scope fuel n k) :=
  (closed_operands plain_closed prm src act (slots_read hs) fuel).2.1 n k (hs.finds hn) fun q hq => hk q (ref_place hq) hq

/-- What a walk to a place keeps of the row it goes on to, where the scope gives
open names alone. -/
theorem closed_withPlace (cl : WalkClosed G) (hs : ScopeOf OpenName scope) {n : Tree} {k : KeyedPlace → Row P}
    (hk : ∀ q : KeyedPlace, q.borrowed.Plain → G (k q)) : G (withPlace prm src act scope fuel n k) :=
  (closed_operands cl prm src act (fun look _ hk => cl.read (binding_open (hs.lookup look)) hk) fuel).2.1 n k
    (fun _ _ _ look => hs.lookup look) hk

private theorem plain_withHandles (hs : ScopePlain scope) {ps : List Tree} (hps : ∀ p ∈ ps, p.Clean) {k : List ObjId → Row P}
    (hk : ∀ os, RowPlain (k os)) : RowPlain (withHandles prm src act scope fuel ps k) := by
  induction ps generalizing k with
  | nil =>
    rw [withHandles]
    exact hk []
  | cons p ps ih =>
    rw [withHandles]
    refine plain_withPlace hs (hps p List.mem_cons_self) fun q hq _ => .read hq.outside fun h _ => ?_
    split
    · exact ih (fun x hx => hps x (List.mem_cons_of_mem _ hx)) fun os => hk (_ :: os)
    · exact .outside _

theorem plain_withAtoms (hs : ScopePlain scope) {ns : List Tree} (hns : ∀ n ∈ ns, n.Clean) {k : List Held → Row P}
    (hk : ∀ vs : List Held, (∀ v ∈ vs, v.Plain) → RowPlain (k vs)) :
    RowPlain (withAtoms prm src act scope fuel ns k) := by
  induction ns generalizing k with
  | nil =>
    rw [withAtoms]
    exact hk [] fun _ mem => by cases mem
  | cons n ns ih =>
    rw [withAtoms]
    refine plain_withAtom hs (hns n List.mem_cons_self) fun v hv =>
      ih (fun x hx => hns x (List.mem_cons_of_mem _ hx)) fun vs hvs => hk (v :: vs) fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv
    · exact hvs x hx

theorem plain_withArgs (hs : ScopePlain scope) {as : List (String × Tree)} {k : List (String × Held) → Row P}
    (names : ∀ a ∈ as, PlainName a.1) (trees : ∀ a ∈ as, a.2.Clean)
    (hk : ∀ args, ArgsPlain args → RowPlain (k args)) :
    RowPlain (withArgs prm src act scope fuel as k) := by
  unfold withArgs
  refine plain_withAtoms hs (fun t ht => ?_) fun vs hvs => hk _ fun a ha => ?_
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    exact trees b hb
  obtain ⟨x, v⟩ := a
  obtain ⟨left, right⟩ := List.of_mem_zip ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp left
  exact ⟨names b hb, hvs v right⟩

private theorem plain_exchange {a b : Place} {ka kb : List Place} {next : Row P}
    (h : ∀ v ∈ [Held.ref a ka, Held.ref b kb], v.Plain) (hn : RowPlain next) :
    RowPlain (Row.exchange a b next) := by
  have ha := ref_place (h (Held.ref a ka) List.mem_cons_self)
  have hb := ref_place (h (Held.ref b kb) (List.mem_cons_of_mem _ List.mem_cons_self))
  unfold Row.exchange
  exact .read ha.outside fun x hx => .read hb.outside fun y hy =>
    .write ha.outside hy (fun _ => hb) (.write hb.outside hx (fun is => absurd is hb.kept) hn)

theorem plain_withExpr (hs : ScopePlain scope) {e : Tree} (he : e.Clean) {k : Held → Row P}
    (hk : ∀ h : Held, h.Plain → RowPlain (k h)) : RowPlain (withExpr prm src act scope fuel e k) := by
  have all := operandTrees he
  unfold operandsOf at all
  simp only [withExpr]
  repeat' first
    | exact .outside _
    | exact hk _ (owned_plain _)
    | exact plain_withAtom hs (first he (by assumption)) hk
    | exact plain_fromResult hk
    | exact plain_exchange (by assumption) (hk _ (owned_plain _))
    | (refine plain_withAtoms hs ?_ ?_
       · rw [(by assumption : e.kids = _)] at all
         exact all
       intro _ _)
    | split

private theorem consValues {h : Held} {vs : List Held} (one : h.Plain) (more : ∀ v ∈ vs, v.Plain) :
    ∀ v ∈ h :: vs, v.Plain := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact one
  · exact more v hv

theorem plain_withExprs (hs : ScopePlain scope) {es : List Tree} (hes : ∀ e ∈ es, e.Clean) {k : List Held → Row P}
    (hk : ∀ vs : List Held, (∀ v ∈ vs, v.Plain) → RowPlain (k vs)) :
    RowPlain (withExprs prm src act scope fuel es k) := by
  induction es generalizing k with
  | nil =>
    rw [withExprs]
    exact hk [] noValues
  | cons e es ih =>
    rw [withExprs]
    exact plain_withExpr hs (hes e List.mem_cons_self) fun h hh =>
      ih (fun x hx => hes x (List.mem_cons_of_mem _ hx)) fun vs hvs => hk (h :: vs) (consValues hh hvs)

private theorem listSlot_plain {i : Nat} : (listSlot act i).outsideCopies = true :=
  binding_plain (plainName_append (w := "#list") (by decide +kernel) (by decide +kernel) (toString i))

private theorem plain_takeOne {p : Place} {copy : Option Bool} {k : Held → Row P} (hp : p.outsideCopies = true)
    (hk : ∀ h : Held, h.Plain → RowPlain (k h)) : RowPlain (takeOne p copy k) := by
  cases copy with
  | none => exact .outside _
  | some copy =>
    cases copy with
    | false => exact .consume hp hk
    | true => exact .read hp hk

private theorem plain_takeHeld {ps : List (Place × Option Bool)} {k : List Held → Row P}
    (hp : ∀ e ∈ ps, e.1.outsideCopies = true)
    (hk : ∀ hs : List Held, (∀ v ∈ hs, v.Plain) → RowPlain (k hs)) : RowPlain (takeHeld ps k) := by
  induction ps generalizing k with
  | nil => exact hk [] noValues
  | cons e ps ih =>
    exact plain_takeOne (hp e List.mem_cons_self) fun h hh =>
      ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) fun hs hhs => hk (h :: hs) (consValues hh hhs)

private theorem plain_takeUpdated (hs : ScopePlain scope) {place : Tree} (clean : place.Clean) {moves : Bool} {enter : Place → Held → Row P}
    (hk : ∀ q : Place, q.Open → ∀ h : Held, h.Plain → RowPlain (enter q h)) :
    RowPlain (takeUpdated prm src act scope fuel place moves enter) := by
  unfold takeUpdated
  refine plain_withPlace hs clean fun q hq _ => ?_
  split
  · exact .consume hq.outside (hk q.place hq)
  · exact .read hq.outside (hk q.place hq)

private theorem plain_propagate {outcome : Owned → Except String (Bool × Owned)} {onOk : Owned → Row P}
    {onErr : Held → Row P} (ok : ∀ x, RowPlain (onOk x)) (err : ∀ h : Held, h.Plain → RowPlain (onErr h))
    (h : Held) : RowPlain (propagateCont outcome onOk onErr h) := by
  cases h with
  | owned v =>
    simp only [propagateCont]
    split
    · exact ok _
    · exact err _ (owned_plain _)
    · exact .outside _
  | ref _ _ => exact .outside _
  | range _ _ _ => exact .outside _

end Operands

/-! ## The construct table's rows -/

section Rows

variable {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat} {f : SourceFn}

/-- What a call binds: its arguments, and once more each reference it passes. -/
theorem boundArgs_plain {refs : List String} {args : List (String × Held)} (h : ArgsPlain args) :
    ArgsPlain (boundArgs refs args) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ⟨SourceNames.entry _, (h b (List.mem_filter.mp hb).1).2⟩

theorem passArgs_plain : ∀ {ps : List (String × PassMode)} {hs : List Held} {args : List (String × Held)},
    passArgs ps hs = .ok args → (∀ p ∈ ps, PlainName p.1) → (∀ v ∈ hs, v.Plain) → ArgsPlain args
  | [], [], _, h, _, _ => by
    cases h
    intro a ha
    cases ha
  | [], _ :: _, _, h, _, _ => by cases h
  | _ :: _, [], _, h, _, _ => by cases h
  | (x, mode) :: ps, v :: hs, args, h, names, plain => by
    rw [passArgs] at h
    split at h
    · cases h
    · rename_i rest found
      have more := passArgs_plain found (fun p hp => names p (List.mem_cons_of_mem _ hp))
        (fun v hv => plain v (List.mem_cons_of_mem _ hv))
      have one := names _ List.mem_cons_self
      have first := plain _ List.mem_cons_self
      split at h
      all_goals first
        | (cases h; done)
        | (cases h
           intro a ha
           rcases List.mem_cons.mp ha with rfl | ha
           · exact ⟨one, first⟩
           · exact more a ha)

private theorem plain_withPassed {ps : List (String × PassMode)} {hs : List Held} {k : List (String × Held) → Row P}
    (names : ∀ p ∈ ps, PlainName p.1) (values : ∀ v ∈ hs, v.Plain) (hk : ∀ args, ArgsPlain args → RowPlain (k args)) :
    RowPlain (withPassed ps hs k) := by
  unfold withPassed
  split
  · exact hk _ (boundArgs_plain (passArgs_plain (by assumption) names values))
  · exact .outside _

/-- The places a host writes are those the arguments of its parameters
select. -/
private theorem written_plain {args : List (String × Held)} (h : ArgsPlain args) {writes : List String} :
    ∀ p ∈ writes.flatMap fun x => ((args.lookup x).bind (·.targets)).getD [], p.outsideCopies = true := by
  intro p hp
  obtain ⟨x, _, hp⟩ := List.mem_flatMap.mp hp
  cases found : args.lookup x with
  | none =>
    rw [found] at hp
    exact absurd hp (by simp)
  | some v =>
    rw [found] at hp
    obtain ⟨a, ha, rfl⟩ := lookup_mem found
    exact (h a ha).2.outside p (List.mem_append_left _ hp)

/-- The names of an instance's parameters are plain. -/
abbrev TargetPlain (t : CallTarget) : Prop := ∀ p ∈ t.params, PlainName p.1

private theorem plain_enterTarget {t : CallTarget} (names : TargetPlain t) {hs : List Held}
    (values : ∀ v ∈ hs, v.Plain) {dest : Place} (hd : dest.outsideCopies = true) {resume : Option P} :
    RowPlain (enterTarget mk t hs dest resume) := by
  unfold enterTarget
  refine plain_withPassed names values fun args ha => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    cases kind : t.kind with
    | supplied entry => exact finishCall ha (oneDest hd)
    | host fn writes ends =>
      dsimp only
      repeat' first
        | exact .outside _
        | exact finishHost hd (written_plain ha)
        | exact finishEnd
        | split

theorem plain_targetRow (hs : ScopePlain scope) {t : CallTarget} (names : ∀ p ∈ t.params, PlainName p.1)
    {as : List Tree} (trees : ∀ a ∈ as, a.Clean) {dest : Place} (hd : dest.outsideCopies = true)
    {resume : Option P} : RowPlain (targetRow mk prm src act scope fuel t as dest resume) :=
  plain_withAtoms hs trees fun _ values => plain_enterTarget names values hd

private theorem plain_targetUpdateRow (hs : ScopePlain scope) {u : TargetUpdate} (names : TargetPlain u.target)
    (trees : u.place.Clean ∧ ∀ a ∈ u.rest, a.Clean)
    {resume : Option P} : RowPlain (targetUpdateRow mk prm src act scope fuel u resume) := by
  unfold targetUpdateRow
  exact plain_takeUpdated hs trees.1 fun _ hq _ hv => plain_withAtoms hs trees.2 fun _ values =>
    plain_enterTarget names (consValues hv values) hq.outside

private theorem plain_startTargetRow (hs : ScopePlain scope) {t : CallTarget} (names : TargetPlain t)
    {as : List Tree} (trees : ∀ a ∈ as, a.Clean) {dest : Option Place} (hd : DestPlain dest) {resume : Option P} :
    RowPlain (startTargetRow mk prm src act scope fuel t as dest resume) := by
  unfold startTargetRow
  refine plain_withAtoms hs trees fun _ values => plain_withPassed names values fun args ha => ?_
  repeat' first
    | exact .outside _
    | exact finishStart ha hd
    | split

private theorem plain_tailRow (rd : ReaderNames prm src) (hf : FnNames f) (hs : ScopePlain scope) {pt : SourcePt}
    {as : List Tree} (trees : ∀ a ∈ as, a.Clean) : RowPlain (tailRow mk prm src posInfo pt act scope fuel f as) := by
  unfold tailRow
  refine plain_withAtoms hs trees fun _ values => plain_withPassed (fun p hp => ?_) values fun args ha =>
    finishTail ha (rd.release _ _ _ (pointScope_plain hf _ _).plain)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact (hf.params x hx).plain

/-- The names of the parameters of an instance a call names. -/
private theorem instance_names (rd : ReaderNames prm src) {caller : String} {marked : Option String} {e : Tree}
    {t : CallTarget} {as : List Tree} (h : instanceOf? prm src caller marked e = some (t, as)) : TargetPlain t := by
  obtain ⟨at_, given⟩ := instanceOf?_target h
  exact rd.target _ _ _ given

private theorem bound_names (rd : ReaderNames prm src) {caller : String} {marked : Option String} {o : Option Tree}
    {t : CallTarget} {as : List Tree}
    (h : (o.bind fun c => instanceOf? prm src caller marked (.node "expr" [c])) = some (t, as)) : TargetPlain t := by
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp h
  exact instance_names rd found

private theorem update_names (rd : ReaderNames prm src) {caller : String} {s : Tree} {u : TargetUpdate}
    (h : targetUpdateOf? prm src caller s = some u) : TargetPlain u.target := by
  unfold targetUpdateOf? at h
  split at h
  · rename_i found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact instance_names rd found
    · cases h
  · cases h

theorem plain_callRow (hs : ScopePlain scope) {g : SourceFn} {as : List (String × Tree)} {dests : List Place}
    {resume : Option P} (names : ∀ a ∈ as, PlainName a.1) (trees : ∀ a ∈ as, a.2.Clean) (hd : ∀ p ∈ dests, p.outsideCopies = true) :
    RowPlain (callRow mk prm src act scope fuel g as dests resume) := by
  unfold callRow
  refine plain_withArgs hs names trees fun args ha => ?_
  cases resume with
  | none => exact .outside _
  | some r => exact finishCall (boundArgs_plain ha) hd

private theorem plain_updateRow (hs : ScopePlain scope) {u : UpdateCall} {resume : Option P}
    (names : PlainName u.param ∧ ∀ a ∈ u.rest, PlainName a.1) (trees : u.place.Clean ∧ ∀ a ∈ u.rest, a.2.Clean) :
    RowPlain (updateRow mk prm src act scope fuel u resume) := by
  unfold updateRow
  have enter : ∀ v : Held, v.Plain → ∀ args, ArgsPlain args → ArgsPlain ((u.param, v) :: args) := by
    intro v hv args ha a mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨names.1, hv⟩
    · exact ha a mem
  refine plain_takeUpdated hs trees.1 fun q hq v hv => plain_withArgs hs names.2 trees.2 fun args ha => ?_
  cases resume with
  | none => exact .outside _
  | some r => exact finishCall (boundArgs_plain (enter v hv _ ha)) (oneDest hq.outside)

private theorem plain_apply {op : ObjectOp} {h : Held} {dest : Place} {next : P} (hh : h.Plain)
    (hd : dest.outsideCopies = true) : RowPlain (op.apply h dest next) := by
  cases op with
  | create kind walk =>
    cases h with
    | owned v => exact finishCreate hd
    | ref _ _ => exact .outside _
    | range _ _ _ => exact .outside _
  | share =>
    cases h with
    | owned v => exact .outside _
    | range _ _ _ => exact .outside _
    | ref q ks =>
      simp only [ObjectOp.apply]
      refine .read (ref_place hh).outside fun x _ => ?_
      split
      · exact finishShare hd
      · exact .outside _

private theorem same {rel left : List (Place × (Owned → List ObjId))}
    (h : ∀ e ∈ rel, e.1.outsideCopies = true) (e : rel = left) : ∀ e ∈ left, e.1.outsideCopies = true := e ▸ h

private theorem plain_edge (hf : FnNames f) (rd : ReaderNames prm src) {fromPos : SPos} {ph : Nat}
    {established : List String} {target : Option Arrival} {first : List (Place × (Owned → List ObjId))}
    {own : List String} (est : NamesPlain established) (owes : ∀ e ∈ first, e.1.outsideCopies = true) :
    RowPlain (edge mk prm posInfo f act fromPos ph established target first own) := by
  unfold edge
  split
  · exact .outside _
  · have gone : ∀ q k, NamesPlain (leavingRootsBy posInfo f fromPos ph q k established) :=
      fun _ _ => leaving_plain hf est
    have releases : ∀ pt names, NamesPlain names → ∀ e ∈ first ++ prm.release pt act names,
        e.1.outsideCopies = true :=
      fun _ _ plain e he => (List.mem_append.mp he).elim (owes e) (rd.release _ _ _ plain e)
    dsimp only
    split
    · exact .finish rfl rfl noValues
    · first
        | exact finishExit (releases _ _ (gone _ _))
        | exact finishExit (same (releases _ _ (gone _ _)) (by assumption))

private theorem noNames : NamesPlain [] := fun _ mem => by cases mem

private theorem displaced_plain : PlainName displacedName := plainName_of (by decide +kernel)

/-- The binding a statement's value came through. -/
private theorem taken_plain {caller : String} {s : Tree} {pos : SPos} :
    NamesPlain (takenNames prm src caller s pos) := by
  unfold takenNames
  split
  · split
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact hidden _ _
    · exact noNames
  · exact noNames

private theorem takenIf {c : Prop} [Decidable c] {caller : String} {s : Tree} {pos : SPos} :
    NamesPlain (if c then takenNames prm src caller s pos else []) := by
  split
  · exact taken_plain
  · exact noNames

/-- The bindings a return ends. -/
private theorem return_plain (hf : FnNames f) {caller : String} {s : Tree} {pos : SPos} {ph at_ : Nat} :
    NamesPlain (returnScope posInfo f s pos ph (takenAt prm src caller f.body s pos at_)) := by
  intro x hx
  unfold returnScope at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact takenIf (c := (at_ == 1 || (at_ == 9 && (atomicAround f.body pos).isNone)) = true) x hx
  · exact (pointScope_plain hf pos ph).plain x (List.mem_filter.mp hx).1

private theorem noReleases : ∀ e ∈ ([] : List (Place × (Owned → List ObjId))), e.1.outsideCopies = true :=
  fun _ mem => by cases mem

private theorem oneRelease {p : Place} {walk : Owned → List ObjId} (h : p.outsideCopies = true) :
    ∀ e ∈ [(p, walk)], e.1.outsideCopies = true := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact h

/-- The bindings a call statement's results are received in. -/
private theorem resultNames {n : Nat} {pos : SPos} :
    NamesPlain ((List.range n).map fun i => hiddenName s!"result{i}" pos) := by
  intro x hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  exact hidden _ _

private theorem resultDests {n : Nat} {pos : SPos} :
    ∀ p ∈ (List.range n).map fun i => Place.binding act (hiddenName s!"result{i}" pos), p.outsideCopies = true := by
  intro p hp
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  exact binding_plain (hidden _ _)

private theorem namedReleases {names : List String} {walks : List (Owned → List ObjId)} (h : NamesPlain names) :
    ∀ e ∈ (names.map (Place.binding act)).zip walks, e.1.outsideCopies = true := by
  intro e he
  obtain ⟨p, w⟩ := e
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.of_mem_zip he).1
  exact binding_plain (h x hx)

/-- The places a return keeps its values in. -/
private theorem keptPlace {n : Nat} {pos : SPos} {p : Place}
    (h : p ∈ (List.range n).map fun i => Place.binding act (hiddenName s!"ret{i}" pos)) : p.outsideCopies = true := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  exact binding_plain (hidden _ _)

/-- A binding the construct table makes for itself keeps no displaced value. -/
private theorem hidden_kept {x : String} {pos : SPos} : ¬ (Place.binding act (hiddenName x pos)).Displaced := by
  refine kept_of_start (w := "#") (List.IsPrefix.trans ?_ (binder_starts _ pos)) (by decide +kernel)
  rw [String.toList_append]
  exact List.prefix_append _ _

private theorem keptApart {n : Nat} {pos : SPos} {p : Place}
    (h : p ∈ (List.range n).map fun i => Place.binding act (hiddenName s!"ret{i}" pos)) : ¬ p.Displaced := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  exact hidden_kept

private theorem keptWrites {n : Nat} {pos : SPos} {hs : List Held} (h : ∀ v ∈ hs, v.Plain) :
    ∀ w ∈ ((List.range n).map fun i => Place.binding act (hiddenName s!"ret{i}" pos)).zip hs,
      (w.1.outsideCopies = true ∧ ¬ w.1.Displaced) ∧ w.2.Plain := by
  intro w hw
  obtain ⟨p, v⟩ := w
  obtain ⟨left, right⟩ := List.of_mem_zip hw
  exact ⟨⟨keptPlace left, keptApart left⟩, h v right⟩

private theorem keptTaken {n : Nat} {pos : SPos} {copies : Nat → Option Bool} :
    ∀ e ∈ (((List.range n).map fun i => Place.binding act (hiddenName s!"ret{i}" pos)).zip (List.range n)).map
      (fun (p, i) => (p, copies i)), e.1.outsideCopies = true := by
  intro e he
  obtain ⟨⟨p, i⟩, mem, rfl⟩ := List.mem_map.mp he
  exact keptPlace (List.of_mem_zip mem).1

/-- The slots a result list's values are taken from. -/
private theorem listTaken {n : Nat} {copies : Nat → Option Bool} :
    ∀ e ∈ (List.range n).map fun i => (listSlot act i, copies i), e.1.outsideCopies = true := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  exact listSlot_plain

/-- The bindings the parts of a packed result go to. -/
private theorem packedWrites {dests : List Place} (h : ∀ p ∈ dests, p.Open) {vs : List Owned} :
    ∀ w ∈ dests.zip (vs.map Held.owned), (w.1.outsideCopies = true ∧ ¬ w.1.Displaced) ∧ w.2.Plain := by
  intro w hw
  obtain ⟨p, v⟩ := w
  obtain ⟨left, right⟩ := List.of_mem_zip hw
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp right
  exact ⟨⟨(h p left).outside, (h p left).kept⟩, owned_plain o⟩

/-- A write at a place that is no temporary, whatever is written before it. -/
private theorem target_of {p q : Place} {v : Held} {n : Row P} (h : q.Open) :
    p.Displaced → (Row.write q v n).TargetOpen := fun _ => h

/-- A write that keeps no displaced value, whatever comes after it. -/
private theorem apart_of {p : Place} {n : Row P} (h : ¬ p.Displaced) : p.Displaced → n.TargetOpen :=
  fun is => absurd is h

/-- A write at a place that is no temporary. -/
private theorem write_open {p : Place} {v : Held} {n : Row P} (h : p.Open) (value : v.Plain) (next : RowPlain n) :
    RowPlain (.write p v n) := .write h.outside value (apart_of h.kept) next

/-- No scrutinee is matched through a reference. -/
private theorem nowhere : ∀ q, (none : Option KeyedPlace) = some q → q.borrowed.Plain := fun _ e => by cases e

/-- One matched through a reference is no temporary. -/
private theorem selected {p : KeyedPlace} (h : p.borrowed.Plain) : ∀ q, some p = some q → q.borrowed.Plain := fun _ e => by
  cases e
  exact h

/-- The bindings an arm writes. -/
private theorem armWrites {s : Tree} (h : s.Clean) {arms : List Tree} (ha : arms = armsOf s) {k : Nat} {v : Owned}
    {blk : SPos} {through : Option KeyedPlace} (ht : ∀ q, through = some q → q.borrowed.Plain) :
    ∀ w ∈ (match arms[k]?, (arms[k]?.bind fun a => firstLeaf? a.kids) with
      | some a, some _ =>
        match prm.arm src a with
        | some (_, fields) =>
          (armBinders a).filterMap fun (fld, b) =>
            (fields.findIdx? (· == fld)).bind fun i =>
              ((partsOf v)[i]?.bind id).map fun pv =>
                (Place.binding act (binderName b blk), match through with
                  | some q => (q.below [i]).borrowed
                  | none => Held.owned pv)
        | _ => []
      | _, _ => [] : List (Place × Held)), (w.1.outsideCopies = true ∧ ¬ w.1.Displaced) ∧ w.2.Plain := by
  subst ha
  intro w hw
  cases arm : (armsOf s)[k]? with
  | none =>
    rw [arm] at hw
    exact absurd hw (by simp)
  | some a =>
    have names := SourceNames.armBinders (SourceNames.armsOf h a (List.mem_of_getElem? arm))
    rw [arm] at hw
    dsimp only [Option.bind_some] at hw
    cases lead : firstLeaf? a.kids with
    | none =>
      rw [lead] at hw
      exact absurd hw (by simp)
    | some t =>
      rw [lead] at hw
      dsimp only at hw
      split at hw
      · obtain ⟨⟨fld, b⟩, hb, e⟩ := List.mem_filterMap.mp hw
        obtain ⟨i, _, e⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨pv, _, rfl⟩ := Option.map_eq_some_iff.mp e
        have named : (Place.binding act (binderName b blk)).Open := binding_open (binder_open (names (fld, b) hb) _)
        refine ⟨⟨named.outside, named.kept⟩, ?_⟩
        cases through with
        | none => exact owned_plain pv
        | some q =>
          exact keyed_plain (Place.open_of_root (p := q.place) rfl (ref_place (ht q rfl))) (keys_plain (ht q rfl))
      · cases hw

/-- The bindings a call's results go to, one each. -/
private theorem listBindings {s : Tree} (h : s.Clean) {pos : SPos} :
    ∀ p ∈ (bindsAfter s).map fun x => Place.binding act (binderName x pos), p.Open := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact binding_open (binder_open (SourceNames.bindsAfter h x hx) _)

private theorem listDests {s : Tree} (h : s.Clean) {pos : SPos} :
    ∀ p ∈ (bindsAfter s).map fun x => Place.binding act (binderName x pos), p.outsideCopies = true :=
  fun p hp => (listBindings h p hp).outside

/-- The bindings a destructuring writes. -/
private theorem partWrites {s : Tree} (h : s.Clean) {pos : SPos} {v : Owned} {fields : List String} :
    ∀ w ∈ ((match s.kids.find? (·.prod == "fieldbind_list") with
        | some fl => (fl.kids.filter (·.prod == "fieldbind")).filterMap fun fb =>
            match fb.kids with
            | [.leaf fld, _, .leaf b] => some (fld.text, b.text)
            | _ => none
        | none => [] : List (String × String)).filterMap fun (fld, b) =>
          (fields.findIdx? (· == fld)).bind fun i =>
            ((partsOf v)[i]?.bind id).map fun pv => (Place.binding act (binderName b pos), Held.owned pv)),
      (w.1.outsideCopies = true ∧ ¬ w.1.Displaced) ∧ w.2.Plain := by
  intro w hw
  obtain ⟨⟨fld, b⟩, hb, e⟩ := List.mem_filterMap.mp hw
  obtain ⟨i, _, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨pv, _, rfl⟩ := Option.map_eq_some_iff.mp e
  suffices named : OpenName b by
    have named : (Place.binding act (binderName b pos)).Open := binding_open (binder_open named _)
    exact ⟨⟨named.outside, named.kept⟩, owned_plain pv⟩
  split at hb
  · rename_i fl at_
    obtain ⟨fb, hfb, e⟩ := List.mem_filterMap.mp hb
    have fc := kid (found h at_) (List.mem_filter.mp hfb).1
    try dsimp only at e
    split at e
    · rename_i eq
      cases e
      exact leaf (kid fc (by rw [eq]; simp))
    · cases e
  · cases hb

private theorem foundOf {n k : Tree} {q : Tree → Bool} (e : n.kids.find? q = some k) (h : n.Clean) : k.Clean :=
  found h e

private theorem firstOf {n k : Tree} {r : List Tree} (e : n.kids = k :: r) (h : n.Clean) : k.Clean := first h e

private theorem filteredOf {n k : Tree} {q : Tree → Bool} {r : List Tree} (e : n.kids.filter q = k :: r)
    (h : n.Clean) : k.Clean := filtered h e

private theorem valueOf {s v : Tree} (e : valueForm? s = some v) (h : s.Clean) : v.Clean := value h e

/-- What an atomic statement writes: a reference to a state in each of its
bindings. -/
private theorem stateWrites {s : Tree} (h : s.Clean) {act : ActId} {pos : SPos} {os : List ObjId} :
    ∀ w ∈ ((Kernel.atomicTargets s).zip os).map fun t =>
        (Place.binding act (binderName t.1.1 pos), Held.ref ⟨.state t.2, []⟩),
      (w.1.outsideCopies = true ∧ ¬ w.1.Displaced) ∧ w.2.Plain := by
  intro w hw
  obtain ⟨⟨t, o⟩, ht, rfl⟩ := List.mem_map.mp hw
  have named : (Place.binding act (binderName t.1 pos)).Open :=
    binding_open (binder_open (SourceNames.atomicTargets h t (List.of_mem_zip ht).1) _)
  exact ⟨⟨named.outside, named.kept⟩, ref_plain state_open⟩

private theorem spawnedOf {s : Tree} {x : String} {ck : List Tree} (e : spawnBinding? s = some (x, ck))
    (h : s.Clean) : OpenName x := spawned h e

/-! The side conditions of the walk below. A name the table makes for itself
is a string built from a position, so comparing two of them by unfolding is
costly: each condition is first tried without unfolding. -/

private theorem headOf {n k : Tree} (e : n.kids.head? = some k) (h : n.Clean) : k.Clean :=
  kid h (List.mem_of_mem_head? (Option.mem_def.mpr e))

private theorem listedOf {n e : Tree} {q : Tree → Bool} (one : n.kids.filter q = [e]) (h : n.Clean) : e.Clean :=
  filtered h one

/-- The one argument of an object's creation or share. -/
private theorem objectOne {e a : Tree} {op : ObjectOp} (eq : objectOf prm src e = some (op, [a])) (h : e.Clean) :
    a.Clean := objectTrees eq h a List.mem_cons_self

/-- The two endpoints of a counted loop. -/
private theorem endpointOf {n b lo hi : Tree} {q r : Tree → Bool} (at_ : n.kids.find? q = some b)
    (two : b.kids.filter r = [lo, hi]) (h : n.Clean) : lo.Clean ∧ hi.Clean := by
  have inside : ∀ t ∈ [lo, hi], t.Clean := fun t ht => by
    rw [← two] at ht
    exact kid (foundOf at_ h) (List.mem_filter.mp ht).1
  exact ⟨inside lo (by simp), inside hi (by simp)⟩

/-- Try a tactic without unfolding, then with it. -/
local macro "lightly " t:tactic : tactic => `(tactic| first | with_reducible $t:tactic | $t:tactic)

/-- Close that a tree a statement's row reads is clean. -/
local macro "tree_clean" : tactic => `(tactic|
  lightly first
    | assumption
    | exact single (firstOf (by assumption) (by assumption))
    | exact single (foundOf (by assumption) (by assumption))
    | exact foundOf (by assumption) (by assumption)
    | exact foundOf (by assumption) (foundOf (by assumption) (by assumption))
    | exact foundOf (by assumption) (valueOf (by assumption) (by assumption))
    | exact filteredOf (by assumption) (by assumption)
    | exact objectOne (by assumption) (by assumption)
    | exact objectOne (by assumption) (single (firstOf (by assumption) (by assumption)))
    | exact objectOne (by assumption) (foundOf (by assumption) (by assumption))
    | exact objectOne (by assumption) (foundOf (by assumption) (foundOf (by assumption) (by assumption)))
    | exact objectOne (by assumption) (foundOf (by assumption) (valueOf (by assumption) (by assumption)))
    | exact objectOne (by assumption) (listedOf (by assumption) (by assumption))
    | exact listedOf (by assumption) (by assumption)
    | exact scrutineePart (foundOf (by assumption) (by assumption)) (by assumption)
    | exact scrutineePart (foundOf (by assumption) (valueOf (by assumption) (by assumption))) (by assumption)
    | exact dispatched (foundOf (by assumption) (by assumption))
    | exact dispatched (foundOf (by assumption) (valueOf (by assumption) (by assumption)))
    | exact (endpointOf (by assumption) (by assumption) (by assumption)).1
    | exact (endpointOf (by assumption) (by assumption) (by assumption)).2)

/-- Close that the trees a statement's row reads are clean. -/
local macro "trees_clean" : tactic => `(tactic|
  lightly first
    | exact callTrees (by assumption) (by tree_clean)
    | exact spawnTrees (by assumption) (by tree_clean)
    | exact instanceTrees (by assumption) (by tree_clean)
    | exact boundTrees (by assumption) fun _ at_ => foundOf at_ (by assumption)
    | exact boundTrees (by assumption) fun _ at_ => headOf at_ (by assumption)
    | exact tailTrees (by assumption) (listedOf (by assumption) (by assumption))
    | exact fun _ mem => kid (by assumption) (List.mem_filter.mp mem).1
    | exact targetPlaces (by assumption))

/-- Close that a name a statement's row writes is no copy's and no temporary's. -/
local macro "name_plain" : tactic => `(tactic|
  first
    | (lightly first
        | exact letName (by assumption)
        | exact SourceNames.binder (by assumption) _
        | exact enclosingInit_plain (by assumption) (by assumption))
    | (rename_i h
       repeat' split at h
       all_goals first
         | (cases h; done)
         | (cases h
            exact spawnedOf (by assumption) (by assumption))))

/-- Close that a place a statement's row names is no copy. -/
local macro "place_plain" : tactic => `(tactic|
  first
    | with_reducible assumption
    | with_reducible exact Place.Open.outside (by assumption)
    | with_reducible exact binding_plain (hidden _ _)
    | with_reducible exact binding_plain displaced_plain
    | exact binding_plain (binder_plain (OpenName.plain (by name_plain)) _)
    | exact binding_plain (hidden _ _)
    | assumption)

/-- Close that the parameters of an instance a statement calls have plain
names. -/
local macro "target_plain" rd:term : tactic => `(tactic|
  first
    | exact instance_names $rd (by assumption)
    | exact bound_names $rd (by assumption))

/-- Close that a started call's destination is no copy. -/
local macro "dest_plain" : tactic => `(tactic|
  first
    | exact destNone
    | exact destSome (by place_plain))

/-- Close that a call's destinations are no copies. -/
local macro "dests_plain" : tactic => `(tactic|
  first
    | with_reducible exact noDests
    | with_reducible exact resultDests
    | with_reducible exact listDests (by assumption)
    | exact oneDest (by place_plain)
    | exact resultDests
    | exact listDests (by assumption))

/-- Close that the bindings an edge establishes have plain names. -/
local macro "names_plain" : tactic => `(tactic|
  lightly first
    | exact noNames
    | exact taken_plain
    | exact takenIf
    | exact resultNames)

/-- Close that the releases a statement owes are of no copy. -/
local macro "owed_plain" : tactic => `(tactic|
  first
    | with_reducible exact noReleases
    | with_reducible exact namedReleases resultNames
    | exact oneRelease (by place_plain)
    | exact namedReleases resultNames)

/-- Close that a value a statement's row writes selects no copy and no
temporary. -/
local macro "value_plain" : tactic => `(tactic|
  lightly first
    | assumption
    | exact owned_plain _
    | exact ref_plain state_open)

/-- Close that a statement's row keeps a displaced value only before a write at a
place that is no temporary. -/
local macro "target_open" : tactic => `(tactic|
  first
    | with_reducible exact apart_of (Place.Open.kept (by assumption))
    | with_reducible exact apart_of hidden_kept
    | with_reducible exact target_of (by assumption)
    | exact target_of (binding_open (binder_open (by name_plain) _)))

set_option maxHeartbeats 16000000 in
private theorem stmtRow_plain (rd : ReaderNames prm src) (hf : FnNames f) {pt : SourcePt} {pi : PosInfo}
    (hc : pi.stmt.Clean) (hs : ScopePlain pi.scope) :
    RowPlain (stmtRow mk prm src posInfo pt act f pi) := by
  have fns : Fns src := rd.source
  simp only [stmtRow, routeReturn]
  refine plain_ite (plain_edge hf rd taken_plain noReleases) ?_
  -- Each alternative first matches the row's head without unfolding, so that
  -- one that does not apply fails at once.
  repeat' first
    | with_reducible exact .outside _
    | (with_reducible refine finishing ?_
       first
         | with_reducible exact finishRet
         | with_reducible exact finishExit (rd.release _ _ _ (return_plain hf))
         | with_reducible exact finishExit noReleases
         | exact finishJoinOne (by place_plain)
         | exact finishStart (by lightly assumption) (by dest_plain)
         | exact finishExit (oneRelease (by place_plain))
         | exact finishExit (rd.release _ _ _ (return_plain hf))
         | exact finishBegin rfl
         | exact .finish rfl rfl noValues
         | dsimp only
         | split)
    | (with_reducible refine plain_edge hf rd ?_ ?_
       · names_plain
       · owed_plain)
    | (with_reducible refine plain_callRow hs ?_ ?_ ?_
       · exact call fns (by lightly assumption) (by tree_clean)
       · trees_clean
       · dests_plain)
    | (with_reducible refine plain_updateRow hs ?_ ?_
       · exact update fns hc (by lightly assumption)
       · exact updateTrees hc (by lightly assumption))
    | (with_reducible refine plain_tailRow rd hf hs ?_
       trees_clean)
    | (with_reducible refine plain_targetRow hs ?_ ?_ ?_
       · target_plain rd
       · trees_clean
       · place_plain)
    | (with_reducible refine plain_startTargetRow hs ?_ ?_ ?_
       · target_plain rd
       · trees_clean
       · dest_plain)
    | (with_reducible refine plain_targetUpdateRow hs ?_ ?_
       · exact update_names rd (by assumption)
       · exact targetUpdateTrees hc (by assumption))
    | (with_reducible refine plain_apply ?_ ?_
       · lightly assumption
       · place_plain)
    | (with_reducible refine plain_propagate ?_ ?_ _ <;> intros)
    | (with_reducible refine plain_writeAll ?_ ?_
       · first
           | with_reducible exact keptWrites (by assumption)
           | with_reducible exact keptWrites (consValues (by value_plain) noValues)
           | exact armWrites hc rfl (through := none) nowhere
           | exact armWrites hc rfl (through := some _) (selected (by lightly assumption))
           | exact stateWrites hc
           | exact partWrites hc
           | exact packedWrites (listBindings hc))
    | (with_reducible refine write_open (binding_open (binder_open ?_ _)) ?_ ?_
       · name_plain
       · value_plain)
    | (with_reducible refine .write ?_ ?_ ?_ ?_
       · place_plain
       · value_plain
       · target_open)
    | (with_reducible refine plain_takeHeld ?_ ?_
       · first
           | exact keptTaken
           | exact listTaken
       intro _ _)
    | (with_reducible refine plain_takeOne ?_ ?_
       · place_plain
       intro _ _)
    | (with_reducible refine .consume ?_ ?_
       · place_plain
       intro _ _)
    | (with_reducible refine .read ?_ ?_
       · place_plain
       intro _ _)
    | (with_reducible refine plain_withArgs hs ?_ ?_ ?_
       · exact spawn fns (by lightly assumption) (by tree_clean)
       · trees_clean
       intro _ _)
    | (with_reducible refine plain_withHandles hs ?_ ?_
       · trees_clean
       intro _)
    | (with_reducible refine plain_withPlace hs ?_ ?_
       · tree_clean
       intro _ _ _)
    | (with_reducible refine plain_withAtom hs ?_ ?_
       · tree_clean
       intro _ _)
    | (with_reducible refine plain_withExpr hs ?_ ?_
       · tree_clean
       intro _ _)
    | (with_reducible refine plain_withExprs hs ?_ ?_
       · trees_clean
       intro _ _)
    | dsimp only
    | split

private theorem holdRow_plain (rd : ReaderNames prm src) {pt : SourcePt} {pi : PosInfo} {m : PartMove}
    (hs : ScopePlain pi.scope) (names : ∀ a ∈ m.held, HoldName a.1) (trees : ∀ a ∈ m.held, a.2.Clean)
    (ended : NamesPlain m.ended) (second : Nat) :
    RowPlain (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · rename_i rest left
    have places := rd.remaining _ _ _ _ ended left
    revert names trees
    generalize m.held = held
    intro names trees
    induction held with
    | nil =>
      simp only [holdAll]
      exact finishExit places
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact plain_withAtom hs (trees (x, a) List.mem_cons_self) fun v hv =>
        .write (binding_plain (binder_plain (names (x, a) List.mem_cons_self).plain _)) hv
          (fun is => absurd is (names (x, a) List.mem_cons_self).kept)
          (ih (fun e he => names e (List.mem_cons_of_mem _ he)) fun e he => trees e (List.mem_cons_of_mem _ he))

theorem listStage_clean {s : Tree} {ph i : Nat} {es : List Tree} {second : Bool} (h : s.Clean)
    {caller : String} (e : listStage? prm src caller s ph = some (es, i, second)) : ∀ x ∈ es, x.Clean := by
  unfold listStage? at e
  dsimp only at e
  repeat' split at e
  all_goals first
    | (cases e; done)
    | (cases e
       intro x hx
       exact kid h (List.mem_filter.mp hx).1)

/-- The expression a part move leaves of one of a result list. -/
private theorem movedList {s e : Tree} (h : s.Clean) (he : e.Clean) : ((rowExprs s).headD e).Clean := by
  cases eq : rowExprs s with
  | nil => exact he
  | cons x xs => exact rowExprs_clean h x (by rw [eq]; exact List.mem_cons_self)

set_option maxHeartbeats 1000000 in
private theorem listRow_plain (rd : ReaderNames prm src) {pt : SourcePt} {pi : PosInfo} {es : List Tree}
    {i : Nat} {second : Bool} (hs : ScopePlain pi.scope) (clean : ∀ x ∈ es, x.Clean) :
    RowPlain (listRow mk prm src pt act pi es i second) := by
  unfold listRow
  split
  · exact .outside _
  · rename_i e found
    cases moves : partMove? pi.scope (.node "return_stmt" [e]) with
    | none =>
      have ce := clean e (List.mem_of_getElem? found)
      dsimp only
      repeat' first
        | exact .outside _
        | (with_reducible refine plain_callRow hs ?_ ?_ (oneDest listSlot_plain)
           · exact call rd.source (by assumption) ce
           · exact callTrees (by assumption) ce)
        | (with_reducible refine plain_targetRow hs ?_ ?_ listSlot_plain
           · exact instance_names rd (by assumption)
           · exact instanceTrees (by assumption) ce)
        | exact plain_apply (by assumption) listSlot_plain
        | exact .write listSlot_plain (by assumption) (fun _ => True.intro) (.finish rfl rfl noValues)
        | (refine plain_withAtom hs (objectOne (by assumption) ce) ?_; intro _ _)
        | (refine plain_withExpr hs ce ?_; intro _ _)
        | split
    | some m =>
      obtain ⟨moved, held, trees, ended⟩ := partMove_plain hs (single (clean e (List.mem_of_getElem? found))) moves
      have ce := movedList moved (clean e (List.mem_of_getElem? found))
      have inner := (heldNames held pt.pos).append hs
      dsimp only
      repeat' first
        | exact .outside _
        | (with_reducible refine plain_callRow inner ?_ ?_ (oneDest listSlot_plain)
           · exact call rd.source (by assumption) ce
           · exact callTrees (by assumption) ce)
        | (with_reducible refine plain_targetRow inner ?_ ?_ listSlot_plain
           · exact instance_names rd (by assumption)
           · exact instanceTrees (by assumption) ce)
        | exact holdRow_plain rd hs held trees ended _
        | exact plain_apply (by assumption) listSlot_plain
        | exact .write listSlot_plain (by assumption) (fun _ => True.intro) (.finish rfl rfl noValues)
        | (refine plain_withAtom inner (objectOne (by assumption) ce) ?_; intro _ _)
        | (refine plain_withExpr inner ce ?_; intro _ _)
        | split

/-- Each row at a point of the source is plain. -/
theorem sourceRowWith_plain (rd : ReaderNames prm src) (pt : SourcePt) (act : ActId) :
    RowPlain (sourceRowWith mk prm src posInfo pt act) := by
  cases caller : pt.caller with
  | some a =>
    simp only [sourceRowWith, caller]
    exact .outside _
  | none =>
    cases fn : src.fn? pt.fn with
    | none =>
      simp only [sourceRowWith, caller, fn]
      exact .outside _
    | some f =>
      have hf := fnOf rd.source fn
      cases info : posInfo f pt.pos with
      | none =>
        simp only [sourceRowWith, caller, fn, info]
        exact .outside _
      | some pi =>
        have hp := posInfo_plain hf info
        cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
        | some listed =>
          obtain ⟨es, i, second⟩ := listed
          simp only [sourceRowWith, caller, fn, info, stage]
          exact listRow_plain rd hp.scope.plain (listStage_clean hp.stmt stage)
        | none =>
        cases moves : partMove? pi.scope pi.stmt with
        | none =>
          simp only [sourceRowWith, caller, fn, info, stage, moves]
          exact stmtRow_plain rd hf hp.stmt hp.scope.plain
        | some m =>
          obtain ⟨clean, held, trees, ended⟩ := partMove_plain hp.scope.plain hp.stmt moves
          by_cases start : pt.phase = 0
          · simp only [sourceRowWith, caller, fn, info, stage, moves, ite_eq_left start]
            exact holdRow_plain rd hp.scope.plain held trees ended _
          · have row := stmtRow_plain (mk := mk) (act := act) rd hf
              (pt := { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase })
              (pi := { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope }) clean
              ((heldNames held pt.pos).append hp.scope.plain)
            simp only [sourceRowWith, caller, fn, info, stage, moves, ite_eq_right start]
            simpa only [caller] using row

end Rows

/-! ## The rows of a code with sites -/

theorem mapM_ok_mem {A B E : Type} {f : A → Except E B} :
    ∀ {l : List A} {ys : List B}, l.mapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ l, f x = .ok y
  | [], ys, h => by
    rw [List.mapM_nil] at h
    have h : (.ok [] : Except E (List B)) = .ok ys := h
    cases h
    intro y hy
    cases hy
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases one : f a with
    | error e =>
      rw [one] at h
      have h : (.error e : Except E (List B)) = .ok ys := h
      cases h
    | ok y =>
      cases more : l.mapM f with
      | error e =>
        rw [one, more] at h
        have h : (.error e : Except E (List B)) = .ok ys := h
        cases h
      | ok zs =>
        rw [one, more] at h
        have h : (.ok (y :: zs) : Except E (List B)) = .ok ys := h
        cases h
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨a, List.mem_cons_self, one⟩
        · obtain ⟨x, hx, eq⟩ := mapM_ok_mem more z hz
          exact ⟨x, List.mem_cons_of_mem _ hx, eq⟩

private theorem memberArgs {pi : PosInfo} (hs : ScopeOf OpenName pi.scope) (caller : ActId) :
    ArgsPlain (memberBindings caller pi) := by
  intro a ha
  unfold memberBindings at ha
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
  refine ⟨plainName_append (by decide +kernel) (by decide +kernel) n, ref_plain (binding_open ?_)⟩
  obtain ⟨t, _, e⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hn)
  try dsimp only at e
  split at e
  · exact hs.lookup e
  · cases e

private theorem finishOverlap {ms : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (h : ∀ e ∈ ms, ArgsPlain e.2) (hc : ∀ x ∈ cells, x.cell.outsideCopies = true) :
    RowPlain (.finish (.overlap ms cells next)) := by
  have values : ∀ v ∈ ms.flatMap fun e => e.2.map (·.2), v.Plain := by
    intro v hv
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hv
    exact argValues (h e he) v hv
  refine .finish ?_ rfl values
  simp only [Control.outsideCopies, Control.places, Control.passes, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun p hp => ?_, List.all_eq_true.mpr fun e he => argNames (h e he)⟩
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact hc x hx
  obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp hp
  exact (values v hv).outside p hp

variable {prm : RowParams} {src : Source}

/-- A member's private references name plain bindings. -/
private theorem inputs_plain {w : MemberAt} (names : ∀ x ∈ w.outer, OpenName x.1) : ArgsPlain w.inputs := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact ⟨plainName_append (by decide +kernel) (by decide +kernel) x.1, ref_plain (binding_open (names x hx))⟩

private theorem outerNames_plain {inside : Option MemberAt} {act : ActId} {names : List String}
    (h : NamesOf OpenName names) : ∀ x ∈ outerNames inside act names, OpenName x.1 := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
  exact h n hn

/-- A launch keeps exactly the list obtained by excluding copies alone. -/
def RefsAgree (pt : SourcePt) : Prop :=
  pt.refs = match pt.caller with
    | some (.launch _ refs _) => refs.filter fun x =>
        x.2.targets.isSome && !x.1.startsWith copyPrefix && x.2.places.all Place.outsideCopies
    | _ => []

theorem launch_refs_agree (pt : SourcePt) (range : Option (Int × Int)) (inside : Option MemberAt)
    {refs : List (String × Held)} (plain : ∀ x ∈ refs, x.2.Plain) :
    RefsAgree { pt with caller := some (.launch range refs inside) } := by
  simp only [RefsAgree, SourcePt.refs]
  refine List.filter_congr fun x hx => ?_
  have openAll : x.2.places.all Place.isOpen = true :=
    List.all_eq_true.mpr fun p hp => Place.isOpen_iff.mpr (plain x hx p hp)
  rw [openAll, List.all_eq_true.mpr (plain x hx).outside]

/-- Each successful read takes its value from the same plain store, even
when the strand redirects the place. The continuation receives those values
in order, with repetitions preserved. -/
theorem readRefs_agree {r : StrandReach} {s t : Store} {before after : List RowEvent}
    {home : String → ActId} {names : List String} {seen : List (String × Held)}
    {next : List (String × Held) → SourcePt} {dest : SourcePt}
    (plain : StorePlain s) (prior : ∀ x ∈ seen, x.2.Plain)
    (finish : ∀ refs, (∀ x ∈ refs, x.2.Plain) → RefsAgree (next refs))
    (ran : execRow r (readRefs home names seen fun refs => .finish (.goto (next refs))) s before =
      .ok t after (.goto dest)) : RefsAgree dest := by
  induction names generalizing seen before with
  | nil =>
    simp only [readRefs, execRow] at ran
    cases ran
    exact finish seen prior
  | cons n names ih =>
    simp only [readRefs, execRow] at ran
    split at ran
    · rename_i h _ got
      refine ih (seen := seen ++ [(n, h)]) ?_ ran
      intro x hx
      rcases List.mem_append.mp hx with old | new
      · exact prior x old
      · obtain rfl := List.mem_singleton.mp new
        exact plain.get got
    · cases ran

/-- In a run of adjacent statements the preparatory row reads the names
from their homes, including homes in an enclosing member. -/
theorem siteRow_refs_agree {site : SourceSite} {pt dest : SourcePt} {act : ActId}
    {f : SourceFn} {r : StrandReach} {s t : Store} {before after : List RowEvent}
    (fn : src.fn? site.fn = some f) (form : site.form = .run) (prepare : site.ready f pt = false)
    (plain : StorePlain s)
    (ran : execRow r (siteRow prm src site pt act) s before = .ok t after (.goto dest)) :
    RefsAgree dest := by
  simp only [siteRow, fn, form, prepare, Bool.false_eq_true, ↓reduceIte] at ran
  refine readRefs_agree plain ?_ ?_ ran
  · intro x hx; cases hx
  · exact fun _ h => launch_refs_agree pt none pt.inside h

/-- A counted loop first reads its two bounds. Only a nonempty iteration
range launches members. An empty range passes no references. -/
theorem loopHeader_refs_agree {pt dest : SourcePt} {act : ActId} {f : SourceFn}
    {r : StrandReach} {s t : Store} {before after : List RowEvent}
    (caller : pt.caller = none) (plain : StorePlain s)
    (ran : execRow r (loopHeaderRow f pt act) s before = .ok t after (.goto dest)) :
    RefsAgree dest := by
  unfold loopHeaderRow at ran
  split at ran
  · cases ran
  · simp only [execRow] at ran
    split at ran
    · split at ran
      · split at ran
        · split at ran
          · refine readRefs_agree plain ?_ ?_ ran
            · intro x hx; cases hx
            · exact fun _ h => launch_refs_agree { pt with phase := loopLaunchPhase } _ none h
          · cases ran
            simp [RefsAgree, SourcePt.refs, caller]
        · cases ran
      · cases ran
    · cases ran

/-- The references a launching point holds name no copy or temporary. -/
private theorem refs_plain (pt : SourcePt) : ArgsPlain pt.refs := by
  intro x hx
  unfold SourcePt.refs at hx
  split at hx
  · have ok := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    exact ⟨ok.1.2, fun p hp => Place.isOpen_iff.mp (List.all_eq_true.mp ok.2 p hp)⟩
  · cases hx

private theorem args_append {as bs : List (String × Held)} (h : ArgsPlain as) (h' : ArgsPlain bs) :
    ArgsPlain (as ++ bs) := fun a ha => (List.mem_append.mp ha).elim (h a) (h' a)

/-- The reference variables a site reads before it launches have open names. -/
theorem usedRefs_open {f : SourceFn} (hf : FnNames f) (ps : List SPos) : NamesOf OpenName (usedRefs f ps) := by
  intro n hn
  cases ps with
  | nil => cases hn
  | cons p ps =>
    obtain ⟨e, mem, rfl⟩ := usedRefs_in_scope hn
    exact SourceNames.scopeAt hf p e mem

theorem usedRefs_plain {f : SourceFn} (hf : FnNames f) (ps : List SPos) : NamesPlain (usedRefs f ps) :=
  (usedRefs_open hf ps).plain

/-- The launch filter keeps the entire pre-read list. The lookup is at
the binding's physical home. No dereference or target validity is needed. -/
theorem savedRefs {f : SourceFn} {ps : List SPos} {bounds : Option (Int × Int)} {pt : SourcePt} {inside : Option MemberAt}
    {store : Store} {home : String → ActId} {refs : List (String × Held)}
    (fnNames : FnNames f) (names : refs.map Prod.fst = usedRefs f ps)
    (plain : StorePlain store)
    (saved : ∀ z ∈ refs, store.root? (.binding (home z.1) z.1) = some z.2)
    (typed : ∀ z ∈ refs, z.2.targets.isSome = true) :
    ({ pt with caller := some (.launch bounds refs inside) } : SourcePt).refs = refs := by
  simp only [SourcePt.refs]
  apply List.filter_eq_self.mpr
  intro z hz
  have listed : z.1 ∈ usedRefs f ps := names ▸ List.mem_map_of_mem (f := Prod.fst) hz
  have ordinary : z.1.startsWith copyPrefix = false := usedRefs_plain fnNames _ _ listed
  have open_ := plain _ _ (saved z hz)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨typed z hz, by rw [ordinary]; rfl⟩,
    List.all_eq_true.mpr fun p hp => Place.isOpen_iff.mpr (open_ p hp)⟩

theorem preparedRefs {f : SourceFn} {site : SourceSite} {pt : SourcePt} {inside : Option MemberAt}
    {store : Store} {home : String → ActId} {refs : List (String × Held)}
    (fnNames : FnNames f) (names : refs.map Prod.fst = usedRefs f site.positions)
    (plain : StorePlain store)
    (saved : ∀ z ∈ refs, store.root? (.binding (home z.1) z.1) = some z.2)
    (typed : ∀ z ∈ refs, z.2.targets.isSome = true) :
    ({ pt with caller := some (.launch none refs inside) } : SourcePt).refs = refs :=
  savedRefs (pt := pt) (inside := inside) (bounds := none) (ps := site.positions)
    (home := home) fnNames names plain saved typed

/-- A direct call's private operand names precede every saved reference,
even when that call itself only uses some of them. -/
theorem directCallInputs {site : SourceSite} {f : SourceFn} {act : ActId} {p : SPos} {pi : PosInfo}
    {refs : List (String × Held)} {entry : SourcePt × List (String × Held)}
    (atPos : posInfo f p = some pi) (call : callStatement prm src pi.stmt = true)
    (made : siteMember prm src site f none act refs p = .ok entry) :
    entry = (site.entry act p, memberBindings act pi ++ refs) := by
  unfold siteMember at made
  rw [atPos] at made
  cases move : partMove? pi.scope pi.stmt with
  | some _ => simp [move] at made
  | none =>
    cases leads : site.leadsOn f p with
    | false => simp [move, leads] at made
    | true => simpa [move, leads, call] using made.symm

private theorem readRefs_plain (home : String → ActId) {k : List (String × Held) → Row SourcePt}
    (rest : ∀ refs, RowPlain (k refs)) :
    ∀ (names : List String) (read : List (String × Held)), NamesPlain names → RowPlain (readRefs home names read k)
  | [], read, _ => rest read
  | n :: names, _, plain => .read (binding_plain (plain n List.mem_cons_self)) fun _ _ =>
      readRefs_plain home rest names _ fun x hx => plain x (List.mem_cons_of_mem _ hx)

/-- A binding a member may accumulate is one of its scope. -/
private theorem candidates_open {c : MemberCtx} (hf : FnNames c.f) {r : String} (h : r ∈ c.candidates) :
    OpenName r := by
  unfold MemberCtx.candidates at h
  obtain ⟨⟨p, n⟩, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨x, _, h⟩ := List.mem_filterMap.mp h
  obtain ⟨r', named, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  · cases h
    exact (SourceNames.scopeAt hf _).lookup named

/-- The cells a site's launch lists are bindings of the source, whose names are open. -/
theorem launchCells_open (rd : ReaderNames prm src) (s : SourceSite) (pt : SourcePt) (act : ActId) :
    ∀ x ∈ s.launchCells prm src pt act, ∃ a n, x.cell = Place.binding a n ∧ OpenName n := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  refine ⟨_, _, rfl, ?_⟩
  unfold SourceSite.cells at hy
  split at hy
  rotate_left
  · cases hy
  rename_i f fn
  have hf := fnOf rd.source fn
  unfold cellsOf at hy
  dsimp only at hy
  obtain ⟨r, mem, hy⟩ := List.mem_filterMap.mp hy
  obtain ⟨c, member, named⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp mem)
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp member
  have open_ : OpenName r := candidates_open (c := MemberCtx.of prm src f s.outer m) hf named
  obtain ⟨how, _, hy⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hy
  exact open_

/-- The cells a site's launch lists are bindings of the source. -/
theorem launchCells_plain (rd : ReaderNames prm src) (s : SourceSite) (pt : SourcePt) (act : ActId) :
    ∀ x ∈ s.launchCells prm src pt act, x.cell.outsideCopies = true := by
  intro x hx
  obtain ⟨_, _, eq, named⟩ := launchCells_open rd s pt act x hx
  rw [eq]
  exact binding_plain named.plain

private theorem siteRow_plain (rd : ReaderNames prm src) (s : SourceSite) (pt : SourcePt) (act : ActId) :
    RowPlain (siteRow prm src s pt act) := by
  unfold siteRow
  split
  · exact .outside _
  · rename_i f fn
    have hf := fnOf rd.source fn
    split
    · split
      · split
        · exact .outside _
        · rename_i ms launch
          split
          · exact .outside _
          · refine finishOverlap (fun e he => ?_) (launchCells_plain rd s pt act)
            obtain ⟨p, _, eq⟩ := mapM_ok_mem launch e he
            unfold siteMember at eq
            repeat' split at eq
            all_goals first
              | (cases eq; done)
              | (cases eq
                 exact args_append (memberArgs (posInfo_plain hf (by assumption)).scope act) (refs_plain pt))
              | (cases eq
                 exact args_append (inputs_plain (outerNames_plain (posInfo_plain hf (by assumption)).here))
                   (refs_plain pt))
      · refine readRefs_plain _ ?_ _ _ (usedRefs_plain hf _)
        intro refs
        exact .finish rfl rfl noValues
    · split
      · rename_i info _ _
        have hp := posInfo_plain hf info
        refine finishOverlap (fun e he => ?_) (launchCells_plain rd s pt act)
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨binder_plain (binder hp.stmt 0).plain _, owned_plain _⟩
        · exact args_append
            (inputs_plain (outerNames_plain fun x hx => hp.header x (List.mem_filter.mp hx).1)) (refs_plain pt) a ha
      · exact .outside _

/-- The rows of a source's points outside any member are plain. -/
private theorem plainRow_plain {c : SiteCode} (rd : ReaderNames c.base.params c.base.source) (pt : SourcePt)
    (act : ActId) : RowPlain (c.plainRow pt act) := by
  unfold SiteCode.plainRow
  split
  · exact sourceRowWith_plain rd pt act
  · rename_i f fn
    have hf := fnOf rd.source fn
    split
    · unfold loopHeaderRow
      split
      · exact .outside _
      · rename_i pi info
        have hp := posInfo_plain hf info
        refine .read (binding_plain (binder_plain (binder hp.stmt 0).plain _)) fun _ _ =>
          .read (binding_plain (hidden _ _)) fun _ _ => ?_
        split
        · split
          · refine readRefs_plain _ ?_ _ _ (usedRefs_plain hf _)
            intro refs
            exact .finish rfl rfl noValues
          · exact .finish rfl rfl noValues
        · exact .outside _
    · split
      · unfold loopEndRow
        split
        · exact .outside _
        · rename_i pi info
          refine .read (binding_plain (hidden _ _)) fun _ _ => ?_
          split
          · have name := binder (posInfo_plain hf info).stmt 0
            exact .write (binding_plain (binder_plain name.plain _)) (owned_plain _)
              (fun is => absurd is (binding_open (binder_open name _)).kept)
              (.finish rfl rfl noValues)
          · exact .outside _
      · split
        · exact plain_edge hf rd noNames fun _ no => nomatch no
        · exact sourceRowWith_plain rd pt act

private theorem memberCallRow_plain (rd : ReaderNames prm src) (pt : SourcePt) (caller : ActId) :
    RowPlain (memberCallRow prm src pt caller) := by
  unfold memberCallRow
  split
  · exact .outside _
  · rename_i pi info
    obtain ⟨f, fn, info⟩ := Option.bind_eq_some_iff.mp info
    have hp := posInfo_plain (fnOf rd.source fn) info
    split
    · split
      · exact .outside _
      · split
        · rename_i called
          obtain ⟨c, hc, called⟩ := Option.bind_eq_some_iff.mp called
          have cc := kid hp.stmt (List.mem_of_mem_head? (Option.mem_def.mpr hc))
          exact plain_callRow hp.scope.plain (call rd.source called (single cc)) (callTrees called (single cc)) noDests
        · exact .outside _
    · exact .outside _

end SourceCopies

open SourceCopies

/-- Each row of a source's code with sites is plain. -/
theorem SiteCode.rowAt_plain {c : SiteCode} (names : ReaderNames c.base.params c.base.source) (pt : SourcePt)
    (act : ActId) : RowPlain (Code.rowAt c pt act) := by
  exact c.rowAt_cases pt act (fun _ _ => siteRow_plain names _ _ _) (sourceRowWith_plain names pt act)
    (fun _ => plainRow_plain names pt act) finishRet (fun w => w.handBack_plain act) (fun _ _ _ _ => memberCallRow_plain names pt _)
    fun w _ _ => w.row_plain act (plainRow_plain (c := c.marking)
      ⟨names.source, names.target, names.release, names.remaining⟩ _ act)

/-- The delivery facts precede the use of copy names in locality. -/
theorem siteCode_copies_of_deliveries {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    (names : ReaderNames c.code.base.params c.code.base.source) (caller : c.start.CallerPlain)
    (delivery : CopiesUnnamed.Deliveries c env m) : CopiesUnnamedIn c env m := by
  intro n y taken
  obtain ⟨before, u, next, after⟩ := taken
  exact copyNamesApart_of_deliveries (c := c) caller
    (fun pt act => SiteCode.rowAt_plain (c := c.code) names pt act) delivery
    ⟨before, .step _ _ _ (.strand y) next after⟩ y

/-- Locality on the paths through this endpoint suffices for copy names. -/
theorem siteCode_copiesUnnamedIn {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    (names : ReaderNames c.code.base.params c.code.base.source) (caller : c.start.CallerPlain)
    (rows : RowsStayLocalIn c env m) : CopiesUnnamedIn c env m := by
  intro n y taken
  obtain ⟨before, u, next, after⟩ := taken
  exact copyNamesApart_of_plainRows (c := c) caller
    (fun pt act => SiteCode.rowAt_plain (c := c.code) names pt act) rows
    ⟨before, .step _ _ _ (.strand y) next after⟩ y

/-- No step of an execution of a source's code names a member's copy, whatever
its entry receives, where the caller keeps no binding under such a name. -/
theorem siteCode_copiesUnnamed {c : Started SiteCode} {env : Env}
    (names : ReaderNames c.code.base.params c.code.base.source) (caller : c.start.CallerPlain)
    (places : RowsNameTheirPlaces (P := SourcePt) c env) : CopiesAreUnnamed (P := SourcePt) c env := by
  intro m m' src reach free step
  exact siteCode_copiesUnnamedIn (c := c) names caller (places m m' src reach free step)

end Kernel
