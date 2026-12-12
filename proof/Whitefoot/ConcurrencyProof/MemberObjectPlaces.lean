import Whitefoot.ConcurrencyLemmas
import Whitefoot.OwnProofs.Store
import Whitefoot.OwnProofs.Handles
import Whitefoot.RelProofs

/-! # Protection of frozen values and private words through their lifetimes (#1122)

The object record distinguishes an absent object from a dead object
whose value may still await release. The handle count can differ between
two executions, even when both still have a handle.
-/

namespace Kernel
namespace ObjectPlaces

variable {C P Q : Type} {m n u v : Machine P} {o : ObjId} {r : Root} {s y : StrandId}

private def Target (o : ObjId) (r : Root) := r = .frozen o ∨ r = .word o

private def life (m : Machine P) (o : ObjId) := (m.obj? o).map Obj.live

private def Frames (s : StrandId) (fs : List (Frame P)) : Prop :=
  ∀ f ∈ fs, s <+: f.origin

/-- A program release cannot consume these roots. The machine queues
their consumption only after making the object dead. -/
private def Owed (r : Root) (l : Option Bool) : Pending → Prop
  | .release p _ => r = p.root → l = some false
  | .endOfLife _ dest => ∀ p ∈ dest, r ≠ p.root

private def Thread (r : Root) (l : Option Bool) (t : Strand P) :=
  Frames t.id t.frames ∧ ∀ p ∈ t.pending, Owed r l p

private structure Valid (o : ObjId) (r : Root) (m : Machine P) : Prop where
  target : Target o r
  records : m.record = true
  bound : life m o ≠ none → o.2 < (m.counts o.1).creations
  creation : life m o ≠ none → ∃ e ∈ m.trace.toList, e.kind = .create o ∧ e.origin = o.1
  threads : ∀ t ∈ m.strands, Thread r (life m o) t

private theorem initial [Code C P] (c : C) (target : Target o r) :
    Valid o r (Machine.start c) := by
  refine ⟨target, rfl, fun h => (h rfl).elim, fun h => (h rfl).elim, ?_⟩
  simp [Machine.start, Thread, Frames]

private theorem Valid.origin (h : Valid o r m) (s : StrandId) : s <+: m.originOf s := by
  unfold Machine.originOf
  cases ht : m.strand? s with
  | none => exact ⟨[], by simp⟩
  | some t =>
    have id : t.id = s := beq_iff_eq.mp (List.find?_some ht)
    unfold Strand.origin
    rw [← id]
    split
    · rename_i f fs hf
      exact (h.threads t (List.mem_of_find?_eq_some ht)).1 f (by rw [hf]; simp)
    · exact ⟨[], by simp⟩

private theorem appendPath [Code C P] {c : C} {env : Env} {a b d : Machine P}
    (ab : Reaches c env a b) (bd : Reaches c env b d) : Reaches c env a d := by
  induction ab with
  | refl => exact bd
  | step u v w s step _ ih => exact .step u v d s step (ih bd)

private def Seen (m n : Machine P) (a : Access) : Prop :=
  ∃ e ∈ stepEvents m n, e.kind = .access a

/-- The row read its sources in this step. In particular a saved return
destination alone cannot justify a write to a word. -/
private def RowUse [Code C P] (c : C) (m n : Machine P) (s : StrandId) (r : Root) : Prop :=
  ∃ t f fs store evs ctl a, m.strand? s = some t ∧ t.mode = .run ∧ t.pending = [] ∧
    t.frames = f :: fs ∧ execRow t.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store evs ctl ∧ a ∈ RowEvent.accesses evs ∧ a.place.root = r ∧
    ∀ b ∈ RowEvent.accesses evs, Seen m n b

private structure Change [Code C P] (c : C) (o : ObjId) (r : Root)
    (m n : Machine P) (s : StrandId) : Prop where
  valid : Valid o r n
  members : ∀ z ∈ m.members, z ∈ n.members
  stays : life m o ≠ none → life n o ≠ none
  dead : life m o = some false → life n o = some false
  born : life m o = none → life n o ≠ none → o.1 = m.originOf s
  changed : m.store.root? r ≠ n.store.root? r →
    (life m o = none ∧ o.1 = m.originOf s) ∨ life n o = some false ∨
    (r = .word o ∧ RowUse c m n s r)
  write : ∀ t, m.strand? s = some t → t.mode = .run → ∀ a, Seen m n a →
    a.place.root = r → a.kind = .write →
      (o = (m.originOf s, (m.counts (m.originOf s)).creations)) ∨ RowUse c m n s r

private def StepLaw [Code C P] (c : C) :=
  ∀ {env : Env} {m n : Machine P} {s : StrandId} {o : ObjId} {r : Root},
    Valid o r m → stepBy c env m s = some n → Change c o r m n s

private theorem part_handles {ps : Parts} {i : Nat} {v : Owned} {o : ObjId}
    (get : ps.get? i = some (some v)) (has : o ∈ v.handles) : o ∈ ps.handles := by
  induction i generalizing ps with
  | zero =>
    cases ps <;> simp [Parts.get?] at get
    subst v
    exact List.mem_append_left _ has
  | succ i ih =>
    cases ps with
    | nil => simp [Parts.get?] at get
    | vacant r => exact ih (ps := r) get
    | full w r => exact List.mem_append_right _ (ih (ps := r) get)

private theorem path_handles {v h : Owned} {l : Path} {o : ObjId}
    (get : v.at? l = some h) (has : o ∈ h.handles) : o ∈ v.handles := by
  induction l generalizing v with
  | nil => simp [Owned.at?] at get; exact get.symm ▸ has
  | cons i l ih =>
    cases v <;> simp only [Owned.at?] at get <;> try contradiction
    split at get <;> try contradiction
    rename_i a ha
    exact part_handles ha (ih get)

private theorem stored {store : Store} {p : Place} {h : Held}
    (get : store.get? p = some h) (has : o ∈ h.handleList) :
    ∃ w, (p.root, w) ∈ store.roots ∧ o ∈ w.handleList := by
  cases h with
  | ref | range => simp [Held.handleList] at has
  | owned v =>
    obtain ⟨w, root, atPath⟩ := rel_get?_owned get
    unfold Store.root? at root
    obtain ⟨entry, found, val⟩ := rel_map_some root
    have key : entry.1 = p.root := by simpa using List.find?_some found
    refine ⟨.owned w, ?_, path_handles atPath has⟩
    rw [← key, ← val]
    exact List.mem_of_find?_eq_some found

private theorem storedLive {t : Strand P} {p : Place} {h : Held}
    (res : MemberResources m t) (get : m.store.get? p = some h) (has : o ∈ h.handleList) :
    life m o = some true := by
  obtain ⟨w, entry, contains⟩ := stored get has
  obtain ⟨ob, ho, hl⟩ := res.1 _ entry o contains
  simp [life, ho, hl]

private theorem agreesRoot {p : Place} {a b : Store} (target : Target o p.root)
    (eq : a.root? p.root = b.root? p.root) : PlaceAgrees a b p := by
  have get : ∀ path, a.get? ⟨p.root, path⟩ = b.get? ⟨p.root, path⟩ := by
    intro path
    simp only [Store.get?, eq]
  constructor
  · have existsEq : a.rootExists p.root = b.rootExists p.root := by
      rcases target with h | h <;> simp [h, Store.rootExists]
    simp only [Store.placeExists, Store.holds, existsEq, get]
  · rintro ⟨root, path⟩ cover
    have he : root = p.root := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cover).1
    subst root
    exact get path

private theorem readAt {a b : Store} {p : Place} (eq : PlaceAgrees a b p) :
    a.get? p = b.get? p :=
  eq.2 p (by simp [Place.covers])

private theorem selectedAny {store : Store} {t : Strand P} {f : Frame P} {src : Place → Prop}
    (sel : SelectsHandle store t f src o) : SelectsHandle store t f (fun _ => True) o := by
  induction sel with
  | selected _ loc get has root => exact .selected trivial loc get has root
  | frozen _ _ root get has ih => exact .frozen ih trivial root get has

private theorem chain {t : Strand P} {f : Frame P} {src : Place → Prop} {os : List ObjId}
    (closed : m.handlesConfined y os = true)
    (apart : ¬ y <+: t.id)
    (mem : t ∈ m.strands)
    (noRead : ∀ p, src p → ∀ act label, p.root = .binding act label → ¬ y <+: act.1)
    (sel : SelectsHandle m.store t f src o) (listed : o ∈ os) : False := by
  unfold Machine.handlesConfined at closed
  induction sel with
  | @selected p h x source _ get has root =>
    obtain ⟨w, entry, contains⟩ := stored get has
    have info := List.all_eq_true.mp closed x listed
    simp only [Bool.and_eq_true_iff] at info
    have fromRoot := List.all_eq_true.mp info.1.1.2 (p.root, w) entry
    rcases root with ⟨act, label, atBind⟩ | ⟨obj, atState, held⟩
    · apply noRead p source act label atBind
      simpa [contains, atBind, ownRootB, List.isPrefixOf_iff_prefix] using fromRoot
    · have inside : obj ∈ os := by simpa [contains, atState] using fromRoot
      have container := List.all_eq_true.mp closed obj inside
      simp only [Bool.and_eq_true_iff] at container
      have localOnly := List.all_eq_true.mp container.1.2 t mem
      simp [held, List.isPrefixOf_iff_prefix, apart] at localOnly
  | @frozen obj p h x _ source root get has ih =>
    obtain ⟨w, entry, contains⟩ := stored get has
    have info := List.all_eq_true.mp closed x listed
    simp only [Bool.and_eq_true_iff] at info
    have fromRoot := List.all_eq_true.mp info.1.1.2 (p.root, w) entry
    apply ih
    simpa [contains, root] using fromRoot

private theorem selectAt {t : Strand P} {f : Frame P} {evs : List RowEvent}
    {a : Access} {words : List Place}
    (sources : HandleSources m t f (RowEvent.accesses evs) words)
    (access : a ∈ RowEvent.accesses evs) (target : Target o a.place.root) :
    SelectsHandle m.store t f (ReadIn (RowEvent.accesses evs)) o ∧
      m.liveRoot o a.place.root = true := by
  obtain ⟨prior, rest, eq⟩ := List.append_of_mem access
  have hs := sources.1 prior a rest eq
  have h : SelectsHandle m.store t f (ReadIn prior) o ∧ m.liveRoot o a.place.root = true := by
    rcases target with root | root <;> simpa [HandleSource, root] using hs
  refine ⟨?_, h.2⟩
  have widen : ∀ p, ReadIn prior p → ReadIn (RowEvent.accesses evs) p := by
    intro p hp
    rw [eq]
    exact List.mem_append_left _ hp
  induction h.1 with
  | selected src loc get has root => exact .selected (widen _ src) loc get has root
  | frozen _ src root get has ih => exact .frozen ih (widen _ src) root get has

private theorem present (live : m.liveRoot o r = true) : life m o ≠ none := by
  cases h : m.obj? o <;> simp [life, Machine.liveRoot, h] at *

variable [Code C P] {c : C} {env : Env} {start : Machine P} {k : MemberKey} {st : Strand P}
  {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}

private theorem unbarred (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st) :
    ((V k.origin k.site).member k.index).barred J = false := by
  obtain ⟨b, launch, _, fromOrigin, site, _, hi, _⟩ := hist.launch
  rw [site, fromOrigin]
  exact MemberSite.unbarred launch facts.faithful.sites facts.permitted hi

private theorem noClaim (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st) (ok : Valid o (.word o) u)
    (path : Reaches c env start u) (step : stepBy c env u s = some v)
    (rest : Reaches c env v m) (outside : ¬ y <+: u.originOf s)
    (member : (y, k) ∈ u.members) (own : y <+: o.1)
    (use : RowUse c u v s (.word o)) : False := by
  obtain ⟨t, f, fs, store, evs, ctl, a, lookup, run, pending, frames, row, access, root, seen⟩ := use
  obtain ⟨_, _, before, launch, _⟩ := hist.birth
  have toU := appendPath (before.tail launch) path
  have taken : StepTaken c env m u s := ⟨toU, v, step, rest⟩
  have mem : t ∈ u.strands := List.mem_of_find?_eq_some lookup
  have id : t.id = s := by simpa using List.find?_some lookup
  have sources := facts.faithful.stayLocal.1 u t f fs store evs ctl (id.symm ▸ taken)
    mem run pending frames row
  obtain ⟨sel, live⟩ := selectAt sources.2.2.1 access (Or.inr root : Target o a.place.root)
  obtain ⟨e, recd, kind, origin⟩ := ok.creation (present live)
  have calls := facts.faithful.sites.2.2 u ⟨toU, .step _ _ _ _ step rest⟩
  unfold wordCallsIn at calls
  have atCreation := List.all_eq_true.mp calls e recd
  have word : (u.obj? o).any (·.kind == .word) = true := by
    rw [root] at live
    cases ho : u.obj? o with
    | none => simp [Machine.liveRoot, ho] at live
    | some ob => cases hk : ob.kind <;> simp [Machine.liveRoot, ho, hk, ObjKind.root] at *
  simp only [kind, word, Bool.not_true, Bool.false_or] at atCreation
  have atMember := List.all_eq_true.mp atCreation (y, k) member
  have free := unbarred facts hist
  simp [Member.barred] at free
  have priv : u.privateWord y (.word o) = true := by
    simpa [origin, List.isPrefixOf_iff_prefix, own, free.1.1.2] using atMember
  simp only [Machine.privateWord, Bool.and_eq_true_iff, List.contains_iff_mem] at priv
  have other : ¬ y <+: t.id := by
    rw [id]
    rintro ⟨xs, hs⟩
    obtain ⟨ys, hy⟩ := ok.origin s
    exact outside ⟨xs ++ ys, by rw [← List.append_assoc, hs, hy]⟩
  apply chain priv.2 other mem _ sel priv.1.2
  intro p src act label atBind inside
  obtain ⟨ev, he, heq⟩ := seen { kind := .read, place := p } src
  have na := ((hist.outside u v s path step rest outside).2 act inside).2 ev he _ heq label
  simp [Place.overlaps, Place.covers, Place.binding, atBind] at na

private theorem along (law : StepLaw c) (ok : Valid o r u) (path : Reaches c env u v) :
    Valid o r v ∧ (∀ z ∈ u.members, z ∈ v.members) ∧
    (life u o ≠ none → life v o ≠ none) ∧
    (life u o = some false → life v o = some false) := by
  induction path with
  | refl => exact ⟨ok, fun _ h => h, id, id⟩
  | step m n v s step _ ih =>
    have ch := law ok step
    obtain ⟨valid, members, stays, dead⟩ := ih ch.valid
    exact ⟨valid, fun z hz => members z (ch.members z hz), stays ∘ ch.stays, dead ∘ ch.dead⟩

private theorem solo (law : StepLaw c) (ok : Valid o r start)
    (path : StepsAlone c env.solo y (fun _ => True) start n) :
    Valid o r n ∧ (life n o ≠ none → life start o ≠ none ∨ y <+: o.1) := by
  induction path with
  | refl => exact ⟨ok, Or.inl⟩
  | step u v w _ step _ ih =>
    have ch := law ok step
    obtain ⟨valid, back⟩ := ih ch.valid
    refine ⟨valid, fun present => ?_⟩
    rcases back present with earlier | own
    · by_cases absent : life u o = none
      · right
        rw [ch.born absent earlier]
        exact ok.origin y
      · exact .inl absent
    · exact .inr own

private theorem launchValid (law : StepLaw c) (hist : MemberHistory c env start m y k st)
    (target : Target o r) : Valid o r start := by
  obtain ⟨_, _, path, step, _⟩ := hist.birth
  exact (along law (initial c target) (path.tail step)).1

/-- Even a creation in the isolated next step is a prospective access.
For that case the actual endpoint still has no record of this object. -/
private theorem protect (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    {p : Place} (target : Target o p.root)
    (source : life start o ≠ none ∨ y <+: o.1)
    (endLife : life m o ≠ some false)
    (word : p.root = .word o → y <+: o.1) :
    OutsidePreserves c env start m y p := by
  intro u v s path step rest outside
  obtain ⟨ok, members, stays, _⟩ := along law (launchValid law hist target) path
  have ch := law ok step
  apply agreesRoot target
  by_contra diff
  rcases ch.changed diff with ⟨absent, origin⟩ | death | ⟨root, row⟩
  · rcases source with prior | own
    · exact stays prior absent
    · exact outside (origin ▸ own)
  · exact endLife ((along law ch.valid rest).2.2.2 death)
  · obtain ⟨_, _, _, _, _, _, member, _⟩ := hist.birth
    have good : Valid o (.word o) u := root ▸ ok
    exact noClaim facts hist good path step rest outside (members _ member) (word root) (root ▸ row)

private theorem fresh (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n) {p : Place} (target : Target o p.root)
    (own : y <+: o.1) (index : o.2 = (n.counts o.1).creations) :
    OutsidePreserves c env start m y p := by
  apply protect law facts hist target (.inr own) _ (fun _ => own)
  intro dead
  have ok := (along law (initial c target) facts.reached).1
  have lt := ok.bound (by rw [dead]; simp)
  rw [pos.counts _ own, ← index] at lt
  exact Nat.lt_irrefl _ lt

private theorem coverReads (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n)
    (base : OrdinaryNeedsAgree c env m n y)
    {t : Strand P} {f : Frame P} {next : Machine P} {evs : List RowEvent}
    {prior : List Access} {words : List Place}
    (lookup : n.strand? y = some t) (frame : f ∈ t.frames)
    (move : stepBy c env.solo n y = some next)
    (sources : HandleSources n t f (RowEvent.accesses evs) words)
    (seen : ∀ a ∈ prior, Seen n next a)
    (included : ∀ a ∈ prior, a ∈ RowEvent.accesses evs)
    (sel : SelectsHandle n.store t f (ReadIn prior) o) : life m o = some true := by
  obtain ⟨t', ht', ctrl, compare⟩ := pos.control
  have same := Option.some.inj (ht'.symm.trans lookup)
  subst t'
  have member : st.member = true := ctrl.2.2.2.2.2.2.2.2.1
  have res := facts.resources m ⟨facts.reached, .refl _⟩ st
    (List.mem_of_find?_eq_some hist.current) member
  have needs : ∀ p, ReadIn prior p → MemberStorage n t p → MemberNeeds c env n y p := by
    intro p src storage
    obtain ⟨e, he, eq⟩ := seen { kind := .read, place := p } src
    exact ⟨t, lookup, storage, .inr ⟨next, move, .inl ⟨e, he, _, eq, rfl⟩⟩⟩
  induction sel with
  | @selected p h obj src _ get has root =>
    have ordinary : OrdinaryRoot p.root ∧ MemberStorage n t p := by
      rcases root with ⟨a, name, hr⟩ | ⟨obj, hr, held⟩ <;>
        simp [OrdinaryRoot, MemberStorage, hr, *]
    have agree := base p (needs p src ordinary.2) ordinary.1
    exact storedLive res ((readAt agree).trans get) has
  | @frozen obj p h x earlier src root get has ih =>
    have target : Target obj p.root := .inl root
    have storage : MemberStorage n t p := by
      unfold MemberStorage
      rw [root]
      exact ⟨f, frame, selectedAny earlier⟩
    have access := included { kind := .read, place := p } src
    have live := (selectAt sources access target).2
    have fromStart := (solo law (launchValid law hist target) pos.alone).2 (present live)
    have kept := protect law facts hist target fromStart (by rw [ih]; simp)
      (fun w => by rw [root] at w; contradiction)
    exact storedLive res ((readAt (compare p storage kept)).trans get) has

private theorem wordOrigin {p : Place} (pos : MemberPosition c env m y k st start n)
    (need : MemberNeeds c env n y p) (root : p.root = .word o) : y <+: o.1 := by
  obtain ⟨t, lookup, storage, _⟩ := need
  obtain ⟨t', ht', ctrl, _⟩ := pos.control
  have same := Option.some.inj (ht'.symm.trans lookup)
  subst t'
  have id : st.id = t.id := ctrl.2.2.2.2.2.2.2.1
  rw [← pos.id, id]
  simp only [MemberStorage, root, Machine.privateWord, Bool.and_eq_true_iff, List.contains_iff_mem,
    Machine.handlesConfined] at storage
  have info := List.all_eq_true.mp storage.1.2 o storage.1.1.2
  simp only [Bool.and_eq_true_iff, List.isPrefixOf_iff_prefix] at info
  exact info.1.1.1

private theorem byHandle (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n)
    (base : OrdinaryNeedsAgree c env m n y)
    {t : Strand P} {f : Frame P} {fs : List (Frame P)} {next : Machine P}
    {evs : List RowEvent} {prior : List Access} {store : Store} {ctl : Control P} {p : Place}
    (need : MemberNeeds c env n y p) (target : Target o p.root)
    (lookup : n.strand? y = some t) (frames : t.frames = f :: fs)
    (pending : t.pending = []) (move : stepBy c env.solo n y = some next)
    (row : execRow t.reach (Code.rowAt c f.point f.act) n.store [] = .ok store evs ctl)
    (seen : ∀ a ∈ prior, Seen n next a)
    (included : ∀ a ∈ prior, a ∈ RowEvent.accesses evs)
    (sel : SelectsHandle n.store t f (ReadIn prior) o)
    (live : n.liveRoot o p.root = true) : OutsidePreserves c env start m y p := by
  obtain ⟨t', ht', ctrl, _⟩ := pos.control
  have same := Option.some.inj (ht'.symm.trans lookup)
  subst t'
  have free := unbarred facts hist
  simp [Member.barred] at free
  have soloRow := (facts.obligations y k start pos.birth free.2 n pos.alone).2.1
  have src := (soloRow t f fs store evs ctl lookup ctrl.2.2.2.2.2.2.1 pending frames row).2.1
  have alive := coverReads law facts hist pos base lookup (by rw [frames]; simp) move
    src.2.2.1 seen included sel
  exact protect law facts hist target
    ((solo law (launchValid law hist target) pos.alone).2 (present live))
    (by rw [alive]; simp) (wordOrigin pos need)

/-- The earlier scope exit checks every queued program release, even if
the current solo step has not run on the actual strand. -/
private theorem savedAccess {t : Strand P} {a : Access} (target : Target o a.place.root)
    (saved : MemberSavedPlace c env start m y t a) : a.kind = .write := by
  obtain ⟨u, x, f, fs, store, evs, ctl, p, _, taken, hx, frames, mode, pending, row, _, eq,
    branch⟩ := saved
  rcases branch with ⟨_, _, _, _, _, _, _, _, _, write⟩ | ⟨ends, rel, next, walk, _, rfl, listed, _⟩
  · exact write
  obtain ⟨_, v, step, _⟩ := taken
  obtain ⟨w, e, move⟩ := stepBy_next step
  obtain ⟨running, ⟨x', hx', active⟩, room⟩ := stepStrand_next_shape move
  have same := Option.some.inj (hx'.symm.trans hx)
  subst x'
  rw [stepStrand_row running hx active room pending mode] at move
  simp only [rowStep, frames, row, applyControl] at move
  split at move
  · rename_i admitted
    have ok := List.all_eq_true.mp admitted _ (List.mem_map_of_mem listed)
    rw [eq] at target
    rcases target with root | root <;> simp [Access.admitted, root] at ok
  · contradiction

private theorem objectPlaces (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n)
    (src : MemberSources c env V den start m n y) (base : OrdinaryNeedsAgree c env m n y)
    (p : Place) (need : MemberNeeds c env n y p) (target : Target o p.root) :
    OutsidePreserves c env start m y p := by
  obtain ⟨t, lookup, loc⟩ := src p need
  rcases loc with ⟨_, _, _, _, rfl⟩ | ⟨next, move, event⟩
  · rcases target with h | h <;> cases h
  rcases event with ⟨_, _, rfl, _⟩ | ⟨e, he, a, kind, rfl, _, _, fromPlace⟩
  · rcases target with h | h <;> cases h
  have good := (solo law (launchValid law hist target) pos.alone).1
  rcases fromPlace with ⟨f, fs, store, evs, ctl, frames, pending, row, atRow⟩ | saved
  · rcases atRow with ⟨_, prior, rest, _, _, splitRow, handles, seen⟩ |
        ⟨_, _, _, write, plain, ok⟩ | ⟨obj, _, _, _, _, _, init, _⟩
    · have pair : SelectsHandle n.store t f (ReadIn prior) o ∧ n.liveRoot o a.place.root = true := by
        rcases target with root | root <;> simpa [HandleSource, root] using handles
      exact byHandle law facts hist pos base need target lookup frames pending move row seen
        (fun b hb => by rw [splitRow]; exact List.mem_append_left _ hb) pair.1 pair.2
    · rcases target with root | root <;> simp [Access.admitted, root, write, plain] at ok
    · have own := (good.threads t (List.mem_of_find?_eq_some lookup)).1 f
        (by rw [frames]; simp)
      have id : t.id = y := by simpa using List.find?_some lookup
      rw [id] at own
      have eq : o = (f.origin, (n.counts f.origin).creations) := by
        rw [init] at target
        cases obj <;> simp [Target, ObjKind.root] at target <;> exact target.symm
      apply fresh law facts hist pos target
      · rw [eq]; exact own
      · rw [eq]
  · obtain ⟨t', ht', ctrl, _⟩ := pos.control
    have same := Option.some.inj (ht'.symm.trans lookup)
    subst t'
    have written := (law good move).write t lookup ctrl.2.2.2.2.2.2.1 a ⟨e, he, kind⟩ rfl
      (savedAccess target saved)
    rcases written with born | used
    · apply fresh law facts hist pos target
      · rw [born]; exact good.origin y
      · rw [born]
    · obtain ⟨z, f, fs, store, evs, ctl, b, hz, run, pending, frames, row, access, eq, seen⟩ := used
      have free := unbarred facts hist
      simp [Member.barred] at free
      have soloRow := (facts.obligations y k start pos.birth free.2 n pos.alone).2.1
      have sources := (soloRow z f fs store evs ctl hz run pending frames row).2.1.2.2.1
      obtain ⟨sel, live⟩ := selectAt sources access (show Target o b.place.root by rw [eq]; exact target)
      rw [eq] at live
      exact byHandle law facts hist pos base need target hz frames pending move row seen
        (fun _ h => h) sel live

end ObjectPlaces

end Kernel
