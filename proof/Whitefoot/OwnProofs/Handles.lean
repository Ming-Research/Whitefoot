module

public import Whitefoot.OwnProofs.Interface
public import Whitefoot.OwnProofs.StartStore
public import Whitefoot.Concurrency

/-!
# Release and handle counts (part L4, block H)

A creation, a handle end and a free have separate effects on the trace.
The balance below counts what the object table says is outstanding. Relating
that number to values in the store is a separate obligation.
-/

@[expose] public section


namespace Kernel

/-- Clause 3 of `ReleasedExactlyOnce`, on the list of events. -/
def FreesFollowConsumes (t : List Event) : Prop :=
  ∀ (i n : Nat) (e : Event), t[i]? = some e → e.kind = .free n →
    ∃ (d : Event) (a : Access), 0 < i ∧ t[i - 1]? = some d ∧ d.strand = e.strand ∧
      d.kind = .access a ∧ a.kind = .consume

/-- At the root's return with handle-free results every handle has ended.
`HandlesEndedOrKept` gives this where no state leads back to its own object
and the entry's caller lent no storage that holds a handle. -/
def AllHandlesEnded {P : Type} (m : Machine P) : Prop :=
  m.ended.isSome = true → (returnedHandles m.ended = []) →
    ¬ EndsByHost m.trace →
    ∀ o, handlesEnded m.trace o = handlesGiven m.trace o

/-- Outstanding handles, including zero for an identity never created. -/
def Machine.outstanding {P : Type} (m : Machine P) (o : ObjId) : Nat :=
  ((m.obj? o).map Obj.handles).getD 0

/-! ## The handles an execution starts with -/

/-- The roots the entry's call brings hold the handles its parts hold. -/
theorem EntryStart.roots_handles (s : EntryStart) (o : ObjId) :
    (s.roots.flatMap fun x => x.2.handleList).count o = s.handles.count o := by
  have args : ((s.args.reverse.map fun x => ((Root.binding s.act x.1 : Root), x.2)).flatMap
      fun x => x.2.handleList).count o = (s.args.flatMap (·.2.handleList)).count o := by
    rw [List.flatMap_map]
    exact ((List.reverse_perm s.args).flatMap_right _).count_eq o
  have caller : ((s.caller.map fun x => ((Root.binding ([], 0) x.1 : Root), (Held.owned x.2 : Held))).flatMap
      fun x => x.2.handleList) = s.caller.flatMap (·.2.handles) := by
    rw [List.flatMap_map]
    all_goals rfl
  have objects : ((s.objects.zipIdx.map fun x =>
      ((x.1.kind.root ([], x.2) : Root), (Held.owned x.1.value : Held))).flatMap fun x => x.2.handleList) =
      s.objects.flatMap (·.value.handles) := by
    have first : s.objects.zipIdx.map Prod.fst = s.objects := by rw [List.zipIdx_map_fst]
    have all : (s.objects.zipIdx.map Prod.fst).flatMap (·.value.handles) =
        s.objects.zipIdx.flatMap fun x => x.1.value.handles := by
      rw [List.flatMap_map]
    rw [first] at all
    rw [all, List.flatMap_map]
    all_goals rfl
  unfold EntryStart.roots EntryStart.handles
  rw [List.flatMap_append, List.flatMap_append, List.count_append, List.count_append, List.count_append,
    List.count_append, args, caller, objects]

/-- The start's store holds the handles the entry's call brings: a named
constant holds none (`Code.consts_static`). -/
theorem Machine.start_handles {C P : Type} [Code C P] (c : C) (record : Bool := true) (o : ObjId) :
    (storeHandles (Machine.start c record : Machine P).store).count o =
      (Code.entryStart (P := P) c).handles.count o := by
  have constants : (((Code.consts (P := P) c).map
      fun x => ((Root.constant x.1 : Root), (Held.owned x.2 : Held))).flatMap fun x => x.2.handleList) = [] :=
    List.flatMap_eq_nil_iff.mpr fun x hx => by
      obtain ⟨⟨y, v⟩, mem, rfl⟩ := List.mem_map.mp hx
      exact Owned.handles_nil_of_releaseWork (Code.releaseWork_of_mem mem)
  show (((Code.entryStart (P := P) c).roots ++ (Code.consts (P := P) c).map
    fun x => ((Root.constant x.1 : Root), (Held.owned x.2 : Held))).flatMap fun x => x.2.handleList).count o = _
  rw [List.flatMap_append, constants, List.append_nil]
  exact EntryStart.roots_handles _ o

/-- Every handle outstanding at the start is held by the start's store. -/
theorem Machine.start_outstanding {C P : Type} [Code C P] (c : C) (record : Bool := true) (o : ObjId) :
    (Machine.start c record : Machine P).outstanding o =
      (storeHandles (Machine.start c record : Machine P).store).count o := by
  rw [Machine.start_handles c record o]
  unfold Machine.outstanding
  cases h : (Machine.start c record : Machine P).obj? o with
  | some b =>
    obtain ⟨i, x, rfl, get, rfl⟩ := Machine.start_obj?_some h
    exact ((Code.entryStart_formed (P := P) c).counted i x get).1
  | none =>
    have away : o ∉ (Code.entryStart (P := P) c).handles := by
      intro mem
      obtain ⟨i, rfl, lt⟩ := (Code.entryStart_formed (P := P) c).known o mem
      rw [Machine.start_obj?_of_get (List.getElem?_eq_getElem lt)] at h
      cases h
    exact (List.count_eq_zero_of_not_mem away).symm

section
variable {P : Type}

/-- The events that give an object of the start its handles. -/
def giving (x : StartObject × Nat) : List EvKind :=
  .create ([], x.2) :: List.replicate (x.1.handles - 1) (.share ([], x.2))

def gives (o : ObjId) : EvKind → Bool
  | .create p | .share p | .atomicBegin p => p == o
  | _ => false

private theorem gives_none {o : ObjId} {x : StartObject × Nat} (ne : (([], x.2) : ObjId) ≠ o) :
    (giving x).filter (gives o) = [] := by
  refine List.filter_eq_nil_iff.mpr fun k hk => ?_
  rcases List.mem_cons.mp hk with rfl | hk
  · simpa [gives] using ne
  · rw [List.eq_of_mem_replicate hk]
    simpa [gives] using ne

private theorem gives_all (x : StartObject × Nat) (pos : 0 < x.1.handles) :
    ((giving x).filter (gives ([], x.2))).length = x.1.handles := by
  have all : (giving x).filter (gives ([], x.2)) = giving x := by
    refine List.filter_eq_self.mpr fun k hk => ?_
    rcases List.mem_cons.mp hk with rfl | hk
    · simp [gives]
    · rw [List.eq_of_mem_replicate hk]
      simp [gives]
  rw [all]
  simp only [giving, List.length_cons, List.length_replicate]
  omega

/-- Each object of the start is given as many handles as its record counts. -/
private theorem giving_count (o : ObjId) : ∀ l : List (StartObject × Nat),
    (l.map Prod.snd).Nodup → (∀ x ∈ l, 0 < x.1.handles) →
    ((l.flatMap giving).filter (gives o)).length =
      (((l.map fun x => ((([], x.2) : ObjId), ({ kind := x.1.kind, handles := x.1.handles } : Obj))).find?
        (·.1 == o)).map fun x => x.2.handles).getD 0
  | [], _, _ => rfl
  | x :: l, nd, pos => by
    rw [List.map_cons, List.nodup_cons] at nd
    have rest := giving_count o l nd.2 fun y hy => pos y (List.mem_cons_of_mem _ hy)
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.find?_cons]
    by_cases eq : (([], x.2) : ObjId) = o
    · have none_ : (l.flatMap giving).filter (gives o) = [] := by
        rw [List.filter_flatMap]
        refine List.flatMap_eq_nil_iff.mpr fun y hy => gives_none fun same => ?_
        have same := (Prod.mk.inj (same.trans eq.symm)).2
        exact nd.1 (List.mem_map.mpr ⟨y, hy, same⟩)
      have head := gives_all x (pos x List.mem_cons_self)
      rw [eq] at head
      have key : ((([], x.2) : ObjId) == o) = true := beq_iff_eq.mpr eq
      simp only [none_, head, key, List.length_nil, Nat.add_zero, Option.map_some, Option.getD_some]
    · have key : ((([], x.2) : ObjId) == o) = false := beq_eq_false_iff_ne.mpr eq
      simp only [gives_none eq, key, List.length_nil, Nat.zero_add]
      exact rest

/-- The part of the start's trace a condition on event kinds selects. -/
private theorem start_filter {C : Type} [Code C P] (c : C) (p : Event → Bool) :
    ((Machine.start c : Machine P).trace.toList.filter p).length =
      ((startEvents (Code.entryStart (P := P) c)).filter
        fun k => p { strand := [], kind := k, origin := [] }).length := by
  show (((startEvents (Code.entryStart (P := P) c)).map
    fun k => ({ strand := [], kind := k, origin := [] } : Event)).filter p).length = _
  rw [List.filter_map, List.length_map]
  all_goals rfl

/-- The start's trace gives the handles outstanding there. -/
private theorem start_given {C : Type} [Code C P] (c : C) (o : ObjId) :
    handlesGiven (Machine.start c : Machine P).trace o = (Machine.start c : Machine P).outstanding o := by
  unfold handlesGiven
  rw [start_filter, List.filter_congr (q := gives o) (by intro k _; cases k <;> rfl)]
  have quiet : (bindEvents (Code.entryStart (P := P) c).act (Code.entryStart (P := P) c).args).filter
      (gives o) = [] := by
    refine List.filter_eq_nil_iff.mpr fun k hk => ?_
    obtain ⟨_, _, hk⟩ := List.mem_filterMap.mp hk
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hk
    simp [gives]
  show ((((Code.entryStart (P := P) c).objects.zipIdx.flatMap giving) ++ bindEvents _ _).filter _).length = _
  rw [List.filter_append, quiet, List.append_nil, giving_count o]
  · unfold Machine.outstanding Machine.obj?
    rw [Option.map_map]
    all_goals rfl
  · rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  · rintro ⟨x, i⟩ hx
    exact ((Code.entryStart_formed (P := P) c).counted i x (List.mk_mem_zipIdx_iff_getElem?.mp hx)).2

/-- The start's trace ends no handle. -/
private theorem start_ended {C : Type} [Code C P] (c : C) (o : ObjId) :
    handlesEnded (Machine.start c : Machine P).trace o = 0 := by
  unfold handlesEnded
  refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun e he => ?_)
  obtain ⟨_, _, _, ⟨_, _, _, k | k⟩ | ⟨_, _, _, _, _, k⟩⟩ := Machine.start_event he <;> rw [k] <;> simp

end

/-! ## The balance of a trace -/

/-- A trace accounts for each handle, even between the last end and the
object's end of life. -/
def ReleaseTrace {P : Type} (m : Machine P) : Prop :=
  m.record = true ∧
  (∀ o, handlesEnded m.trace o + m.outstanding o = handlesGiven m.trace o) ∧
  FreesFollowConsumes m.trace.toList

namespace ReleaseTrace

variable {P : Type} {m m' : Machine P}

private theorem append_frees {xs ys : List Event} (hx : FreesFollowConsumes xs)
    (hy : FreesFollowConsumes ys) : FreesFollowConsumes (xs ++ ys) := by
  intro i n e h he
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at h
    obtain ⟨d, a, hp, hd, hs⟩ := hx _ _ _ h he
    exact ⟨d, a, hp, by rw [List.getElem?_append_left (by omega), hd], hs⟩
  · rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨d, a, hp, hd, hs⟩ := hy _ _ _ h he
    refine ⟨d, a, by omega, ?_, hs⟩
    rw [List.getElem?_append_right (by omega), show i - 1 - xs.length = i - xs.length - 1 by omega, hd]

private theorem no_free {xs : List Event} (h : ∀ e ∈ xs, ∀ n, e.kind ≠ .free n) :
    FreesFollowConsumes xs := by
  intro i n e he hf
  exact (h e (List.mem_of_getElem? he) n hf).elim

/-- Events other than issuance, handle ends and frees. -/
def quiet : EvKind → Prop
  | .access _ | .window _ | .refBind .. | .scopeEnd _ | .ended | .endOfLife .. | .close _ => True
  | .start _ | .join _ | .atomicEffect _ _ | .atomicEnd _ => True
  | .hostCall .. | .hostProduce .. | .hostResume _ | .hostNow .. => True
  | _ => False

private theorem emit_quiet (hm : ReleaseTrace m) (s : StrandId) (ks : List EvKind)
    (hk : ∀ k ∈ ks, quiet k) : ReleaseTrace (m.emit s ks) := by
  let es := ks.map fun k => (⟨s, k, m.originOf s, false⟩ : Event)
  have he : ∀ e ∈ es, quiet e.kind := by
    intro e h
    obtain ⟨k, hmem, rfl⟩ := List.mem_map.mp h
    exact hk k hmem
  have hrec := hm.1
  unfold Machine.emit
  rw [ite_eq_left hrec]
  refine ⟨hrec, fun o => ?_, ?_⟩
  · have drop : ∀ (p : Event → Bool), (∀ e, quiet e.kind → p e = false) →
        (m.trace.toList ++ es).filter p = m.trace.toList.filter p := by
      intro p hp
      have hn : es.filter p = [] := List.filter_eq_nil_iff.mpr fun e hem => by simp [hp e (he e hem)]
      rw [List.filter_append, hn, List.append_nil]
    have h := hm.2.1 o
    unfold handlesEnded handlesGiven at h ⊢
    simp only [Array.toList_append]
    rw [drop _ (by rintro ⟨_, k, _, _⟩ hq; cases k <;> first | rfl | exact False.elim hq),
        drop _ (by rintro ⟨_, k, _, _⟩ hq; cases k <;> first | rfl | exact False.elim hq)]
    exact h
  · simp only [Array.toList_append]
    apply append_frees hm.2.2
    apply no_free
    intro e h n hf
    have hq := he e h
    rw [hf] at hq
    exact hq

private theorem emit_rows (hm : ReleaseTrace m) (s : StrandId) (es : List RowEvent) :
    ReleaseTrace (m.emit s (es.map RowEvent.toEvKind)) := by
  apply emit_quiet hm
  intro k hk
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
  cases e <;> trivial

theorem lookup_set (xs : List (ObjId × Obj)) (o q : ObjId) (v : Obj) :
    ((xs.map fun (i, x) => if i == o then (i, v) else (i, x)).find? (·.1 == q)).map (·.2) =
      ((xs.find? (·.1 == q)).map (·.2)).map (fun x => if q = o then v else x) := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨i, x⟩ := pair
    by_cases h : i = q
    · subst i
      by_cases he : q = o <;> simp [he]
    · have miss : (i == q) = false := by simp [h]
      have key : (if i == o then (i, v) else (i, x)).1 = i := by split <;> rfl
      simp only [List.map_cons, List.find?_cons, key, miss]
      exact ih

theorem outstanding_set {o : ObjId} {ob : Obj} (ho : m.obj? o = some ob)
    (v : Obj) (q : ObjId) :
    (m.setObj o v).outstanding q = if q = o then v.handles else m.outstanding q := by
  have h : (m.setObj o v).obj? q = (m.obj? q).map (fun x => if q = o then v else x) :=
    lookup_set m.objects o q v
  unfold Machine.outstanding
  rw [h]
  by_cases he : q = o
  · subst q
    simp [ho]
  · simp [he]

private theorem set_same (hm : ReleaseTrace m) {o : ObjId} {ob : Obj} (ho : m.obj? o = some ob)
    (v : Obj) (hv : v.handles = ob.handles) : ReleaseTrace (m.setObj o v) := by
  refine ⟨hm.1, fun q => ?_, hm.2.2⟩
  rw [outstanding_set ho]
  split
  · subst q
    have h := hm.2.1 o
    simp only [Machine.outstanding, ho, Option.map_some, Option.getD_some] at h
    rw [hv]
    exact h
  · exact hm.2.1 q

/-- Every object already in the table predates the next creation. -/
def bounded (m : Machine P) : Prop :=
  ∀ o ob, (o, ob) ∈ m.objects → o.2 < (m.counts o.1).creations

theorem bounded_set (hb : bounded m) (w : ObjId) (v : Obj) : bounded (m.setObj w v) := by
  intro o ob h
  obtain ⟨⟨i, x⟩, hi, he⟩ := List.mem_map.mp h
  change (if i == w then (i, v) else (i, x)) = (o, ob) at he
  split at he <;> cases he <;> exact hb _ _ hi

private theorem note_claims (as : List Access) (hm : ReleaseTrace m) (hb : bounded m) :
    ReleaseTrace (m.noteClaims as) ∧ bounded (m.noteClaims as) := by
  induction as generalizing m with
  | nil => exact ⟨hm, hb⟩
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    apply ih
    · split <;> (try split) <;> try exact hm
      rename_i ob ho
      exact set_same hm ho { ob with claims := ob.claims + 1 } rfl
    · split <;> (try split) <;> first | exact hb | exact bounded_set hb _ _

theorem lookup_new {α : Type} (xs : List (ObjId × α)) (o q : ObjId) (v : α)
    (hf : ∀ ob, (o, ob) ∉ xs) :
    ((xs ++ [(o, v)]).find? (·.1 == q)).map (·.2) =
      if q = o then some v else (xs.find? (·.1 == q)).map (·.2) := by
  induction xs with
  | nil =>
    by_cases h : q = o
    · simp [h]
    · simp [h, Ne.symm h]
  | cons pair xs ih =>
    obtain ⟨i, x⟩ := pair
    have hne : i ≠ o := by intro h; subst i; exact hf x (by simp)
    have ht := ih (fun ob h => hf ob (List.mem_cons_of_mem _ h))
    by_cases h : i = q
    · subst i
      simp [hne]
    · have miss : (i == q) = false := by simp [h]
      simp only [List.cons_append, List.find?_cons, miss]
      exact ht

private theorem write_ok (hm : ReleaseTrace m) {s : StrandId} {hs : List ObjId} {d : Place} {v : Held}
    (h : lifecycleWrite m s hs d v = .ok m') : ReleaseTrace m' := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
    apply emit_rows
    exact hm
  · cases h

private theorem writes_ok (hm : ReleaseTrace m) {s : StrandId} {hs : List ObjId}
    {ws : List (Place × Held)} (h : writePairs m s hs ws = .ok m') : ReleaseTrace m' := by
  induction ws generalizing m with
  | nil => cases h; exact hm
  | cons pair rest ih =>
    obtain ⟨p, v⟩ := pair
    cases hw : lifecycleWrite m s hs p v with
    | error _ => simp [writePairs, hw] at h
    | ok next =>
      simp only [writePairs, hw] at h
      exact ih (write_ok hm hw) h

/-- Marking events as the host's gives, ends and frees nothing. -/
private theorem mark_ok (hm : ReleaseTrace m) (n : Nat) : ReleaseTrace (m.markHost n) := by
  have kinds := HostCalls.mark_kinds m n
  have count : ∀ p : EvKind → Bool, ((m.markHost n).trace.toList.filter fun e => p e.kind).length =
      (m.trace.toList.filter fun e => p e.kind).length := by
    intro p
    have h := congrArg (fun l : List EvKind => (l.filter p).length) kinds
    simpa only [List.filter_map, List.length_map, Function.comp_def] using h
  refine ⟨hm.1, fun o => ?_, ?_⟩
  · have given : handlesGiven (m.markHost n).trace o = handlesGiven m.trace o := count fun k =>
      match k with
      | .create o' | .share o' | .atomicBegin o' => o' == o
      | _ => false
    have ended : handlesEnded (m.markHost n).trace o = handlesEnded m.trace o := count fun k =>
      match k with
      | .handleEnd o' => o' == o
      | _ => false
    rw [given, ended]
    exact hm.2.1 o
  · have both := HostCalls.mark_map (fun e : Event => (e.strand, e.kind)) (fun _ => rfl) m n
    have at_ : ∀ i : Nat, ((m.markHost n).trace.toList[i]?).map (fun e : Event => (e.strand, e.kind)) =
        (m.trace.toList[i]?).map (fun e : Event => (e.strand, e.kind)) := by
      intro i
      have h := congrArg (fun l : List (StrandId × EvKind) => l[i]?) both
      simpa only [List.getElem?_map] using h
    intro i k e he hf
    have here := at_ i
    rw [he] at here
    obtain ⟨e', found, same⟩ := Option.map_eq_some_iff.mp here.symm
    have same : (e'.strand, e'.kind) = (e.strand, e.kind) := same
    obtain ⟨strand, kind⟩ := Prod.mk.inj same
    obtain ⟨d, a, pos, before, by_, access, consume⟩ := hm.2.2 i k e' found (kind.trans hf)
    have prev := at_ (i - 1)
    rw [before] at prev
    obtain ⟨d', found', same'⟩ := Option.map_eq_some_iff.mp prev
    have same' : (d'.strand, d'.kind) = (d.strand, d.kind) := same'
    obtain ⟨strand', kind'⟩ := Prod.mk.inj same'
    exact ⟨d', a, pos, found', strand'.trans (by_.trans strand), kind'.trans access, consume⟩

private theorem create_ok (hm : ReleaseTrace m) {o : ObjId} (hf : ∀ ob, (o, ob) ∉ m.objects)
    {s : StrandId} {hs : List ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned} {d : Place}
    (h : create m s hs o k w v d = .ok m') : ReleaseTrace m' := by
  unfold create at h
  refine write_ok ?_ h
  let ob : Obj := {kind := k, handles := 1}
  let a : Access := {kind := .write, place := ⟨k.root o, []⟩}
  let x : Machine P := {m with
    store := m.store.setRoot (k.root o) (some (.owned v))
    objects := m.objects ++ [(o, ob)]
    walks := m.walks ++ [(o, w)]}
  change ReleaseTrace (x.emit s [.create o, .access a])
  have hx : x.record = true := hm.1
  simp only [Machine.emit, hx, ite_true]
  refine ⟨rfl, fun q => ?_, ?_⟩
  · have ho : x.obj? q = if q = o then some ob else m.obj? q := lookup_new _ _ _ _ hf
    have eq := hm.2.1 q
    have ht : x.trace = m.trace := rfl
    change handlesEnded _ q + x.outstanding q = handlesGiven _ q
    by_cases he : q = o
    · subst q
      have hn : m.obj? o = none := by
        unfold Machine.obj?
        have hn : m.objects.find? (·.1 == o) = none := by
          apply List.find?_eq_none.mpr
          rintro ⟨i, b⟩ hi
          simp only [beq_iff_eq]
          intro e
          subst i
          exact hf b hi
        rw [hn]
        rfl
      simp [Machine.outstanding, hn, handlesEnded, handlesGiven] at eq
      simp [handlesEnded, handlesGiven, Machine.outstanding, ho, ob, ht, eq]
    · simpa [handlesEnded, handlesGiven, List.filter_cons, Machine.outstanding, ho, ht, he, Ne.symm he] using eq
  · simp only [Array.toList_append]
    apply append_frees hm.2.2
    apply no_free
    simp

private theorem ended_one (hm : ReleaseTrace m) {o : ObjId} {ob : Obj} (ho : m.obj? o = some ob)
    (hn : ob.handles ≠ 0) (s : StrandId) :
    ReleaseTrace ((m.setObj o {ob with handles := ob.handles - 1, ended := ob.ended + 1}).emit s
      [.handleEnd o]) := by
  let v := {ob with handles := ob.handles - 1, ended := ob.ended + 1}
  have hx : (m.setObj o v).record = true := hm.1
  change ReleaseTrace ((m.setObj o v).emit s [.handleEnd o])
  simp only [Machine.emit, hx, ite_true]
  refine ⟨rfl, fun q => ?_, ?_⟩
  · change handlesEnded _ q + (m.setObj o v).outstanding q = handlesGiven _ q
    rw [outstanding_set ho]
    have eq := hm.2.1 q
    have ht : (m.setObj o v).trace = m.trace := rfl
    by_cases he : q = o
    · subst q
      have hcount : m.outstanding o = ob.handles := by simp [Machine.outstanding, ho]
      rw [hcount] at eq
      simp [handlesEnded, handlesGiven, ht, v] at eq ⊢
      omega
    · simpa [handlesEnded, handlesGiven, List.filter_cons, ht, he, Ne.symm he] using eq
  · simp only [Array.toList_append]
    apply append_frees hm.2.2
    apply no_free
    simp

/-- A share and the begin of an atomic statement each give one handle, which
the object's count and the trace both take. -/
private theorem given_one (hm : ReleaseTrace m) {o : ObjId} {ob : Obj} (ho : m.obj? o = some ob)
    (s : StrandId) {k : EvKind} (hk : k = .share o ∨ k = .atomicBegin o) :
    ReleaseTrace ((m.setObj o {ob with handles := ob.handles + 1}).emit s [k]) := by
  let v := {ob with handles := ob.handles + 1}
  have hx : (m.setObj o v).record = true := hm.1
  change ReleaseTrace ((m.setObj o v).emit s [k])
  simp only [Machine.emit, hx, ite_true]
  refine ⟨rfl, fun q => ?_, ?_⟩
  · change handlesEnded _ q + (m.setObj o v).outstanding q = handlesGiven _ q
    rw [outstanding_set ho]
    have eq := hm.2.1 q
    have ht : (m.setObj o v).trace = m.trace := rfl
    by_cases he : q = o
    · subst q
      have hcount : m.outstanding o = ob.handles := by simp [Machine.outstanding, ho]
      rw [hcount] at eq
      rcases hk with rfl | rfl
      · simp [handlesEnded, handlesGiven, ht, v] at eq ⊢
        omega
      · simp [handlesEnded, handlesGiven, ht, v] at eq ⊢
        omega
    · rcases hk with rfl | rfl
      · simpa [handlesEnded, handlesGiven, List.filter_cons, ht, he, Ne.symm he] using eq
      · simpa [handlesEnded, handlesGiven, List.filter_cons, ht, he, Ne.symm he] using eq
  · simp only [Array.toList_append]
    apply append_frees hm.2.2
    apply no_free
    rcases hk with rfl | rfl <;> simp

private theorem share_ok (hm : ReleaseTrace m) {s : StrandId} {hs : List ObjId} {o : ObjId} {d : Place}
    (h : share m s hs o d = .ok m') : ReleaseTrace m' := by
  simp only [share] at h
  split at h
  · rename_i ob ho
    split at h
    · exact write_ok (given_one hm ho s (.inl rfl)) h
    · cases h
  · cases h

private theorem begin_ok (hm : ReleaseTrace m) {s : StrandId} {o : ObjId}
    (h : beginStatement m s o = .ok m') : ReleaseTrace m' := by
  simp only [beginStatement] at h
  split at h
  · rename_i ob ho
    split at h
    · cases h
      exact given_one hm ho s (.inr rfl)
    · cases h
  · cases h

private theorem begins_ok (hm : ReleaseTrace m) {s : StrandId} {os : List ObjId}
    (h : beginStatements m s os = .ok m') : ReleaseTrace m' :=
  beginStatements_keeps (R := ReleaseTrace) (fun _ kept one => begin_ok kept one) hm h

private theorem end_one (hm : ReleaseTrace m) {s : StrandId} {o : ObjId} {r : Option Place} {p : List Pending}
    (h : endHandle m s o r = .ok (m', p)) : ReleaseTrace m' := by
  simp only [endHandle] at h
  split at h
  · cases h
  · rename_i ob ho
    split at h
    · cases h
    · rename_i hn
      have he := ended_one hm ho (by simpa using hn) s
      split at h <;> cases h <;> exact he

private theorem end_many (hm : ReleaseTrace m) {s : StrandId} {os : List ObjId} {p : List Pending}
    (h : endHandles m s os = .ok (m', p)) : ReleaseTrace m' := by
  induction os generalizing m m' p with
  | nil => cases h; exact hm
  | cons o os ih =>
    cases h1 : endHandle m s o none with
    | error _ => simp [endHandles, h1] at h
    | ok r =>
      obtain ⟨m1, p1⟩ := r
      cases h2 : endHandles m1 s os with
      | error _ => simp [endHandles, h1, h2] at h
      | ok r =>
        obtain ⟨m2, p2⟩ := r
        simp only [endHandles, h1, h2] at h
        cases h
        exact ih (end_one hm h1) h2

private theorem complete_ok {s : StrandId} : ∀ (os : List ObjId) {m m' : Machine P} {p : List Pending},
    ReleaseTrace m → completeStatement m s os = .ok (m', p) → ReleaseTrace m'
  | [], _, _, _, hm, h => by cases h; exact hm
  | o :: os, m, m', p, hm, h => by
    simp only [completeStatement] at h
    split at h
    · cases h
    · rename_i m1 p1 h1
      split at h
      · cases h
      · rename_i m2 p2 h2
        cases h
        exact complete_ok os (end_one (emit_quiet hm s [.atomicEnd o] (by simp [quiet])) h1) h2

private theorem results_ok {s : StrandId} {r : StrandReach} : ∀ (ids : List StrandId) {m m' : Machine P},
    ReleaseTrace m → joinResults m s r ids = .ok m' → ReleaseTrace m'
  | [], _, _, hm, h => by simp only [joinResults] at h; cases h; exact hm
  | i :: ids, m, m', hm, h => by
    simp only [joinResults] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact results_ok ids hm h
      | (rename_i hw; exact results_ok ids (write_ok hm hw) h)

private theorem consume_free (hm : ReleaseTrace m) (s : StrandId) (p : Place) (n : Nat) :
    ReleaseTrace ((m.emit s [.access {kind := .consume, place := p}]).emit s [.free n]) := by
  have hr := hm.1
  simp only [Machine.emit, hr, ite_true]
  refine ⟨rfl, fun q => ?_, ?_⟩
  · change handlesEnded _ q + m.outstanding q = handlesGiven _ q
    simpa [handlesEnded, handlesGiven, List.filter_cons] using hm.2.1 q
  · simp only [Array.toList_append, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    apply append_frees hm.2.2
    intro i k e h hk
    match i with
    | 0 => simp at h; subst e; cases hk
    | 1 => simp at h; subst e; exact ⟨_, _, by decide, rfl, rfl, rfl, rfl⟩
    | i + 2 => simp at h

private theorem release_ok (hm : ReleaseTrace m) {s : StrandId} {p : Place} {w : Owned → List ObjId}
    {ps : List Pending} (h : release w m s p = .ok (m', ps)) : ReleaseTrace m' := by
  simp only [release] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; apply emit_quiet; exact hm; simp [quiet])
    | (refine end_many ?_ h; apply consume_free; exact hm)
    | (refine end_many ?_ h; apply emit_quiet; exact hm; simp [quiet])

private theorem close_ok (hm : ReleaseTrace m) {s : StrandId} {hs : List ObjId} {p d : Place}
    {ps : List Pending} (h : Kernel.close m s hs p d = .ok (m', ps)) : ReleaseTrace m' := by
  simp only [Kernel.close] at h
  split at h
  · refine end_one ?_ h
    apply emit_quiet
    · exact hm
    · simp [quiet]
  · cases h
  · cases h

private theorem life_ok (hm : ReleaseTrace m) {s : StrandId} {o : ObjId} {r : Option Place}
    {ps : List Pending} (h : endOfLife m s o r = .ok (m', ps)) : ReleaseTrace m' := by
  simp only [endOfLife] at h
  split at h
  · cases h
  · rename_i ob ho
    split at h
    · cases h
    · have ht := emit_quiet (set_same hm ho {ob with live := false} rfl) s
        [.endOfLife o r.isSome] (by simp [quiet])
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact ht)
        | (cases h; apply emit_quiet; exact ht; simp [quiet])

private theorem pending_ok (hm : ReleaseTrace m) {st : Strand P} {p : Pending} {e : List Effect}
    (h : pendingStep m st p = .next m' e) : ReleaseTrace m' := by
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨m2, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      exact release_ok (m' := m2) hm hr
  | endOfLife o recv =>
    cases hr : endOfLife m st.id o recv with
    | error err => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨m2, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      exact life_ok (m' := m2) hm hr
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      exact emit_quiet hm st.id (activationEnd m act)
        (by
          intro k hk
          obtain ⟨_, rfl⟩ := activationEnd_scope hk
          simp [quiet])

private theorem bind_quiet (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, quiet k := by
  intro k hk
  obtain ⟨⟨x, v⟩, _, he⟩ := List.mem_filterMap.mp hk
  cases v <;> simp [Held.targets] at he <;> subst k <;> trivial

private theorem set_ok (hm : ReleaseTrace m) (st : Strand P) : ReleaseTrace (m.setStrand st) := hm

/-- Reading and consuming the temporary guard result does not end a
handle. Retiring the private numbering leaves the object table and
the entire release trace in place. -/
private theorem resume_ok (hm : ReleaseTrace m) {st : Strand P} {order : List StrandId}
    {eff e : List Effect} {ds : List Place}
    (h : resumeCaller order eff m st ds = .next m' e) : ReleaseTrace m' := by
  unfold resumeCaller at h
  split at h
  · rename_i a active
    split at h
    · split at h <;> try contradiction
      unfold finishGuard at h
      split at h
      · cases h
      · rename_i answer reads evaluated
        let cleared := { m with store := m.store.setRoot a.result none }
        have cut := emit_quiet (m := cleared) hm st.id (a.resultEvents reads) (by
          intro k hk
          rcases List.mem_append.mp hk with access | cleanup
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp access
            trivial
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at cleanup
            rcases cleanup with rfl | rfl <;> trivial)
        simp only [settleGuard] at h
        split at h
        · cases h
          exact set_ok (emit_quiet cut st.id (a.header.effects a.target) (by
            intro k hk
            obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of hk
            trivial)) _
        · split at h
          · cases h
            exact cut
          · cases h
    · cases h
      exact hm
  · cases h
    exact hm

/-- A step a realized row ends with, concurrent or not, keeps the balance. -/
private theorem control_ok (hm : ReleaseTrace m) (hb : bounded m) {env : Env} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff e : List Effect} (hc : (ctl.realizable || ctl.concurrent) = true)
    (h : applyControl env m st f callers ctl accs eff = .next m' e) : ReleaseTrace m' := by
  cases ctl
  case goto =>
    simp only [applyControl] at h
    cases h
    exact hm
  case call entry args dest resume =>
    simp only [applyControl] at h
    cases h
    let act : ActId := (f.origin, (m.counts f.origin).acts)
    exact emit_quiet (m := {m with store := bindArgs m.store act args}) hm st.id _ (bind_quiet act args)
  case tail entry args rel =>
    simp only [applyControl] at h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    let act : ActId := (f.origin, (m.counts f.origin).acts)
    exact emit_quiet (m := {m with store := bindArgs m.store act args}) hm st.id _ (bind_quiet act args)
  case ret r =>
    have ht := emit_quiet hm st.id (activationEnd m f.act)
      (by
        intro k hk
        obtain ⟨_, rfl⟩ := activationEnd_scope hk
        simp [quiet])
    cases callers <;> simp only [applyControl] at h
    all_goals repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact hm)
      | (cases h; exact ht)
      | (cases h
         show ReleaseTrace (m.lastReturn st.id f.act)
         rcases Machine.lastReturn_cases m st.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
         · exact hm
         · exact ht)
      | (cases h; apply emit_quiet; exact hm; simp [quiet])
      | (rename_i hw; have hwr := write_ok hm hw; cases h; exact hwr)
      | (rename_i _ hw; have hwr := writes_ok (by exact ht) hw; exact resume_ok hwr h)
  case scopeExit ends rel n =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact hm)
      | (cases h; exact emit_quiet hm st.id [.scopeEnd (ends.map (Root.binding f.act))] (by simp [quiet]))
  case create k w v d n =>
    have hf : ∀ ob, ((f.origin, (m.counts f.origin).creations), ob) ∉ m.objects :=
      fun ob ho => Nat.lt_irrefl _ (hb _ ob ho)
    simp only [applyControl] at h
    split at h
    · rename_i m2 hr
      cases h
      exact create_ok (m' := m2) hm hf hr
    · cases h
  case start entry args dest n walk =>
    simp only [applyControl] at h
    cases h
    refine set_ok (emit_quiet ?_ _ _ ?_) _
    · exact hm
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · trivial
      · exact bind_quiet _ _ k hk
  case join n =>
    simp only [applyControl] at h
    cases h
    exact hm
  case joinOne dest n =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact hm
    · cases h
  case share o dest n =>
    simp only [applyControl] at h
    split at h
    · rename_i m2 hr
      cases h
      exact share_ok (m' := m2) hm hr
    · cases h
  case close handle dest n =>
    simp only [applyControl] at h
    split at h
    · rename_i m2 pend hr
      cases h
      exact close_ok (m' := m2) hm hr
    · cases h
  case atomicBegin o hd n =>
    simp only [applyControl] at h
    split at h
    · cases h
    · split at h
      · rename_i m2 hr
        cases h
        exact begins_ok (m' := m2) hm hr
      · cases h
  case atomicEnd n =>
    simp only [applyControl] at h
    split at h
    · rename_i m2 pend hr
      cases h
      exact complete_ok (m' := m2) _ hm hr
    · cases h
  case input dest n =>
    simp only [applyControl] at h
    split at h
    · rename_i written
      cases h
      have next := write_ok hm written
      exact next
    · cases h
  case host name args waits dest writes n =>
    simp only [applyControl] at h
    cases waits with
    | true =>
      simp only [↓reduceIte] at h
      split at h
      · cases h
      · cases h
        refine set_ok (emit_quiet ?_ _ _ (by simp [quiet])) _
        exact hm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i first
        split at h
        · rename_i second
          cases h
          refine set_ok (write_ok (writes_ok (emit_quiet ?_ _ _ (by simp [quiet])) first) second) _
          exact hm
        · cases h
  case endExecution name args status dest =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      have next := emit_quiet (m := { m with ended := some [status] }) hm st.id
        [.hostCall name args (m.counts f.origin).hostCalls, .ended] (by simp [quiet])
      exact next
  all_goals simp [Control.realizable, Control.concurrent] at hc

/-- The joining step of a strand emits the joins, writes the results and ends
the joined activations. -/
private theorem joining_ok (hm : ReleaseTrace m) {C : Type} [Code C P] {c : C} {env : Env} {s : StrandId}
    {st : Strand P} {e : List Effect} {ids : List StrandId} {next : P} (hend : m.ended = none)
    (hs : m.strand? s = some st) (hc : st.completed = false) (hx : m.exhausted env = false)
    (hp : st.pending = []) (hmode : st.mode = .joining ids [] next)
    (h : stepStrand c env m s = .next m' e) : ReleaseTrace m' := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hmode, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · rename_i m₃ h₃
    simp only [reduceCells_nil] at h₃
    cases h₃
    split at h
    · rename_i m₄ h₄
      cases h
      have ht := results_ok ids (emit_quiet hm s (ids.map EvKind.join) (by
        intro k hk
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
        trivial)) h₄
      have last : ReleaseTrace (m₄.emit s ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd m₄))) := by
        refine emit_quiet ht s _ ?_
        intro k hk
        obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hk
        obtain ⟨_, rfl⟩ := activationEnd_scope ha
        trivial
      exact last
    · cases h
  · cases h

/-- A step of a waiting atomic statement reads a word, tries its guard again
or takes effect: it gives and ends no handle. -/
private theorem atomic_ok (hm : ReleaseTrace m) {st : Strand P} {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : P} {e : List Effect}
    (h : atomicStep m st o hd seen next = .next m' e) : ReleaseTrace m' := by
  simp only [atomicStep] at h
  split at h
  · split at h
    · cases h
      exact set_ok (emit_quiet hm _ _ (by simp [quiet])) _
    · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            exact hm
      · split at h
        · cases h
        · cases h
          refine set_ok (emit_quiet hm _ _ ?_) _
          intro k hk
          rcases List.mem_append.mp hk with hk | hk
          · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of hk
            trivial
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
            trivial
        · split at h
          · cases h
            exact hm
          · cases h

private theorem after_row (hm : ReleaseTrace m) (hb : bounded m) (s : StrandId) (store : Store)
    (evs : List RowEvent) (w : WindowStamp) :
    let next := (({m with store} : Machine P).emit s (w.kinds evs)).noteClaims (RowEvent.accesses evs)
    ReleaseTrace next ∧ bounded next := by
  have ht := emit_quiet (m := {m with store}) hm s (w.kinds evs) (by
    intro k hk
    rcases List.mem_append.mp hk with row | boundary
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp row
      cases e <;> trivial
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp boundary
      trivial)
  refine note_claims _ ht ?_
  unfold Machine.emit
  split <;> exact hb

/-- Every prefix of a realized execution, of any interleaving of its strands,
has the balance and the free predecessor property.
Well-formedness supplies freshness at creation. -/
theorem of_reaches (hWF : SeqRun.MachinesWellFormed) {C Ty : Type} [Code C P] [DecidableEq Ty]
    {R : SeqRun C P Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over)
    (hr : R.At m)
    (past : ∀ u, R.StrictlyBefore m u → on u := by realized_past) : ReleaseTrace m := by
  refine hr.invariant_past (on := on) ReleaseTrace ?_ ?_ past
  · refine ⟨rfl, fun o => ?_, no_free fun e he n => ?_⟩
    · rw [start_ended, start_given, Nat.zero_add]
    · obtain ⟨_, _, _, ⟨_, _, _, k | k⟩ | ⟨_, _, _, _, _, k⟩⟩ := Machine.start_event he <;> rw [k] <;> simp
  · intro m m' src hrm here past hm hstep
    cases hrm.steps hstep with
    | @shift sid _ sh =>
      have same : ∀ ks o, (m.emit sid ks).outstanding o = m.outstanding o := by
        intro ks o
        unfold Machine.emit
        split <;> rfl
      refine ⟨sh.same.2.2.1.trans hm.1, ?_⟩
      have out : m'.outstanding = m.outstanding := by
        funext o
        simp only [Machine.outstanding, Machine.obj?, sh.same.1]
      rw [out]
      rcases sh.begun with ⟨_, trace⟩ | ⟨args, _, _, _, _, _, _, trace⟩ | ⟨_, _, _, _, trace⟩
      · rw [trace]
        exact hm.2
      · have next := emit_quiet hm sid _ (bind_quiet sh.next args)
        rw [trace]
        exact ⟨fun o => by rw [← same (bindEvents sh.next args) o]; exact next.2.1 o, next.2.2⟩
      · have next := emit_quiet hm sid (activationEnd m sh.last) (by
          intro k hk
          obtain ⟨_, rfl⟩ := activationEnd_scope hk
          simp [quiet])
        rw [trace]
        exact ⟨fun o => by rw [← same (activationEnd m sh.last) o]; exact next.2.1 o, next.2.2⟩
    | honest hstep => ?_
    have shape := reached_strands hreal hrm
    cases src with
    | host s =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, made, rfl⟩ := Strands.stepAt_host hstep
      obtain ⟨_, written, rfl⟩ := HostCalls.produce_step made
      have next := mark_ok (writes_ok (emit_quiet hm s _ (by simp [quiet])) written) m.trace.size
      exact next
    | terminate =>
      obtain ⟨status, _, hrec, _, hobjs, _, _, ht⟩ := stepAt_terminate hstep
      refine ⟨hrec.trans hm.1, fun o => ?_, ?_⟩
      · have ho : m'.outstanding o = m.outstanding o := by
          simp only [Machine.outstanding, Machine.obj?, hobjs]
        rw [ht hm.1, ho]
        simpa [handlesEnded, handlesGiven, Array.toList_push, List.filter_cons] using hm.2.1 o
      · rw [ht hm.1, Array.toList_push]
        apply append_frees hm.2.2
        apply no_free
        simp
    | strand s =>
      change stepBy R.code R.env m s = some m' at hstep
      obtain ⟨m'', e, hss⟩ := stepBy_next hstep
      have hm' : m' = commit m'' e := by
        unfold stepBy at hstep
        simp only [hss] at hstep
        split at hstep
        · exact (Option.some.inj hstep).symm
        · cases hstep
      subst hm'
      change ReleaseTrace m''
      obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
      have hshape := shape.2.2 st (List.mem_of_find?_eq_some hs)
      cases hp : st.pending with
      | cons p rest =>
        rw [stepStrand_pending hend hs hcomp hexh hp] at hss
        exact pending_ok hm hss
      | nil =>
        rcases hshape.mode with hxm | ⟨_, _, _, _, _, hmode, _⟩ | ⟨_, _, _, _, _, _, _, hmode, _, _⟩ |
            ⟨_, _, _, _, _, _, _, hmode⟩
        · rw [stepStrand_row hend hs hcomp hexh hp hxm] at hss
          have hreach : ({st with steps := st.steps + 1} : Strand P).reach = st.reach := rfl
          unfold rowStep at hss
          rw [hreach] at hss
          cases hfr : st.frames with
          | nil => simp [hfr] at hss
          | cons f callers =>
            cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
            | stuck why => simp [hfr, hex] at hss
            | ok store evs ctl =>
              have hrun : R.Running m s st f := ⟨⟨hrm, hrm.busy_row hex, hrm.calm hexh⟩, hend, hs, hp, hxm, callers, hfr⟩
              have admitted := admitted_control hreal hrun hex
              simp only [hfr, hex] at hss
              have hb : bounded m := (hWF _ _ _ R m hrm).2.2.2.2.1
              obtain ⟨ht, hb'⟩ := after_row hm hb st.id store evs
                (rowStamp R.code m store st f callers ctl)
              exact control_ok ht hb' admitted hss
        · exact joining_ok hm hend hs hcomp hexh hp hmode hss
        · simp only [stepStrand, hend, hs, hcomp, hexh, hp, hmode, Bool.false_eq_true, ↓reduceIte] at hss
          exact atomic_ok hm hss
        · obtain ⟨_, _, _, written, rfl⟩ := HostCalls.resume_step hend hs hcomp hexh hp hmode hss
          exact set_ok (write_ok (emit_quiet hm s _ (by simp [quiet])) written) _

/-- Clause 1 holds even before the release walk and pending work finish. -/
theorem ended_le (h : ReleaseTrace m) (o : ObjId) : handlesEnded m.trace o ≤ handlesGiven m.trace o :=
  Nat.le.intro (h.2.1 o)

/-- Clause 3 uses the indices of the actual trace array. -/
theorem free (h : ReleaseTrace m) (i n : Nat) (e : Event) (he : m.trace[i]? = some e)
    (hf : e.kind = .free n) :
    ∃ (d : Event) (a : Access), 0 < i ∧ m.trace[i - 1]? = some d ∧ d.strand = e.strand ∧
      d.kind = .access a ∧ a.kind = .consume := by
  simpa using h.2.2 i n e (by simpa using he) hf

end ReleaseTrace

/-! ## The three remaining parts of block H -/

namespace SeqRun

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty)

/-- The frame invariant `allAgree_of_reached` gives, beside the second, available
at every prefix before the concurrency proof uses the handle count. -/
def ReachableFrames : Prop := ∀ m, R.Reached m → R.AllAgree m

/-- The scope and return part proves both clauses on the row result. -/
def ScopeAndReturn : Prop :=
  SeqRun.MachinesWellFormed → RowEventsAgree → EdgeKeepsAgreement → R.ReachableFrames →
  R.RowsKeepHandles → R.ExitsWalkTheirType → programReleasesOwners R.tc R.pr R.prog = true →
  R.ReturnedCopiesOwnNothing →
  ∀ m, R.premises m → R.OwnersReleasedAtRows m

/-- The independent count for `StepsFaithful.counted`. Part L2 owes the
handle premises of the rows and their walks; the one on the host's values is
`HostValuesHoldNoHandle`. The proof can use agreement at each passed machine via
the first conjunct of `PassesThrough`, without assuming race freedom. -/
def CountHandles : Prop :=
  SeqRun.MachinesWellFormed → RowEventsAgree → EdgeKeepsAgreement → R.ReachableFrames →
  R.RowsKeepHandles → R.HostValuesHoldNoHandle → R.ExitsWalkTheirType → R.StartsWalkTheirType → ∀ m, R.Reached m →
    ∀ m₀, R.PassesThrough m m₀ → HandlesCountedIn m₀

/-- The terminal part can use the row result before a return and the count
throughout the run. The balance gives equality for an object no state holds a
handle of, including one whose lifetime has ended. -/
def TerminalHandles : Prop :=
  SeqRun.MachinesWellFormed → RowEventsAgree → EdgeKeepsAgreement → R.ReachableFrames →
  R.RowsKeepHandles → R.HostValuesHoldNoHandle → R.ExitsWalkTheirType → R.StartsWalkTheirType →
  programReleasesOwners R.tc R.pr R.prog = true → R.ReturnedCopiesOwnNothing → R.MembersEnded →
  (∀ m, R.premises m → R.OwnersReleasedAtRows m) →
  ∀ m, R.premises m → ReleaseTrace m →
    (∀ m₀, R.PassesThrough m m₀ → HandlesCountedIn m₀) →
    HandlesEndedOrKept (Code.entryStart (P := P) R.code) m

end SeqRun

end Kernel
