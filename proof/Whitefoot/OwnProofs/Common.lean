module

public import Whitefoot.OwnProofs.Runs
public import Whitefoot.OwnProofs.NodeAcceptance
public import Whitefoot.OwnProofs.StaticAccesses

/-!
# What the proofs of part L4 share

Lemmas each block of part L4's proofs reads: an invariant of every machine a
run reaches, proved one step at a time from the start (`reaches_invariant`);
the controls a realized step ends with (`Control.realizable`, and
`Control.concurrent` for a start or a join), the only ones `controlMatches`
admits; the parts of a realized step (`stepRealizes_ok`); the step clause
`RealizesProgram` gives at a running frame (`realizes_at`, `joins_at`); and
the analysis's state at a node (`Realized.stateAt_of`).
The store's and a row's lemmas are in `Store.lean`. Every machine a realized
run of a sequential program reaches has one strand, in
the mode that runs rows or waiting on the host, each of whose frames has a
function (`reached_shape`, `OwnProofs/Strands.lean`, a corollary of the shape of
every strand of any realized run, `reached_strands`). What the start's store
holds is `StartStore.lean`'s; that no step changes the named constants' roots
is `ConstantsKept.lean`'s.
-/

@[expose] public section


namespace Kernel

/-- The selected address and its edit typing in the placed branch of
`accessHeld`, independent of the crossing and storage checks. -/
theorem heldAddressParts {member typed crossing stored : Bool}
    (h : (member && typed && crossing && stored) = true) :
    member = true ∧ typed = true :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

/-- Address evidence for a handle read, before looking up the result. -/
theorem heldHandle {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {now : Store} {rt : Root → Option Ty}
    {p : RPlace Ty} {sel : Sel} {q : Place} {member typed prior stored : Bool}
    (h : (member && typed && (prior && handleAddress c now rt p sel q) && stored) = true) :
    sel = .one q ∧ ∃ t, c.body.placeTy c.tc p = some t ∧ c.tc.handle t = true ∧
      RowEdit.addressTy c.tc now rt q = some t := by
  have addr := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2).2
  cases sel with
  | elems _ _ => cases addr
  | one w =>
    simp only [handleAddress, Bool.and_eq_true, beq_iff_eq] at addr
    obtain ⟨rfl, check⟩ := addr
    refine ⟨rfl, ?_⟩
    cases decl : c.body.placeTy c.tc p with
    | none => simp [decl] at check
    | some t =>
      refine ⟨t, rfl, ?_⟩
      simpa [decl] using check

variable {kw : ReadWidths}

/-- The nested walk runs at the moved field's position. Its members and
the siblings on either side account for the whole walk. -/
theorem mem_sibling_walk {α : Type} {a : α} {xs ys : List α} {i : Nat} :
    a ∈ xs.take i ++ ys ++ xs.drop i ↔ a ∈ xs ∨ a ∈ ys := by
  have h : a ∈ xs ↔ a ∈ xs.take i ∨ a ∈ xs.drop i := by
    rw [← List.mem_append, List.take_append_drop]
  simp only [List.mem_append]
  rw [h]
  grind

/-- The bindings of a statement are its target's and those beside it. -/
theorem AtomicHead.mem_named {Ty : Type} {g : AtomicHead Ty} {x : String} {h : RPlace Ty} {y : String × RPlace Ty} :
    y ∈ g.named x h ↔ y = (x, h) ∨ y ∈ g.beside := by
  have whole : y ∈ g.beside ↔ y ∈ g.beside.take g.before ∨ y ∈ g.beside.drop g.before := by
    rw [← List.mem_append, List.take_append_drop]
  unfold AtomicHead.named
  rw [whole, List.mem_append, List.mem_cons]
  constructor
  · rintro (left | rfl | right)
    · exact .inr (.inl left)
    · exact .inl rfl
    · exact .inr (.inr right)
  · rintro (rfl | left | right)
    · exact .inr (.inl rfl)
    · exact .inl left
    · exact .inr (.inr right)

theorem AtomicHead.target_named {Ty : Type} (g : AtomicHead Ty) (x : String) (h : RPlace Ty) :
    (x, h) ∈ g.named x h :=
  AtomicHead.mem_named.mpr (.inl rfl)

theorem Ev.target_begun {Ty : Type} (x : String) (h : RPlace Ty) (g : AtomicHead Ty) :
    x ∈ (Ev.atomicBegin x h g).begun :=
  List.mem_map.mpr ⟨_, g.target_named x h, rfl⟩

/-- An event that begins a statement with some binding is a begin. -/
theorem Ev.begin_of_begun {Ty : Type} {e : Ev Ty} {y : String} (hy : y ∈ e.begun) :
    ∃ x h g q, e = .atomicBegin x h g ∧ (y, q) ∈ g.named x h := by
  cases e with
  | atomicBegin x h g =>
    obtain ⟨⟨z, q⟩, mem, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, h, g, q, rfl, mem⟩
  | _ => simp [Ev.begun] at hy

/-- A binding is one of a body's atomic statements' where an event of a node
begins one with it. -/
theorem Body.mem_atomicBinders {Ty : Type} {b : Body Ty} {y : String} :
    y ∈ b.atomicBinders ↔ ∃ node ∈ b.nodes, ∃ e ∈ node.evs, y ∈ e.begun := by
  unfold Body.atomicBinders
  simp only [List.mem_flatMap]

theorem mem_freshObjects {o : ObjId} : ∀ {os seen : List ObjId}, o ∈ freshObjects seen os ↔ o ∈ os ∧ o ∉ seen
  | [], seen => by simp [freshObjects]
  | p :: os, seen => by
    simp only [freshObjects]
    by_cases old : seen.contains p = true
    · rw [ite_eq_left old, mem_freshObjects, List.mem_cons]
      refine ⟨fun h => ⟨.inr h.1, h.2⟩, fun h => ⟨h.1.resolve_left fun eq => h.2 ?_, h.2⟩⟩
      rw [eq]
      exact List.contains_iff_mem.mp old
    · have new : p ∉ seen := fun mem => old (List.contains_iff_mem.mpr mem)
      rw [ite_eq_right old, List.mem_cons, mem_freshObjects, List.mem_cons, List.mem_cons]
      constructor
      · rintro (rfl | ⟨mem, out⟩)
        · exact ⟨.inl rfl, new⟩
        · exact ⟨.inr mem, fun h => out (.inr h)⟩
      · rintro ⟨here, out⟩
        by_cases eq : o = p
        · exact .inl eq
        · exact .inr ⟨here.resolve_left eq, fun h => h.elim eq out⟩

/-- The objects a statement holds are its target and those beside it. -/
theorem Atomic.mem_held {h : Atomic} {o i : ObjId} : i ∈ h.held o ↔ i = o ∨ i ∈ h.beside := by
  unfold Atomic.held
  rw [List.mem_cons, mem_freshObjects, List.mem_singleton]
  constructor
  · rintro (eq | ⟨mem, _⟩)
    · exact .inl eq
    · exact .inr mem
  · rintro (eq | mem)
    · exact .inl eq
    · by_cases eq : i = o
      · exact .inl eq
      · exact .inr ⟨mem, eq⟩

/-- Each member of a list has its fellow in a list of the same length. -/
theorem zip_of_left {α β : Type} {as : List α} {bs : List β} (len : as.length = bs.length) {a : α} (mem : a ∈ as) :
    ∃ b ∈ bs, (a, b) ∈ as.zip bs := by
  induction as generalizing bs with
  | nil => cases mem
  | cons a' as ih =>
    cases bs with
    | nil => cases len
    | cons b bs =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨b, List.mem_cons_self, List.mem_cons_self⟩
      · obtain ⟨c, hc, both⟩ := ih (Nat.succ.inj len) mem
        exact ⟨c, List.mem_cons_of_mem _ hc, List.mem_cons_of_mem _ both⟩

theorem zip_of_right {α β : Type} {as : List α} {bs : List β} (len : as.length = bs.length) {b : β} (mem : b ∈ bs) :
    ∃ a ∈ as, (a, b) ∈ as.zip bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => cases mem
    | cons _ _ => cases len
  | cons a as ih =>
    cases bs with
    | nil => cases mem
    | cons b' bs =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨a, List.mem_cons_self, List.mem_cons_self⟩
      · obtain ⟨c, hc, both⟩ := ih (Nat.succ.inj len) mem
        exact ⟨c, List.mem_cons_of_mem _ hc, List.mem_cons_of_mem _ both⟩

theorem Ev.mem_begun {Ty : Type} {x : String} {h : RPlace Ty} {g : AtomicHead Ty} {y : String} :
    y ∈ (Ev.atomicBegin x h g).begun ↔ y = x ∨ ∃ q, (y, q) ∈ g.beside := by
  constructor
  · intro mem
    obtain ⟨⟨z, q⟩, named, rfl⟩ := List.mem_map.mp mem
    rcases AtomicHead.mem_named.mp named with same | beside
    · exact .inl (Prod.mk.inj same).1
    · exact .inr ⟨q, beside⟩
  · rintro (rfl | ⟨q, beside⟩)
    · exact Ev.target_begun _ h g
    · exact List.mem_map.mpr ⟨(y, q), AtomicHead.mem_named.mpr (.inr beside), rfl⟩

/-- An event that is no begin begins no statement with any binding. -/
theorem Ev.not_begun {Ty : Type} {e : Ev Ty} (plain : ∀ x h g, e ≠ .atomicBegin x h g) (y : String) :
    y ∉ e.begun := by
  intro mem
  obtain ⟨x, h, g, _, eq, _⟩ := Ev.begin_of_begun mem
  exact plain x h g eq

/-- The names an event begins a statement with are names it has. -/
theorem Ev.begun_names {Ty : Type} {e : Ev Ty} {y : String} (hy : y ∈ e.begun) : y ∈ e.names := by
  obtain ⟨x, h, g, q, rfl, mem⟩ := Ev.begin_of_begun hy
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(y, q), mem, List.mem_cons_self⟩)

/-- Each binding a typed begin names is declared a reference to the state type
of its handle. -/
theorem Ev.begun_typed {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn : Nat}
    {b : Body Ty} {x : String} {h : RPlace Ty} {g : AtomicHead Ty}
    (typed : evTyped tc prog fn b (.atomicBegin x h g) = true) {y : String} {q : RPlace Ty}
    (mem : (y, q) ∈ g.named x h) :
    ∃ t th, b.decl? y = some (t, .ref) ∧ b.placeTy tc q = some th ∧ tc.handle th = true ∧
      tc.state th = some t := by
  simp only [evTyped, Bool.and_eq_true] at typed
  have here : (match b.decl? y, b.placeTy tc q with
      | some (tx, .ref), some th => tc.handle th && tc.state th == some tx
      | _, _ => false) = true := List.all_eq_true.mp typed.1.1 _ mem
  split at here
  · rename_i t th hd hp
    simp only [Bool.and_eq_true, beq_iff_eq] at here
    exact ⟨t, th, hd, hp, here.1, here.2⟩
  · cases here

/-- Members of a list whose images hold a common element are one where no
element lies in two of the images. -/
theorem flatMap_member_unique {α β : Type} {l : List α} {f : α → List β} (nd : (l.flatMap f).Nodup) {a c : α}
    (ha : a ∈ l) (hc : c ∈ l) {x : β} (hx : x ∈ f a) (hy : x ∈ f c) : a = c := by
  induction l with
  | nil => cases ha
  | cons z zs ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨_, rest, apart⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp ha with ea | ha' <;> rcases List.mem_cons.mp hc with ec | hc'
    · exact ea.trans ec.symm
    · exact (apart x (ea ▸ hx) x (List.mem_flatMap.mpr ⟨c, hc', hy⟩) rfl).elim
    · exact (apart x (ec ▸ hy) x (List.mem_flatMap.mpr ⟨a, ha', hx⟩) rfl).elim
    · exact ih rest ha' hc'

theorem flatMap_member_nodup {α β : Type} {l : List α} {f : α → List β} (nd : (l.flatMap f).Nodup) {a : α}
    (ha : a ∈ l) : (f a).Nodup := by
  induction l with
  | nil => cases ha
  | cons z zs ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨here, rest, _⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp ha with rfl | ha
    · exact here
    · exact ih rest ha

theorem Body.target_binder {Ty : Type} (b : Body Ty) (x : String) : x ∈ b.statementBinders x :=
  List.mem_cons_self

theorem Body.mem_statementBinders {Ty : Type} {b : Body Ty} {x y : String} :
    y ∈ b.statementBinders x ↔
      y = x ∨ ∃ node ∈ b.nodes, ∃ h g, Ev.atomicBegin x h g ∈ node.evs ∧ ∃ q, (y, q) ∈ g.beside := by
  unfold Body.statementBinders
  rw [List.mem_cons]
  refine or_congr_right ⟨fun mem => ?_, ?_⟩
  · obtain ⟨node, hn, mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨e, he, mem⟩ := List.mem_flatMap.mp mem
    cases e with
    | atomicBegin z h g =>
      have named : y ∈ (if z == x then g.beside.map (·.1) else []) := mem
      by_cases same : z = x
      · subst same
        rw [ite_eq_left (beq_self_eq_true z)] at named
        obtain ⟨⟨w, q⟩, beside, rfl⟩ := List.mem_map.mp named
        exact ⟨node, hn, h, g, he, q, beside⟩
      · rw [ite_eq_right fun eq => same (beq_iff_eq.mp eq)] at named
        exact (List.not_mem_nil named).elim
    | _ => simp at mem
  · rintro ⟨node, hn, h, g, he, q, beside⟩
    refine List.mem_flatMap.mpr ⟨node, hn, List.mem_flatMap.mpr ⟨_, he, ?_⟩⟩
    simp only [beq_self_eq_true, ite_true]
    exact List.mem_map.mpr ⟨(y, q), beside, rfl⟩

/-- The bindings of a statement are those its one begin names: a body's
statement bindings are distinct. -/
theorem Body.statementBinders_begun {Ty : Type} {b : Body Ty} (nd : b.atomicBinders.Nodup) {node : Node Ty}
    (hn : node ∈ b.nodes) {x : String} {h : RPlace Ty} {g : AtomicHead Ty} (he : Ev.atomicBegin x h g ∈ node.evs)
    {y : String} : y ∈ b.statementBinders x ↔ y ∈ (Ev.atomicBegin x h g).begun := by
  rw [Body.mem_statementBinders, Ev.mem_begun]
  refine or_congr_right ⟨?_, fun ⟨q, beside⟩ => ⟨node, hn, h, g, he, q, beside⟩⟩
  rintro ⟨node', hn', h', g', he', q, beside⟩
  have at_ : ∀ {n : Node Ty} {h g}, Ev.atomicBegin x h g ∈ n.evs → x ∈ n.evs.flatMap Ev.begun :=
    fun mem => List.mem_flatMap.mpr ⟨_, mem, Ev.target_begun x _ _⟩
  unfold Body.atomicBinders at nd
  obtain rfl := flatMap_member_unique nd hn hn' (at_ he) (at_ he')
  have same := flatMap_member_unique (flatMap_member_nodup nd hn) he he' (Ev.target_begun x h g)
    (Ev.target_begun x h' g')
  obtain ⟨_, _, rfl⟩ := Ev.atomicBegin.inj same
  exact ⟨q, beside⟩

/-- A binding of a statement is one of the body's. -/
theorem Body.statementBinders_atomic {Ty : Type} {b : Body Ty} {x y : String} (hx : x ∈ b.atomicBinders)
    (hy : y ∈ b.statementBinders x) : y ∈ b.atomicBinders := by
  rcases Body.mem_statementBinders.mp hy with rfl | ⟨node, hn, h, g, he, beside⟩
  · exact hx
  · exact Body.mem_atomicBinders.mpr ⟨node, hn, _, he, Ev.mem_begun.mpr (.inr beside)⟩

theorem Body.binders_nodup {Ty : Type} {b : Body Ty} (formed : b.atomicsFormed = true) : b.atomicBinders.Nodup := by
  simp only [Body.atomicsFormed, Bool.and_eq_true, decide_eq_true_eq] at formed
  exact formed.1.1.1.1

/-- Each state open on entry to a node is the whole state of the object a
binding of the open statement references. -/
theorem Body.mem_openState {Ty : Type} {b : Body Ty} {j : Nat} {s : Store} {act : ActId} {l : Place}
    (mem : l ∈ b.openState j s act) :
    ∃ x ∈ b.openBinders j, boundState s act x = some l ∧
      ∃ o, l = ⟨.state o, []⟩ ∧ s.root? (.binding act x) = some (.ref ⟨.state o, []⟩) := by
  obtain ⟨x, hx, bound⟩ := List.mem_filterMap.mp mem
  refine ⟨x, hx, bound, ?_⟩
  unfold boundState at bound
  split at bound
  · rename_i o held
    exact ⟨o, (Option.some.inj bound).symm, held⟩
  · cases bound

/-- The bindings open on entry to a node are those of the statement the pass
labels it with. -/
theorem Body.openBinders_of_label {Ty : Type} {b : Body Ty} {j : Nat} {x : String}
    (label : (b.opensOnEntry[j]?).bind id = some (some x)) : b.openBinders j = b.statementBinders x := by
  have opens : b.openBinder j = some x := by
    unfold Body.openBinder
    cases h : b.opensOnEntry[j]? with
    | none => rw [h] at label; cases label
    | some l =>
      rw [h] at label
      obtain rfl : l = some (some x) := label
      rfl
  unfold Body.openBinders
  rw [opens]

/-- What each binding of a statement keeps, all of them keep. -/
theorem AState.bindStates_keeps {Ty : Type} {I : AState Ty → Prop} {a : AState Ty} {ns : List (String × RPlace Ty)}
    (start : I a) (step : ∀ s, I s → ∀ y ∈ ns, I (s.bindRef y.1 [.path ⟨.state y.1, []⟩])) :
    I (a.bindStates ns) := by
  induction ns generalizing a with
  | nil => exact start
  | cons y ys ih =>
    exact ih (step a start y (List.mem_cons_self ..)) fun s hs z hz => step s hs z (List.mem_cons_of_mem _ hz)

/-- The holders after a statement's bindings are bound: an earlier one of
another name, or the one a binding was given. -/
theorem AState.mem_bindStates {Ty : Type} {a : AState Ty} {ns : List (String × RPlace Ty)} {h : Holder Ty} :
    h ∈ (a.bindStates ns).holders ↔ (h ∈ a.holders ∧ ∀ y ∈ ns, h.name ≠ y.1) ∨
      ∃ y ∈ ns, h = { name := y.1, targets := [.path ⟨.state y.1, []⟩] } := by
  induction ns generalizing a with
  | nil => simp [AState.bindStates]
  | cons y ys ih =>
    show h ∈ ((a.bindRef y.1 [.path ⟨.state y.1, []⟩]).bindStates ys).holders ↔ _
    rw [ih]
    simp only [AState.bindRef, List.mem_append, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      bne_iff_ne, ne_eq]
    constructor
    · rintro (⟨⟨old, ne⟩ | rfl, others⟩ | ⟨z, hz, rfl⟩)
      · refine .inl ⟨old, ?_⟩
        rintro z (rfl | hz)
        · exact ne
        · exact others z hz
      · exact .inr ⟨y, .inl rfl, rfl⟩
      · exact .inr ⟨z, .inr hz, rfl⟩
    · rintro (⟨old, others⟩ | ⟨z, rfl | hz, rfl⟩)
      · exact .inl ⟨.inl ⟨old, others y (.inl rfl)⟩, fun z hz => others z (.inr hz)⟩
      · by_cases again : ∃ w ∈ ys, w.1 = z.1
        · obtain ⟨w, hw, same⟩ := again
          exact .inr ⟨w, hw, by rw [same]⟩
        · exact .inl ⟨.inr rfl, fun w hw same => again ⟨w, hw, same.symm⟩⟩
      · exact .inr ⟨z, hz, rfl⟩

theorem AState.bindStates_live {Ty : Type} (a : AState Ty) (ns : List (String × RPlace Ty)) :
    (a.bindStates ns).live = a.live :=
  AState.bindStates_keeps (I := fun s => s.live = a.live) rfl fun _ h _ _ => h

/-- Searches of a list by functions equal on its members agree. -/
theorem findSome?_congr_mem {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- A reference parameter's root selects what its entry binding holds. -/
theorem rootSel_ref_held {st : Store} {act : ActId} {x : String} {z : Sel}
    (h : rootSel st act (.refParam x) = some z) :
    ∃ held, st.root? (.binding act (entryName x)) = some held ∧ held.sel? = some z := by
  simp only [rootSel] at h
  split at h
  · rename_i p heq
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨_, heq, rfl⟩
  · rename_i b es heq
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨_, heq, rfl⟩
  · cases h

section
variable {C P : Type}

/-- An invariant of every machine a run reaches from `m₀`: it holds of `m₀`,
and a step of any source, a strand or the host, keeps it on every machine the
run reaches. -/
theorem reaches_invariant [Code C P] {c : C} {env : Env} (Q : Machine P → Prop) {m₀ : Machine P}
    (h0 : Q m₀) (hstep : ∀ m m' s, Reaches c env m₀ m → Q m → stepAt c env m s = some m' → Q m')
    {m : Machine P} (h : Reaches c env m₀ m) : Q m := by
  have key : ∀ {m₁ m₂ : Machine P}, Reaches c env m₁ m₂ → Reaches c env m₀ m₁ → Q m₁ → Q m₂ := by
    intro m₁ m₂ hr
    induction hr with
    | refl m => exact fun _ hq => hq
    | step m m' m'' s hs _ ih => exact fun hr0 hq => ih (hr0.tail hs) (hstep m m' s hr0 hq hs)
  exact key h (Reaches.refl m₀) h0

theorem Reaches.trans [Code C P] {c : C} {env : Env} {a b d : Machine P} (first : Reaches c env a b)
    (rest : Reaches c env b d) : Reaches c env a d := by
  induction first with
  | refl => exact rest
  | step x y z src step _ ih => exact .step x y d src step (ih rest)

/-- A run ends where it starts or in a last step. -/
theorem Reaches.last [Code C P] {c : C} {env : Env} {a m : Machine P} (path : Reaches c env a m) :
    m = a ∨ ∃ (u : Machine P) (src : StepSource), Reaches c env a u ∧ stepAt c env u src = some m := by
  induction path with
  | refl => exact .inl rfl
  | step a b d src first _ ih =>
    rcases ih with rfl | ⟨u, src', reach, last⟩
    · exact .inr ⟨a, src, .refl _, first⟩
    · exact .inr ⟨u, src', .step _ _ _ _ first reach, last⟩

/-- A value whose release does no work holds no handle. -/
theorem Owned.handles_nil_of_releaseWork {v : Owned} (h : v.releaseWork = false) : v.handles = [] := by
  unfold Owned.releaseWork at h
  cases hh : v.handles with
  | nil => rfl
  | cons o os => rw [hh] at h; simp at h

/-- A named constant's value does no work when released (`Code.consts_static`). -/
theorem Code.releaseWork_of_mem [Code C P] {c : C} {x : String} {v : Owned}
    (h : (x, v) ∈ Code.consts (P := P) c) : v.releaseWork = false := by
  have hs : (!v.releaseWork) = true := List.all_eq_true.mp (Code.consts_static (P := P) c) (x, v) h
  cases hr : v.releaseWork
  · rfl
  · rw [hr] at hs
    exact absurd hs (by decide)

/-- Whether a control is one a realized step of a program that starts and
joins no strand ends with: going on at a node, leaving scopes, a call, a
self-tail transfer, a return, the creation of an object, a host call, an input, or a host call
that ends the execution. -/
def Control.realizable : Control P → Bool
  | .goto _ => true
  | .scopeExit .. => true
  | .call .. => true
  | .tail .. => true
  | .ret _ => true
  | .create .. => true
  | .host .. => true
  | .input .. => true
  | .endExecution .. => true
  | _ => false

/-- Whether a control starts or joins a strand [WAIT-3], shares or closes an
object's handle [EXEC-2], or begins or completes an atomic statement [SHARE-3]. -/
def Control.concurrent : Control P → Bool
  | .start .. => true
  | .join _ => true
  | .joinOne .. => true
  | .share .. => true
  | .close .. => true
  | .atomicBegin .. => true
  | .atomicEnd _ => true
  | _ => false

/-- The controls the row of a library definition's body may end with: going
on, leaving scopes, a creation, a close, an input and a return. A library body
calls and starts nothing, asks the host for nothing and has no atomic
statement. -/
def Control.suppliedRow : Control P → Bool
  | .goto _ => true
  | .scopeExit .. => true
  | .create .. => true
  | .close .. => true
  | .input .. => true
  | .ret _ => true
  | _ => false

theorem Control.suppliedRow_admitted {ctl : Control P} (h : ctl.suppliedRow = true) :
    (ctl.realizable || ctl.concurrent) = true := by
  cases ctl <;> first | rfl | (simp [Control.suppliedRow] at h)

/-- Whether a place is a whole binding of the activation. -/
def Place.ownBinding (act : ActId) (q : Place) : Bool :=
  match q.root, q.path with
  | .binding a _, [] => a == act
  | _, _ => false

theorem Place.ownBinding_eq {act : ActId} {q : Place} (h : q.ownBinding act = true) :
    ∃ x, q = Place.binding act x := by
  obtain ⟨root, path⟩ := q
  cases root with
  | binding a x =>
    cases path with
    | nil =>
      have same : a = act := beq_iff_eq.mp h
      exact ⟨x, by rw [same]; rfl⟩
    | cons => exact (Bool.false_ne_true h).elim
  | _ => exact (Bool.false_ne_true h).elim

/-- Whether a root is a binding of the activation. -/
def Root.bindingOf (act : ActId) : Root → Bool
  | .binding a _ => a == act
  | _ => false

theorem Root.bindingOf_eq {act : ActId} {r : Root} (h : r.bindingOf act = true) : ∃ x, r = .binding act x := by
  cases r with
  | binding a x =>
    have same : a = act := beq_iff_eq.mp h
    exact ⟨x, by rw [same]⟩
  | _ => exact (Bool.false_ne_true h).elim

/-- Where a row of a library body may write or consume: at a binding of its
own activation, and under one of the `places` its declaration lets it write.
It replaces no reference another activation holds in a binding. -/
def suppliedWriteOk (act : ActId) (before : Store) (places : List Place) (a : Access) : Bool :=
  a.kind == .read || a.place.root.bindingOf act ||
    (places.any fun q => q.covers a.place) &&
      (!a.place.path.isEmpty || ((before.root? a.place.root).bind Held.targets).isNone)

/-- A library row records accesses only, and a claim in it reads no
reference. -/
def RowEvent.suppliedOk : RowEvent → Bool
  | .access a v => !a.claim || (v.bind Held.targets).isNone
  | .refBind .. => false

/-- The handle a close consumes and the place its state goes to. -/
def Control.closedPlaces : Control P → List Place
  | .close handle dest _ => [handle, dest]
  | _ => []

/-- What a completed row of a library body keeps to: its events install no
reference, it ends with a control such a body has, and every place that
control writes, closes or releases is a binding of the body's own
activation. -/
def suppliedRowOk (act : ActId) (evs : List RowEvent) (ctl : Control P) : Bool :=
  ctl.suppliedRow && evs.all RowEvent.suppliedOk && ctl.pendingDest.all (Place.ownBinding act) &&
    ctl.closedPlaces.all (Place.ownBinding act) &&
    (ctl.exitReleases.getD []).all fun r => r.1.ownBinding act

end

section
variable {Ty : Type} [DecidableEq Ty]

/-- `controlMatches` admits only the controls a realized step ends with, and
the concurrent ones (`Control.concurrent`). -/
theorem controlMatches_realizable {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P}
    (h : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) :
    (ctl.realizable || ctl.concurrent) = true := by
  unfold controlMatches at h
  generalize nodeReleases c st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  cases ctl <;> (try cases ‹ObjKind›) <;> first | rfl | simp at h

/-- A defined step that realizes its node makes its node's accesses and
control (`stepActs`) and leaves what its node gives (`stepLeaves`), against
the node's context and the analysis's state on entry to it (`nodeAt?`). -/
theorem stepRealizes_ok {P : Type} {tc : TypeCells Ty} {val : Valuation} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store}
    {act : ActId} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {before : Nat → Option Store}
    {frames : List (Frame P)} (h : stepRealizes tc val prog nodeOf pr fn j st act before frames (.ok store evs ctl) = true) :
    ∃ c st0 node, nodeAt? tc prog pr fn j = some (c, st0, node) ∧
      stepActs c fn prog nodeOf frames val st act before st0 node store evs ctl = true ∧
      stepLeaves c prog val st act before st0 node store evs ctl = true := by
  unfold stepRealizes stepRealizesAt at h
  cases hn : nodeAt? tc prog pr fn j with
  | none => rw [hn] at h; simp at h
  | some x =>
    obtain ⟨c, st0, node⟩ := x
    rw [hn] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨c, st0, node, rfl, h.1.1, h.1.2⟩

/-- Each successful row checked the sources at their own boundaries. -/
theorem stepRealizes_sources {P : Type} {tc : TypeCells Ty} {val : Valuation} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store}
    {act : ActId} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {before : Nat → Option Store} {frames : List (Frame P)} {c : Ctx Ty} {a : AState Ty} {n : Node Ty}
    (h : stepRealizes tc val prog nodeOf pr fn j st act before frames (.ok store evs ctl) = true)
    (hn : nodeAt? tc prog pr fn j = some (c, a, n)) :
    rowSources c prog val st (stackRootTy prog nodeOf frames) act before ⟨a, 0, 0, []⟩ n.evs = true := by
  simp only [stepRealizes, stepRealizesAt, hn, Bool.and_eq_true] at h
  exact h.2

/-- The same traversal covers the elements and the base of a range,
including a range with no elements. -/
theorem Held.allStates_at {v : Held} {test : ObjId → Bool} {q : Place} {o : ObjId}
    (all : v.allStates test = true) (target : q ∈ v.targets.getD [] ∨ v.basePlace = some q)
    (root : q.root = .state o) : test o = true := by
  simp only [Held.allStates, Bool.and_eq_true] at all
  rcases target with hm | hb
  · have checked := List.all_eq_true.mp all.2 q hm
    simpa only [root] using checked
  · simpa only [hb, Option.all_some, root] using all.1

omit [DecidableEq Ty] in
/-- A valid holder at a begin cannot already name state, even when
the effect row is empty. -/
theorem atomicSources_holder {c : Ctx Ty} {entry after : Store} {act : ActId}
    {a : AState Ty} {node : Node Ty} {callers : Bool} {h : Holder Ty} {v : Held} {q : Place}
    (sources : atomicSources c entry after act a node callers = true) (beginning : node.beginsAtomic = true)
    (mem : h ∈ a.holders) (valid : h.invalid = none) (saved : entry.root? (.binding act h.name) = some v)
    (target : q ∈ v.targets.getD [] ∨ v.basePlace = some q) (o : ObjId) : q.root ≠ .state o := by
  unfold atomicSources at sources
  have begun := (Bool.and_eq_true_iff.mp sources).1
  simp only [beginning, Bool.not_true, Bool.false_or, Bool.and_eq_true] at begun
  have holders := begun.1
  unfold Body.refsOutsideState at holders
  simp only [Bool.and_eq_true] at holders
  have checked := List.all_eq_true.mp holders.2 h mem
  simp only [valid, Option.isSome_none, Bool.false_or, saved, Option.all_some] at checked
  intro root
  have impossible : false = true := Held.allStates_at checked target root
  contradiction

omit [DecidableEq Ty] in
private theorem atomicSources_entry_checks {c : Ctx Ty} {entry after : Store} {act : ActId}
    {a : AState Ty} {node : Node Ty} {callers : Bool} {x : String} {t : Ty} {v : Held} {q : Place} {o : ObjId}
    (sources : atomicSources c entry after act a node callers = true) (mem : (x, t, .ref) ∈ c.body.params)
    (saved : entry.root? (.binding act (entryName x)) = some v)
    (target : q ∈ v.targets.getD [] ∨ v.basePlace = some q) (root : q.root = .state o) :
    node.beginsAtomic = false ∧
    c.body.stateApart act entry o = true ∧ c.body.stateApart act after o = true := by
  unfold atomicSources at sources
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp sources).2 _ mem
  simp only [saved, Option.all_some, bne_self_eq_false, Bool.false_or] at h
  have checked := Held.allStates_at h target root
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at checked
  exact ⟨checked.1.1, checked.1.2, checked.2⟩

omit [DecidableEq Ty] in
/-- Both lookups are about the object of the saved input reference.
The output may already have replaced the entry binding. -/
theorem atomicSources_entry {c : Ctx Ty} {entry after : Store} {act : ActId}
    {a : AState Ty} {node : Node Ty} {callers : Bool} {x : String} {t : Ty} {v : Held} {q : Place} {o : ObjId}
    (sources : atomicSources c entry after act a node callers = true) (mem : (x, t, .ref) ∈ c.body.params)
    (saved : entry.root? (.binding act (entryName x)) = some v)
    (target : q ∈ v.targets.getD [] ∨ v.basePlace = some q) (root : q.root = .state o) :
    c.body.stateApart act entry o = true ∧ c.body.stateApart act after o = true :=
  (atomicSources_entry_checks sources mem saved target root).2

omit [DecidableEq Ty] in
/-- A reference parameter naming state excludes a begin. -/
theorem atomicSources_noBegin {c : Ctx Ty} {entry after : Store} {act : ActId}
    {a : AState Ty} {node : Node Ty} {callers : Bool} {x : String} {t : Ty} {v : Held} {q : Place} {o : ObjId}
    (sources : atomicSources c entry after act a node callers = true) (mem : (x, t, .ref) ∈ c.body.params)
    (saved : entry.root? (.binding act (entryName x)) = some v)
    (target : q ∈ v.targets.getD [] ∨ v.basePlace = some q) (root : q.root = .state o) :
    node.beginsAtomic = false :=
  (atomicSources_entry_checks sources mem saved target root).1

/-- A defined step that realizes its node ends with a control a realized step
ends with, or a concurrent one (`Control.concurrent`). -/
theorem stepRealizes_controls {P : Type} {tc : TypeCells Ty} {val : Valuation} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store}
    {act : ActId} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {before : Nat → Option Store}
    {frames : List (Frame P)} (h : stepRealizes tc val prog nodeOf pr fn j st act before frames (.ok store evs ctl) = true) :
    (ctl.realizable || ctl.concurrent) = true := by
  obtain ⟨c, st0, node, _, hacts, _⟩ := stepRealizes_ok h
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  exact controlMatches_realizable hacts.2

omit [DecidableEq Ty] in
/-- The last of a list's elements is one of them. -/
theorem Ev.mem_of_getLast? {evs : List (Ev Ty)} {e : Ev Ty} (h : evs.getLast? = some e) : e ∈ evs := by
  induction evs with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp at h
      simp [h]
    | cons y ys => exact List.mem_cons_of_mem x (ih h)

omit [DecidableEq Ty] in
/-- No node of a sequential program holds an event that
does. -/
theorem OwnProgram.sequential_node {prog : OwnProgram Ty} {fn j : Nat} {b : Body Ty} {node : Node Ty}
    (hseq : prog.sequential = true) (hb : prog[fn]? = some b) (hn : b.nodes[j]? = some node) :
    ∀ e ∈ node.evs, e.concurrent = false := by
  unfold OwnProgram.sequential at hseq
  have h1 := List.all_eq_true.mp hseq b (List.mem_of_getElem? hb)
  have h2 := List.all_eq_true.mp h1 node (List.mem_of_getElem? hn)
  intro e he
  cases hc : e.concurrent with
  | false => rfl
  | true =>
    have hany : node.evs.any Ev.concurrent = true := List.any_eq_true.mpr ⟨e, he, hc⟩
    rw [hany] at h2
    cases h2

/-- A concurrent control `controlMatches` admits ends a node whose last
event is concurrent. -/
theorem controlMatches_concurrent {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P}
    (h : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) (hc : ctl.concurrent = true) :
    ∃ e, evs.getLast? = some e ∧ e.concurrent = true := by
  unfold controlMatches at h
  generalize nodeReleases c st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  cases ctl <;> simp only [Control.concurrent, Bool.false_eq_true] at hc
  all_goals
    cases hl : evs.getLast? with
    | none => simp [hl] at h
    | some e =>
      refine ⟨e, rfl, ?_⟩
      cases e <;> first | rfl | simp [hl] at h

/-- The point a control `controlMatches` admits goes on at is a node of the
frame's function, a successor of the step's node or the head its backedge
returns to. -/
def GoesOnAt {P : Type} (c : Ctx Ty) (fn : Nat) (nodeOf : P → Option (Nat × Nat)) (n : P) : Prop :=
  ∃ k, nodeOf n = some (fn, k) ∧
    (((c.body.nodes[c.node]?).map fun nd => nd.succ.contains k || nd.back == some k).getD false) = true

omit [DecidableEq Ty] in
theorem GoesOnAt.of_next {P : Type} {c : Ctx Ty} {fn : Nat} {nodeOf : P → Option (Nat × Nat)} {n : P}
    (h : (match nodeOf n with
      | some (f, k) => f == fn && (((c.body.nodes[c.node]?).map fun nd =>
          nd.succ.contains k || nd.back == some k).getD false)
      | none => false) = true) : GoesOnAt c fn nodeOf n := by
  split at h
  · rename_i f k hn
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨k, by rw [hn, h.1], h.2⟩
  · cases h

omit [DecidableEq Ty] in
theorem GoesOnAt.at_node {P : Type} {c : Ctx Ty} {fn : Nat} {nodeOf : P → Option (Nat × Nat)} {n : P}
    (h : GoesOnAt c fn nodeOf n) {node : Node Ty} (hn : c.body.nodes[c.node]? = some node) :
    ∃ k, nodeOf n = some (fn, k) ∧ (node.succ.contains k || node.back == some k) = true := by
  obtain ⟨k, at_, next⟩ := h
  exact ⟨k, at_, by simpa [hn] using next⟩

/-- An input `controlMatches` admits ends a node whose last event is an
input, and goes to that event's binding [EXEC-7]. -/
theorem controlMatches_input {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {dest : Place} {n : P}
    (h : controlMatches c fn prog nodeOf val st0 evs store act (.input dest n) = true) :
    ∃ x t, evs.getLast? = some (.input x t) ∧ dest = Place.binding act x ∧ GoesOnAt c fn nodeOf n := by
  unfold controlMatches at h
  generalize nodeReleases c st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  have h2 := (Bool.and_eq_true_iff.mp h).2
  split at h2
  · rename_i x t hl
    have h3 := Bool.and_eq_true_iff.mp h2
    exact ⟨x, t, hl, beq_iff_eq.mp h3.1, .of_next h3.2⟩
  · cases h2

/-- A close `controlMatches` admits ends a node whose last event is a close,
consumes the handle at that event's operand and delivers to its binding
[EXEC-2]. -/
theorem controlMatches_close {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {handle dest : Place} {n : P}
    (h : controlMatches c fn prog nodeOf val st0 evs store act (.close handle dest n) = true) :
    ∃ x y, evs.getLast? = some (.close x y) ∧ handle = Place.binding act y ∧ dest = Place.binding act x ∧
      GoesOnAt c fn nodeOf n := by
  unfold controlMatches at h
  generalize nodeReleases c st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  have h2 := (Bool.and_eq_true_iff.mp h).2
  split at h2
  · rename_i x y hl
    have h3 := Bool.and_eq_true_iff.mp h2
    have h4 := Bool.and_eq_true_iff.mp h3.1
    exact ⟨x, y, hl, beq_iff_eq.mp h4.1, beq_iff_eq.mp h4.2, .of_next h3.2⟩
  · cases h2

/-- A self-tail transfer `controlMatches` admits ends a node of a self-tail call,
enters the enclosing function's first node with its parameters, and owes the
releases of the node's scope exit, in order [FN-10]. -/
theorem controlMatches_tail {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))}
    (h : controlMatches c fn prog nodeOf val st0 evs store act (.tail entry args rel) = true) :
    evs.any Ev.isTailCall = true ∧ nodeOf entry = some (fn, 0) ∧ args.map (·.1) = c.body.boundNames ∧
      releasesMatch c.tc val store act (nodeReleases c st0 evs).1 rel = true := by
  unfold controlMatches at h
  have both := Bool.and_eq_true_iff.mp h
  have h2 := both.2
  split at h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨h2.1, h2.2.1, h2.2.2, both.1⟩
  · cases h2

/-- The releases an admitted control leaves on its node's edge are the node's,
in order [STOR-3]. -/
theorem controlMatches_releases {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P} {rel : List (Place × (Owned → List ObjId))}
    (h : controlMatches c fn prog nodeOf val st0 evs store act ctl = true)
    (hc : ctl.exitReleases = some rel) :
    releasesMatch c.tc val store act (nodeReleases c st0 evs).1 rel = true := by
  unfold controlMatches at h
  generalize nodeReleases c st0 evs = r at h ⊢
  obtain ⟨rels, ends⟩ := r
  cases ctl <;> first | (cases hc; done) | skip
  all_goals
    cases hc
    simp only [Bool.and_eq_true] at h
    first | exact h.1.2.1 | exact h.1

/-- A host call that ends the execution and that `controlMatches` admits ends
a node whose last event calls a host function that waits, and names that
call's binding, if any [HOST-2]. -/
theorem controlMatches_end {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {name : String} {args : List Owned} {status : Held} {dest : Option Place}
    (h : controlMatches c fn prog nodeOf val st0 evs store act (.endExecution name args status dest) = true) :
    ∃ f eargs ws d, evs.getLast? = some (.call f eargs ws d false) ∧ hostCallee prog f name true = true ∧
      dest.toList = d.map (Place.binding act) := by
  unfold controlMatches at h
  generalize nodeReleases c st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  have h2 := (Bool.and_eq_true_iff.mp h).2
  split at h2
  · rename_i f eargs ws d hl
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨f, eargs, ws, d, hl, h2.1, h2.2⟩
  · cases h2

/-- A host call `controlMatches` admits ends a node whose last event calls or
updates through a host function of its name: its outcome goes to the call's
binding, or to a place the update's target resolves to [HOST-2, OP-12]. -/
theorem controlMatches_host {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {name : String} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {n : P}
    (h : controlMatches c fn prog nodeOf val st0 evs store act (.host name args waits dest writes n) = true) :
    GoesOnAt c fn nodeOf n ∧
    ((∃ f eargs ws x, evs.getLast? = some (.call f eargs ws [x] false) ∧
        hostCallee prog f name waits = true ∧ dest = Place.binding act x) ∨
      ∃ p f eargs ws, evs.getLast? = some (.update p f eargs ws) ∧ hostCallee prog f name waits = true ∧
        (resolve (stateBeforeLast c st0 evs) p).any (fun l =>
          concretizesB c.tc val store act l dest && l.stored c.tc val store act dest) = true) := by
  unfold controlMatches at h
  generalize nodeReleases c st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  have h2 := (Bool.and_eq_true_iff.mp h).2
  split at h2
  · rename_i f eargs ws x hl
    have h3 := Bool.and_eq_true_iff.mp h2
    have h4 := Bool.and_eq_true_iff.mp h3.1
    exact ⟨.of_next h3.2, .inl ⟨f, eargs, ws, x, hl, h4.1, beq_iff_eq.mp h4.2⟩⟩
  · rename_i p f eargs ws hl
    have h3 := Bool.and_eq_true_iff.mp h2
    have h4 := Bool.and_eq_true_iff.mp h3.1
    exact ⟨.of_next h4.2, .inr ⟨p, f, eargs, ws, hl, h4.1, h3.2⟩⟩
  · cases h2

omit [DecidableEq Ty] in
theorem mem_zip_map {α β : Type} (g : α → β) {xs : List α} {x : α} (h : x ∈ xs) : (x, g x) ∈ xs.zip (xs.map g) := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- The places a control leaves to a later step, at a node that ends with a
call that is no self-tail call, are the call's bindings in order. -/
theorem pendingDest_of_call {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P}
    (h : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) {f : Nat} {args : List (Arg Ty)}
    {ws : List (RPlace Ty)} {ds : List String} (hl : evs.getLast? = some (.call f args ws ds false)) :
    ctl.pendingDest = ds.map (Place.binding act) := by
  cases ctl
  case input dest n =>
    obtain ⟨x, t, hl', _⟩ := controlMatches_input h
    rw [hl] at hl'
    cases hl'
  case host name args waits dest writes n =>
    obtain ⟨_, last⟩ := controlMatches_host h
    rcases last with ⟨g, actual, ws', x, hl', _, eq⟩ | ⟨p, g, actual, ws', hl', _, _⟩
    · rw [hl] at hl'
      cases hl'
      rw [eq]
      rfl
    · rw [hl] at hl'
      cases hl'
  case endExecution name args status dest =>
    obtain ⟨g, actual, ws', d, hl', _, eq⟩ := controlMatches_end h
    rw [hl] at hl'
    cases hl'
    exact eq
  all_goals
    unfold controlMatches at h
    generalize nodeReleases c st0 evs = r at h
    obtain ⟨rels, ends⟩ := r
  case call entry args dests resume =>
    simp only [hl, Bool.and_eq_true, beq_iff_eq] at h
    exact h.2.1.2
  case create k w v dest n => cases k <;> simp [hl] at h
  all_goals simp [hl, Ev.goesOn, Ev.endsStep] at h

/-- A defined step that realizes its node, in a program that starts and joins
no strand, ends with a control a realized step of such a program ends with. -/
theorem stepRealizes_realizable {P : Type} {tc : TypeCells Ty} {val : Valuation} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store}
    {act : ActId} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {before : Nat → Option Store} (hseq : prog.sequential = true)
    {frames : List (Frame P)} (h : stepRealizes tc val prog nodeOf pr fn j st act before frames (.ok store evs ctl) = true) :
    ctl.realizable = true := by
  obtain ⟨c, st0, node, hn, hacts, _⟩ := stepRealizes_ok h
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  have hk := controlMatches_realizable hacts.2
  cases hr : ctl.realizable with
  | true => rfl
  | false =>
    cases hcon : ctl.concurrent with
    | false => simp [hr, hcon] at hk
    | true =>
      obtain ⟨e, he, hce⟩ := controlMatches_concurrent hacts.2 hcon
      obtain ⟨b, hb, _, hnd, _⟩ := nodeAt?_some hn
      have := OwnProgram.sequential_node hseq hb hnd e (Ev.mem_of_getLast? he)
      rw [hce] at this
      cases this

/-- Both projections use the grounds of this frame's source node.
A member handover has no source answers to transport. -/
theorem RowsRealizeAt.turn {C P : Type} [Code C P] [PointReading P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Machine P → Frame P → Valuation} {m : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {rest : List (Frame P)}
    (rows : RowsRealizeAt c env tc pr prog nodeOf val m)
    (run : OrderedFrame c env m s st f) (frames : st.frames = f :: rest) :
    (∃ fn j, nodeOf f.point = some (fn, j) ∧
      frameRealizes tc (val m f) prog nodeOf pr fn j m.store (rowStoreBefore c m st f) f rest
        (m.counts f.origin).started (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      ∀ p q, pr fn j (.apart p q) = true → ∃ b, prog[fn]? = some b ∧
        apartGround tc (pr fn j) b (val m f) m.store f.readAct p q = true) ∨
    ∃ below tail, rest = below :: tail ∧
      MemberControl.ends nodeOf f below (Code.rowAt c f.point f.act) = true := by
  rcases (rows.1 run.2 s st f rest run.1 frames).2 with ⟨fn, j, point, ok, joins⟩ | ends
  · exact .inl ⟨fn, j, point, ok, joins, rows.2 s st f fn j run point⟩
  · exact .inr ends

/-- The step clause of `RealizesProgram` at a running frame that is at a node, with
the row as the activation the frame is read in sees it. -/
theorem RealizesProgram.running {C P : Type} [Code C P] [PointReading P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Machine P → Frame P → Valuation} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat}
    (hreal : RealizesProgram c env tc pr prog nodeOf val) (hrun : OrderedFrame c env m s st f)
    (point : nodeOf f.point = some (fn, j)) :
    ∃ at_ seen, nodeAt? tc prog pr fn j = some at_ ∧
      (∃ started, seenResult at_.1.body fn nodeOf f (st.frames.drop 1) started at_.2.2
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = some seen) ∧
      stepRealizes tc (val m f) prog nodeOf pr fn j m.store f.readAct (rowStoreBefore c m st f)
        (readFrames nodeOf st.frames) seen = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rows, _⟩ := hreal
  obtain ⟨rest, frames⟩ := hrun.1.2.2.2.2.2
  rcases RowsRealizeAt.turn (rows m trivial) hrun frames with ⟨fn', j', at', ok, _⟩ | ⟨below, tail, _, ends⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans at'))
    unfold frameRealizes frameRealizesAt at ok
    obtain ⟨at_, found, ok⟩ := (Option.any_eq_true _ _).mp ok
    obtain ⟨seen, saw, acts⟩ := (Option.any_eq_true _ _).mp ok
    refine ⟨at_, seen, found, ⟨_, by rw [frames]; exact saw⟩, ?_⟩
    unfold stepRealizes
    rw [found, frames]
    exact acts
  · unfold MemberControl.ends at ends
    split at ends
    · simp only [MemberControl.resumes, Bool.and_eq_true, Option.isNone_iff_eq_none] at ends
      rw [point] at ends
      exact nomatch ends.1.1.1
    · cases ends

omit [DecidableEq Ty] in
/-- What a completed row's control reads as keeps its store and events. -/
theorem seenResult_ok {P : Type} [PointReading P] {b : Body Ty} {fn started : Nat} {nodeOf : NodeMap P Ty} {f : Frame P}
    {rest : List (Frame P)} {node : Node Ty} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {seen : RowResult P} (saw : seenResult b fn nodeOf f rest started node (.ok store evs ctl) = some seen) :
    ∃ ctl', MemberControl.read store b fn nodeOf f rest started node ctl = some ctl' ∧ seen = .ok store evs ctl' := by
  obtain ⟨ctl', read, eq⟩ := Option.map_eq_some_iff.mp saw
  exact ⟨ctl', read, eq.symm⟩

/-- The step clause of `RealizesOn` at a running frame. -/
theorem realizes_at {C P : Type} [Code C P] {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop} {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (hreal : R.RealizesOn on over) (hrun : R.Running m s st f)
    (here : R.At m → on m := by realized_here) :
    ∃ fn j, R.nodeOf f.point = some (fn, j) ∧
      stepRealizes R.tc (R.val m f) R.prog R.nodeOf R.pr fn j m.store f.act (rowStoreBefore R.code m st f) st.frames
        (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true := by
  unfold SeqRun.RealizesOn at hreal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsteps, _⟩ := hreal
  obtain ⟨fn, j, hn, hz, _⟩ := hsteps m (here hrun.1.1) s st f hrun
  exact ⟨fn, j, hn, hz⟩

/-- A running frame at a point of a library definition's body. The point has
no source node and is marked with the definition it belongs to, a function of
the program. A completed row keeps to `suppliedRowOk` and goes on among the
points of that function, and a return carries one value for each of its
results, of the declared type. Outside its own bindings it writes only under
the places the entries of its declaration's row select from what it was passed
(`suppliedWriteOk`). -/
structure SeqRun.SuppliedRow {C P : Type} [Code C P] (R : SeqRun C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) : Prop where
  absent : R.nodeOf f.point = none
  marked : ∃ a, R.nodeOf.supplied f.point = some a ∧ (R.prog[a.fn]?).isSome = true
  row : ∀ store evs ctl, R.result m st f = .ok store evs ctl → suppliedRowOk f.act evs ctl = true
  input : ∀ store evs dest next, R.result m st f = .ok store evs (.input dest next) →
    (R.env.inputs.inputValue f.origin (m.counts f.origin).inputs).targets = none
  stays : ∀ store evs ctl, R.result m st f = .ok store evs ctl → ∀ n ∈ ctl.continuations,
    R.nodeOf n = none ∧ R.nodeOf.functionAt n = R.nodeOf.functionAt f.point
  returns : ∀ store evs values, R.result m st f = .ok store evs (.ret values) →
    ∀ fn b, R.nodeOf.functionAt f.point = some fn → R.prog[fn]? = some b →
      values.length = b.results.length ∧ ∀ x ∈ values.zip b.results, fitsTy R.tc x.2 x.1 = true
  writes : ∀ store evs ctl, R.result m st f = .ok store evs ctl →
    ∀ fn b, R.nodeOf.functionAt f.point = some fn → R.prog[fn]? = some b →
      (RowEvent.accesses evs).all (suppliedWriteOk f.act m.store (writeEntryPlaces m.store b f.act)) = true

namespace SeqRun.SuppliedRow
variable {C P : Type} [Code C P] {R : SeqRun C P Ty} {m : Machine P} {st : Strand P} {f : Frame P}
  {store : Store} {evs : List RowEvent} {ctl : Control P}

omit [DecidableEq Ty] in
theorem parts (h : R.SuppliedRow m st f) (res : R.result m st f = .ok store evs ctl) :
    (((ctl.suppliedRow = true ∧ evs.all RowEvent.suppliedOk = true) ∧
      ctl.pendingDest.all (Place.ownBinding f.act) = true) ∧
      ctl.closedPlaces.all (Place.ownBinding f.act) = true) ∧
      ((ctl.exitReleases.getD []).all fun r => r.1.ownBinding f.act) = true := by
  have ok := h.row _ _ _ res
  simpa only [suppliedRowOk, Bool.and_eq_true] using ok

omit [DecidableEq Ty] in
theorem control (h : R.SuppliedRow m st f) (res : R.result m st f = .ok store evs ctl) :
    ctl.suppliedRow = true := (h.parts res).1.1.1.1

omit [DecidableEq Ty] in
theorem claims (h : R.SuppliedRow m st f) (res : R.result m st f = .ok store evs ctl) :
    ∀ a w, RowEvent.access a (some w) ∈ evs → a.claim = true → w.targets = none := by
  intro a w mem claim
  have ok : (!a.claim || ((some w).bind Held.targets).isNone) = true :=
    List.all_eq_true.mp (h.parts res).1.1.1.2 _ mem
  simpa [claim] using ok

omit [DecidableEq Ty] in
theorem noBinds (h : R.SuppliedRow m st f) (res : R.result m st f = .ok store evs ctl)
    {r : Root} {ts : List Place} {base : RefSupport} : RowEvent.refBind r ts base ∉ evs := fun mem =>
  Bool.false_ne_true (List.all_eq_true.mp (h.parts res).1.1.1.2 _ mem)

omit [DecidableEq Ty] in
theorem dests (h : R.SuppliedRow m st f) (res : R.result m st f = .ok store evs ctl) :
    ∀ q ∈ ctl.pendingDest, ∃ x, q = Place.binding f.act x := fun q mem =>
  Place.ownBinding_eq (List.all_eq_true.mp (h.parts res).1.1.2 q mem)

omit [DecidableEq Ty] in
theorem closed {handle dest : Place} {next : P} (h : R.SuppliedRow m st f)
    (res : R.result m st f = .ok store evs (.close handle dest next)) :
    (∃ x, handle = Place.binding f.act x) ∧ ∃ x, dest = Place.binding f.act x := by
  have own := List.all_eq_true.mp (h.parts res).1.2
  exact ⟨Place.ownBinding_eq (own handle List.mem_cons_self),
    Place.ownBinding_eq (own dest (List.mem_cons_of_mem _ List.mem_cons_self))⟩

omit [DecidableEq Ty] in
theorem exits (h : R.SuppliedRow m st f) (res : R.result m st f = .ok store evs ctl)
    {rs : List (Place × (Owned → List ObjId))} (releases : ctl.exitReleases = some rs) :
    ∀ r ∈ rs, ∃ x, r.1 = Place.binding f.act x := by
  intro r mem
  have all := (h.parts res).2
  rw [releases] at all
  exact Place.ownBinding_eq (List.all_eq_true.mp all r mem)

omit [DecidableEq Ty] in
/-- The definition a library row belongs to is a function of the program. -/
theorem function (h : R.SuppliedRow m st f) :
    ∃ fn b, R.nodeOf.functionAt f.point = some fn ∧ R.prog[fn]? = some b := by
  obtain ⟨a, mark, there⟩ := h.marked
  obtain ⟨b, body⟩ := Option.isSome_iff_exists.mp there
  exact ⟨a.fn, b, by simp only [NodeMap.functionAt, h.absent, mark, Option.map_some], body⟩

omit [DecidableEq Ty] in
/-- It writes a binding of its own activation, or under a place its
declaration lets it write. -/
theorem under (h : R.SuppliedRow m st f) (res : R.result m st f = .ok store evs ctl) {a : Access}
    (mem : a ∈ RowEvent.accesses evs) (written : a.kind ≠ .read) : (∃ x, a.place.root = .binding f.act x) ∨
      ∃ fn b, R.nodeOf.functionAt f.point = some fn ∧ R.prog[fn]? = some b ∧
        ∃ q ∈ writeEntryPlaces m.store b f.act, q.covers a.place = true := by
  obtain ⟨fn, b, at_, body⟩ := h.function
  have ok : suppliedWriteOk f.act m.store (writeEntryPlaces m.store b f.act) a = true :=
    List.all_eq_true.mp (h.writes _ _ _ res fn b at_ body) a mem
  simp only [suppliedWriteOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with (read | own) | ⟨under, _⟩
  · exact (written read).elim
  · exact .inl (Root.bindingOf_eq own)
  · exact .inr ⟨fn, b, at_, body, List.any_eq_true.mp under⟩

omit [DecidableEq Ty] in
/-- It replaces no reference that a root outside its activation holds. -/
theorem spares (h : R.SuppliedRow m st f) (res : R.result m st f = .ok store evs ctl) {a : Access}
    (mem : a ∈ RowEvent.accesses evs) (written : a.kind ≠ .read) {r : Root}
    (other : ∀ x, r ≠ .binding f.act x) {q : Place} {ks : List Place} (held : m.store.root? r = some (.ref q ks))
    (whole : a.place.path = []) : a.place.root ≠ r := by
  intro root
  obtain ⟨fn, b, at_, body⟩ := h.function
  have ok : suppliedWriteOk f.act m.store (writeEntryPlaces m.store b f.act) a = true :=
    List.all_eq_true.mp (h.writes _ _ _ res fn b at_ body) a mem
  simp only [suppliedWriteOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with (read | own) | ⟨_, free⟩
  · exact written read
  · obtain ⟨x, eq⟩ := Root.bindingOf_eq own
    exact other x (root.symm.trans eq)
  · simp [whole, root, held, Held.targets] at free

end SeqRun.SuppliedRow

/-- A running row is a source node's, matched against that node's events, or a
library body's. -/
theorem running_cases {C P : Type} [Code C P] {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop} {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (hreal : R.RealizesOn on over) (hrun : R.Running m s st f)
    (here : R.At m → on m := by realized_here) :
    (∃ fn j, R.nodeOf f.point = some (fn, j) ∧
      stepRealizes R.tc (R.val m f) R.prog R.nodeOf R.pr fn j m.store f.act (rowStoreBefore R.code m st f) st.frames
        (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true) ∨
    R.SuppliedRow m st f :=
  .inl (realizes_at hreal hrun here)

/-- A completed row ends with a control the machine's proofs cover, in a
source body and in a library body alike. -/
theorem admitted_control {C P : Type} [Code C P] {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop} {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {store : Store} {evs : List RowEvent} {ctl : Control P}
    (hreal : R.RealizesOn on over) (hrun : R.Running m s st f)
    (res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs ctl)
    (here : R.At m → on m := by realized_here) : (ctl.realizable || ctl.concurrent) = true := by
  rcases running_cases hreal hrun here with ⟨_, _, _, hz⟩ | row
  · rw [res] at hz
    exact stepRealizes_controls hz
  · exact Control.suppliedRow_admitted (row.control res)

/-- A control that no library body has comes from a source node: a call, a
start, a self-tail transfer, a host call or a part of an atomic statement. -/
theorem source_of_control {C P : Type} [Code C P] {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop} {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {store : Store} {evs : List RowEvent} {ctl : Control P}
    (hreal : R.RealizesOn on over) (hrun : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl) (outside : ctl.suppliedRow = false)
    (here : R.At m → on m := by realized_here) :
    ∃ fn j, R.nodeOf f.point = some (fn, j) ∧
      stepRealizes R.tc (R.val m f) R.prog R.nodeOf R.pr fn j m.store f.act (rowStoreBefore R.code m st f) st.frames
        (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true := by
  rcases running_cases hreal hrun here with source | row
  · exact source
  · exact (Bool.false_ne_true (outside.symm.trans (row.control res))).elim

/-- Read the step at a known source node. Callers with this lookup
need no assertion that every running point has a node. -/
theorem source_row_at {C P : Type} [Code C P] {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop} {R : SeqRun C P Ty}
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat}
    (hreal : R.RealizesOn on over) (hrun : R.Running m s st f)
    (point : R.nodeOf f.point = some (fn, j)) (here : R.At m → on m := by realized_here) :
    stepRealizes R.tc (R.val m f) R.prog R.nodeOf R.pr fn j m.store f.act
      (rowStoreBefore R.code m st f) st.frames
      (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true ∧
    joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true ∧
    ∀ p q, R.pr fn j (.apart p q) = true → ∃ b, R.prog[fn]? = some b ∧
      apartGround R.tc (R.pr fn j) b (R.val m f) m.store f.act p q = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rows, _⟩ := hreal
  obtain ⟨g, i, at_, step, joins, _, grounds⟩ := rows m (here hrun.1.1) s st f hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans point))
  exact ⟨step, joins, grounds⟩

theorem realizes_at_node {C P : Type} [Code C P] {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop} {R : SeqRun C P Ty}
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat}
    (hreal : R.RealizesOn on over) (hrun : R.Running m s st f)
    (point : R.nodeOf f.point = some (fn, j)) (here : R.At m → on m := by realized_here) :
    stepRealizes R.tc (R.val m f) R.prog R.nodeOf R.pr fn j m.store f.act
      (rowStoreBefore R.code m st f) st.frames
      (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true :=
  (source_row_at hreal hrun point here).1

/-- A comparison at a source access uses the very body named by
the running point, at the store and activation of that frame. -/
theorem source_ground_at {C P : Type} [Code C P] {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop} {R : SeqRun C P Ty}
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat} {b : Body Ty}
    (real : R.RealizesOn on over) (run : R.Running m s st f)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (here : R.At m → on m := by realized_here) :
    ∀ p q, R.pr fn j (.apart p q) = true →
      apartGround R.tc (R.pr fn j) b (R.val m f) m.store f.act p q = true := by
  intro p q yes
  obtain ⟨_, lookup, ground⟩ := (source_row_at real run point here).2.2 p q yes
  rw [body] at lookup
  cases lookup
  exact ground

/-- A strand that owes nothing and runs has its top frame at a node of the
program, whether a row runs there or not. -/
theorem running_node {C P : Type} [Code C P] {R : SeqRun C P Ty} {m : Machine P} {s : StrandId}
    {st : Strand P} {f : Frame P} {rest : List (Frame P)} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn (R.UpTo m) over) (here : R.At m) (live : m.ended = none) (found : m.strand? s = some st)
    (pending : st.pending = []) (mode : st.mode = .run) (frames : st.frames = f :: rest) :
    ∃ fn j b, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ j < b.nodes.length := by
  cases idle : R.idle f.point with
  | true => exact here.idles.node f.point idle
  | false =>
    obtain ⟨_, passed, running⟩ := here.running live found pending mode frames idle
    obtain ⟨fn, j, point, step⟩ := realizes_at hreal running (fun _ => passed)
    unfold stepRealizes stepRealizesAt at step
    split at step
    · cases step
    · rename_i c a node hat
      obtain ⟨b, body, _, atNode, _⟩ := nodeAt?_some hat
      exact ⟨fn, j, b, point, body, (List.getElem?_eq_some_iff.mp atNode).1⟩

/-- A step of a running frame that joins every strand the frame started joins
none a binding statement started (`joinsTakeUnboundStarts`). -/
theorem joins_at {C P : Type} [Code C P] {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop} {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (hreal : R.RealizesOn on over) (hrun : R.Running m s st f)
    (here : R.At m → on m := by realized_here) :
    joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true := by
  unfold SeqRun.RealizesOn at hreal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsteps, _⟩ := hreal
  obtain ⟨_, _, _, _, hj, _⟩ := hsteps m (here hrun.1.1) s st f hrun
  exact hj

/-! ## The shape of the machines of a realized run -/

/-- Every frame belongs to a function, including a supplied activation. -/
def AtFunctions {P Ty : Type} (nodeOf : NodeMap P Ty) (frames : List (Frame P)) : Prop :=
  ∀ g ∈ frames, (nodeOf.functionAt g.point).isSome = true

/-- A strand is at a host call, outstanding or with its outcome [WAIT-2]. -/
def Strand.atHost {P : Type} (x : Strand P) : Prop :=
  ∃ k dest writes next produced, x.mode = .host k dest writes next produced

/-- Whether a control may send a value to the target of an update: a call's
result or a host call's outcome [OP-12]. -/
def Control.sends {P : Type} : Control P → Bool
  | .call .. | .host .. => true
  | _ => false

/-- The shape of a machine of a realized run: one strand, in the mode that
runs rows or at a host call, each of whose frames has a function. -/
def RunShape {P Ty : Type} (nodeOf : NodeMap P Ty) (m : Machine P) : Prop :=
  ∃ x : Strand P, m.strands = [x] ∧ (x.mode = .run ∨ x.atHost) ∧ AtFunctions nodeOf x.frames

section
variable {P : Type}

/-- Counting the claims of one-word cells changes no store. -/
theorem Machine.noteClaims_store : ∀ (accs : List Access) (m : Machine P),
    (m.noteClaims accs).store = m.store
  | [], _ => rfl
  | a :: as, m => by
    have ih := Machine.noteClaims_store as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

/-- Counting the claims of one-word cells changes no strand. -/
theorem Machine.noteClaims_strands : ∀ (accs : List Access) (m : Machine P),
    (m.noteClaims accs).strands = m.strands
  | [], _ => rfl
  | a :: as, m => by
    have ih := Machine.noteClaims_strands as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

/-- What holds of any two of the places holds of any two of the writes there. -/
theorem pairwise_zip {α β : Type} {rel : α → α → Prop} : ∀ (xs : List α) (ys : List β), xs.Pairwise rel →
    (xs.zip ys).Pairwise fun w z => rel w.1 z.1
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: xs, y :: ys, h => by
    obtain ⟨first, later⟩ := List.pairwise_cons.mp h
    exact List.pairwise_cons.mpr ⟨fun z hz => first z.1 (List.of_mem_zip hz).1, pairwise_zip xs ys later⟩

/-- A return to an older frame that steps drops the returning activation,
writes its results to the frame's destinations, as many as it has if it has
any, and goes on with the caller on top. -/
theorem applyControl_ret_cons {env : Env} {n n' : Machine P} {x : Strand P} {f g : Frame P}
    {rest : List (Frame P)} {results : List Owned} {accs : List Access} {eff e : List Effect}
    (h : applyControl env n x f (g :: rest) (.ret results) accs eff = .next n' e) :
    ∃ y, writePairs ((n.emit x.id (activationEnd n f.act)).dropActivation f.act) x.id x.writes
        (if !f.dests.isEmpty then (f.dests.map x.reached).zip (results.map Held.owned) else []) = .ok y ∧
      n' = y.setStrand { x with frames := g :: rest } ∧ e = eff ∧
      (f.dests ≠ [] → results.length = f.dests.length) := by
  simp only [applyControl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_false] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i length
  split at h
  · cases h
  split at h
  · first | cases h | simp at h
  split at h
  · rename_i y hw
    cases h
    refine ⟨y, hw, rfl, rfl, fun some => ?_⟩
    cases hd : f.dests with
    | nil => exact absurd hd some
    | cons d ds => simpa [hd] using length
  · cases h

/-- An object's creation changes no strand. -/
theorem create_strands {m m' : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    (h : create m s holding o kind walk value dest = .ok m') : m'.strands = m.strands := by
  simp only [create] at h
  rw [lifecycleWrite_strands h, Machine.emit_strands]

/-- The end of a handle changes no strand. -/
theorem endHandle_strands {m m' : Machine P} {s : StrandId} {o : ObjId} {r : Option Place}
    {pend : List Pending} (h : endHandle m s o r = .ok (m', pend)) : m'.strands = m.strands := by
  simp only [endHandle] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact Machine.emit_strands _ _ _)

/-- The ends of several handles change no strand. -/
theorem endHandles_strands {s : StrandId} {os : List ObjId} {m m' : Machine P} {pend : List Pending}
    (h : endHandles m s os = .ok (m', pend)) : m'.strands = m.strands := by
  induction os generalizing m m' pend with
  | nil =>
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  | cons o os ih =>
    cases h1 : endHandle m s o none with
    | error err => simp [endHandles, h1] at h
    | ok r1 =>
      obtain ⟨m1, p⟩ := r1
      cases h2 : endHandles m1 s os with
      | error err => simp [endHandles, h1, h2] at h
      | ok r2 =>
        obtain ⟨m2, q⟩ := r2
        simp only [endHandles, h1, h2, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1, ih h2, endHandle_strands h1]

/-- A release changes no strand. -/
theorem release_strands {walk : Owned → List ObjId} {m m' : Machine P} {s : StrandId} {p : Place}
    {pend : List Pending} (h : release walk m s p = .ok (m', pend)) : m'.strands = m.strands := by
  simp only [release] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact Machine.emit_strands _ _ _)
    | (rw [endHandles_strands h]; simp [Machine.emit_strands])

/-- The end of a handle leaves the store. -/
theorem endHandle_store {m u : Machine P} {s : StrandId} {o : ObjId} {r : Option Place}
    {pend : List Pending} (h : endHandle m s o r = .ok (u, pend)) : u.store = m.store := by
  simp only [endHandle] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact Machine.emit_store _ _ _)

/-- A close empties the place of its handle, which held one, and writes nothing
else in its own step [EXEC-2]. -/
theorem close_put {m u : Machine P} {s : StrandId} {holding : List ObjId} {p d : Place}
    {pend : List Pending} (h : Kernel.close m s holding p d = .ok (u, pend)) :
    ∃ o, m.store.get? p = some (.owned (.handle o)) ∧ m.store.put p none = some u.store := by
  simp only [Kernel.close] at h
  split at h
  · rename_i o t _ _ get put
    exact ⟨o, get, by rw [endHandle_store h, Machine.emit_store]; exact put⟩
  · cases h
  · cases h

/-- An end of life that delivers takes the state from the object's root and
writes the close's result whole, and owes nothing more [EXEC-2, PRE-1]. -/
theorem life_put {m u : Machine P} {s : StrandId} {o : ObjId} {d : Place} {pend : List Pending}
    (h : endOfLife m s o (some d) = .ok (u, pend)) :
    ∃ ob state, m.obj? o = some ob ∧ ob.live = true ∧ m.store.placeExists d = true ∧
      m.store.get? ⟨ob.kind.root o, []⟩ = some state ∧
      (m.store.setRoot (ob.kind.root o) none).put d (some state.received) = some u.store ∧ pend = [] := by
  simp only [endOfLife, Machine.emit_store, Machine.setObj] at h
  split at h
  · cases h
  rename_i ob look
  split at h
  · cases h
  rename_i alive
  split at h
  · cases h
  rename_i exists_
  split at h
  · cases h
  rename_i state get
  split at h
  · cases h
  rename_i t put
  cases h
  exact ⟨ob, state, look, by simpa using alive, by simpa using exists_, get,
    by rw [Machine.emit_store]; exact put, rfl⟩

/-- An object's end of life changes no strand. -/
theorem endOfLife_strands {m m' : Machine P} {s : StrandId} {o : ObjId} {r : Option Place}
    {pend : List Pending} (h : endOfLife m s o r = .ok (m', pend)) : m'.strands = m.strands := by
  simp only [endOfLife] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; simp [Machine.emit_strands, Machine.setObj])

end

/-- A strand's next step, where the execution has not ended, the strand is
there, has not completed and owes the step `p`, and no exhaustion is met:
the step it owes. -/
theorem stepStrand_pending {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P} {s : StrandId}
    {st : Strand P} {p : Pending} {rest : List Pending} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = p :: rest) :
    stepStrand c env m s = pendingStep m { st with steps := st.steps + 1, pending := rest } p := by
  simp [stepStrand, hend, hs, hc, hx, hp]

/-- A strand's next step, where the execution has not ended, the strand is
there, has not completed, owes no step and runs rows, and no exhaustion is
met: the row step. -/
theorem stepStrand_row {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P} {s : StrandId}
    {st : Strand P} (hend : m.ended = none) (hs : m.strand? s = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .run) :
    stepStrand c env m s = rowStep c env m { st with steps := st.steps + 1 } := by
  simp [stepStrand, hend, hs, hc, hx, hp, hm]

/-- The strand of a machine of the shape that takes a step is its one strand. -/
theorem RunShape.strand_eq {P : Type} {m : Machine P} {x st : Strand P} {s : StrandId}
    (hsts : m.strands = [x]) (hs : m.strand? s = some st) : st = x := by
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  rw [hsts] at hmem
  simpa using hmem

/-- Termination preserves the strands, store, objects and number of handles held
for every object. When recording, it appends one host event. -/
theorem stepAt_terminate {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P}
    (hstep : stepAt c env m .terminate = some m') :
    ∃ status, m'.ended = some [status] ∧ m'.record = m.record ∧ m'.strands = m.strands ∧
      m'.objects = m.objects ∧ (∀ o, handlesHeld m' o = handlesHeld m o) ∧ m'.store = m.store ∧
      (m.record = true → m'.trace = m.trace.push
        { strand := [], kind := .hostTermination status, origin := [], byHost := true }) := by
  simp only [stepAt] at hstep
  split at hstep
  · rename_i hmay
    have hnone : m.ended = none := by
      cases he : m.ended with
      | none => rfl
      | some v => simp [Machine.hostMay, he] at hmay
    cases ht : env.inputs.termination with
    | none => simp [terminateStep, ht] at hstep
    | some ks =>
      obtain ⟨k, status⟩ := ks
      simp only [terminateStep, ht] at hstep
      by_cases hk : k ≤ m.hostDone
      · simp only [ite_eq_left hk] at hstep
        obtain rfl := Option.some.inj hstep
        refine ⟨status, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
        · intro o
          simp [commit, handlesHeld, Machine.joinsLater, hnone]
        · intro hrec
          simp [commit, hrec]
      · simp [hk] at hstep
  · cases hstep

/-- The analysis's state on entry to node `j` of function `fn`, read from its
pass. -/
theorem Realized.stateAt_of {C P : Type} [Code C P] {R : SeqRun C P Ty} {fn j : Nat} {b : Body Ty}
    {a : AState Ty} (hb : R.prog[fn]? = some b)
    (ha : (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a)) : R.stateAt fn j = some a := by
  simp [Realized.stateAt, Realized.analysis, hb, ha]

/-- The pass's state on entry to node `j` of function `fn`, read from the
analysis's state there (`Realized.stateAt`). -/
theorem Realized.ins_of_stateAt {C P : Type} [Code C P] {R : Realized C P Ty} {fn j : Nat} {b : Body Ty}
    {a : AState Ty} (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a) :
    (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) := by
  simp only [Realized.stateAt, Realized.analysis, hb, Option.map_some, Option.bind_some] at ha
  cases h : (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? with
  | none => rw [h] at ha; simp at ha
  | some o =>
    rw [h] at ha
    cases o with
    | none => simp at ha
    | some a' =>
      simp only [Option.bind_some, id, Option.some.injEq] at ha
      rw [ha]

/-- A copied or consumed update fixes its single destination and checks
the newly selected tags in the same store. -/
theorem callArgsMatch_update {P : Type} {c : Ctx Ty} {prog : OwnProgram Ty} {val : Valuation}
    {store : Store} {act : ActId} {a : AState Ty} {evs : List (Ev Ty)} {rows : List RowEvent}
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    {p : RPlace Ty} {fa : Nat} {as : List (Arg Ty)} {ws : List (RPlace Ty)}
    (he : evs.getLast? = some (.update p fa as ws))
    (h : callArgsMatch c prog val store act a evs rows (.call entry args dests resume) = true) :
    variantsProved (fun q => q.holds c.tc val store act) p = true ∧
      ∃ d, dests = [d] ∧ resolvePlace c.tc c.body val store act p = some (.one d) := by
  simp only [callArgsMatch, he, Bool.and_eq_true] at h
  refine ⟨h.1.2, ?_⟩
  have front := h.1.1
  split at front
  · have hm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp front).1).2
    unfold updateMatches at hm
    split at hm
    · exact ⟨_, beq_iff_eq.mp (Bool.and_eq_true_iff.mp hm).1, by assumption⟩
    · contradiction
  · contradiction

/-- The value an update passes its callee is the one its target held. -/
theorem callArgsMatch_value {P : Type} {c : Ctx Ty} {prog : OwnProgram Ty} {val : Valuation}
    {store : Store} {act : ActId} {a : AState Ty} {evs : List (Ev Ty)} {rows : List RowEvent}
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    {p : RPlace Ty} {fa : Nat} {as : List (Arg Ty)} {ws : List (RPlace Ty)}
    (he : evs.getLast? = some (.update p fa as ws))
    (h : callArgsMatch c prog val store act a evs rows (.call entry args dests resume) = true) :
    ∃ v, updateMatches c val store act a (stateBeforeLast c a evs) evs rows p dests v = true := by
  simp only [callArgsMatch, he, Bool.and_eq_true] at h
  have front := h.1.1
  split at front
  · exact ⟨_, (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp front).1).2⟩
  · contradiction

/-- The facts about what a step leaves that the row proofs use. -/
structure StepLeavesFacts {P : Type} (c : Ctx Ty) (prog : OwnProgram Ty) (val : Valuation) (st : Store)
    (act : ActId) (before : Nat → Option Store) (st0 : AState Ty) (node : Node Ty) (store : Store)
    (evs : List RowEvent) (ctl : Control P) : Prop where
  eventSelections :
    (!node.evs.any Ev.checksSavedSelections ||
      eventSelectionsMatch c val (RowEvent.accesses evs) st0 0 0 node.evs) = true
  refBindsMatch : refBindsMatch c val st store act st0 node.evs evs
    (nodeCaptures c val act before st0 node.evs) = true
  boundRefsHeld : boundRefsHeld c.tc val st act store (nodeCaptures c val act before st0 node.evs) = true
  boundSelectorsCovered : boundSelectorsCovered c.tc val st store act
    (capturesThrough c val act before st0 node.evs).input (nodeCaptures c val act before st0 node.evs) = true
  callArgsMatch : callArgsMatch c prog val store act st0 node.evs evs ctl = true
  fitsAfter : fitsAfter c store act st0 node.evs ctl.pendingDest = true
  retFits : retFits c ctl = true
  pendingFit : pendingFit c store st0 node.evs ctl.pendingDest = true
  writesMatchSources : writesMatchSources (keyWidths val) c before (RowEvent.accesses evs) st0 node.evs ctl = true

theorem stepLeaves_parts {P : Type} {c : Ctx Ty} {prog : OwnProgram Ty} {val : Valuation} {st : Store}
    {act : ActId} {st0 : AState Ty} {node : Node Ty} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {before : Nat → Option Store}
    (h : stepLeaves c prog val st act before st0 node store evs ctl = true) :
    StepLeavesFacts c prog val st act before st0 node store evs ctl := by
  revert h
  simp only [stepLeaves, Bool.and_eq_true, and_imp]
  intros
  constructor <;> assumption

/-- The key sets each name the node binds holds are those its holder after
the node records. -/
theorem stepLeaves_selectors {P : Type} {c : Ctx Ty} {prog : OwnProgram Ty} {val : Valuation} {st : Store}
    {act : ActId} {st0 : AState Ty} {node : Node Ty} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {before : Nat → Option Store}
    (h : stepLeaves c prog val st act before st0 node store evs ctl = true) :
    boundSelectorsCovered c.tc val st store act (capturesThrough c val act before st0 node.evs).input
      (nodeCaptures c val act before st0 node.evs) = true :=
  (stepLeaves_parts h).boundSelectorsCovered

omit [DecidableEq Ty] in
/-- A record an atomic statement's begin accounts for writes one of the
statement's bindings of the step's activation, at a node whose last event
begins it. -/
theorem atomicBindMatches_root {act : ActId} {evs : List (Ev Ty)} {r : Root} {ts : List Place}
    {base : RefSupport} (h : atomicBindMatches act evs r ts base = true) :
    ∃ y e, evs.getLast? = some e ∧ y ∈ e.begun ∧ r = .binding act y := by
  unfold atomicBindMatches at h
  cases hl : evs.getLast? with
  | none => simp [hl] at h
  | some e =>
    cases e
    case atomicBegin x q g =>
      simp only [hl, Bool.and_eq_true] at h
      obtain ⟨y, mem, same⟩ := List.any_eq_true.mp h.1.1
      exact ⟨y.1, _, rfl, List.mem_map.mpr ⟨y, mem, rfl⟩, beq_iff_eq.mp same⟩
    all_goals simp [hl] at h

omit [DecidableEq Ty] in
/-- Each binding record of a successful match came from a source
formation in this row or from an atomic statement's begin. -/
theorem matchRefRecords_origin {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
    {begun : Root → List Place → RefSupport → Bool} {bs : List (RefCapture Ty)}
    {rows : List RowEvent} {r : Root} {ts : List Place} {base : RefSupport}
    (h : matchRefRecords tc val st act begun bs rows = true)
    (hm : RowEvent.refBind r ts base ∈ rows) :
    (∃ b ∈ bs, r = .binding act b.name ∧ b.matchesRecord tc val st act ts base = true) ∨
      begun r ts base = true := by
  induction rows generalizing bs with
  | nil => cases hm
  | cons row rows ih =>
    cases row with
    | access a v =>
      simp only [matchRefRecords] at h
      exact ih h (by simpa using hm)
    | refBind root targets q =>
      cases bs with
      | nil =>
        simp only [matchRefRecords, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hm with he | he
        · cases he; exact .inr h.1
        · exact ih h.2 he
      | cons b bs =>
        rw [matchRefRecords] at h
        split at h
        · rename_i eq
          obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp h
          rcases List.mem_cons.mp hm with he | he
          · cases he
            exact .inl ⟨b, List.mem_cons_self, beq_iff_eq.mp eq, here⟩
          · rcases ih rest he with ⟨x, hx, hw⟩ | ht
            · exact .inl ⟨x, List.mem_cons_of_mem _ hx, hw⟩
            · exact .inr ht
        · obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp h
          rcases List.mem_cons.mp hm with he | he
          · cases he; exact .inr here
          · exact ih rest he

theorem captureEvent_names (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (s : CaptureState Ty) (e : Ev Ty) :
    (captureEvent c val act before s e).rev.map RefCapture.name =
      e.boundRefs.reverse ++ s.rev.map RefCapture.name := by
  simp [captureEvent, List.map_reverse, List.map_map, Function.comp_def]

theorem captureFold_names (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (s : CaptureState Ty) (evs : List (Ev Ty)) :
    ((evs.foldl (captureEvent c val act before) s).rev.map RefCapture.name).reverse =
      (s.rev.map RefCapture.name).reverse ++ evs.flatMap Ev.boundRefs := by
  induction evs generalizing s with
  | nil => simp
  | cons e evs ih =>
    rw [List.foldl_cons, ih, captureEvent_names]
    simp [List.reverse_append, List.append_assoc]

/-- A node's captures are named by its events' bound references, in order. -/
theorem nodeCaptures_names (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (a : AState Ty) (evs : List (Ev Ty)) :
    (nodeCaptures c val act before a evs).map RefCapture.name = evs.flatMap Ev.boundRefs := by
  simpa [nodeCaptures, capturesThrough, List.map_reverse] using
    captureFold_names c val act before ⟨a, 0, 0, []⟩ evs

/-- The conjunct of `RealizesOn` that carries the captured symbols the
frames' valid references name across a step (`CapturesKeptOn`). -/
theorem capturesKept_of_realizes {C P : Type} [Code C P] {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop} {R : SeqRun C P Ty} (h : R.RealizesOn on over)
    {m m' : Machine P} {src : StepSource} (cross : over m src m') :
    R.capturesKeptOn m m' src := by
  unfold SeqRun.RealizesOn at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hk, _⟩ := h
  exact hk m m' src cross

/-- Transport on the selected strand edge. -/
theorem capturesKept_step {C P : Type} [Code C P] {R : SeqRun C P Ty}
    (m m' : Machine P) (s : StrandId) (h : R.capturesKeptOn m m' (.strand s))
    (t t' : StrandId) (st st' : Strand P) (g g' : Frame P)
    (reach : R.At m) (step : R.Goes m (.strand s) m')
    (hst : m.strand? t = some st) (hg : g ∈ st.frames) (hst' : m'.strand? t' = some st') (act : g'.act = g.act) :
    (∀ rest, st'.frames = g' :: rest → (R.Stays m m' (.strand s) t st ∧ R.val m' g' = R.val m g) ∨
      ∀ fn j b a, R.nodeOf g'.point = some (fn, j) → R.prog[fn]? = some b →
      (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) →
      CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g') m'.store g'.act ∧
      HeaderLayouts R.tc b (reboundAt b j) a (R.val m' g') m'.store (stackRootTy R.prog R.nodeOf st'.frames m'.store) g'.act) ∧
    (∀ rest g0 rest', st.frames = g :: rest → st'.frames = g0 :: rest' → g' ∈ rest' →
      ∀ fn j b a, R.nodeOf g'.point = some (fn, j) → R.prog[fn]? = some b →
      (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) →
      CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g') m'.store g'.act ∧
      HeaderLayouts R.tc b (reboundAt b j) a (R.val m' g') m'.store (stackRootTy R.prog R.nodeOf st'.frames m'.store) g'.act) ∧
    (∀ g0 rest g1 rest', st.frames = g0 :: rest → g ∈ rest → st'.frames = g1 :: rest' → g' ∈ rest' →
      R.val m' g' = R.val m g) :=
  h t t' st st' g g' reach (fun e => by cases e) step hst hg hst' act

/-! ## Valuations that agree on the symbols read -/

/-- `List.all` of two predicates that agree on the list's members. -/
theorem own_all_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.all_cons]
    rw [h y List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- `List.any` of two predicates that agree on the list's members. -/
theorem own_any_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.any_cons]
    rw [h y List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

omit [DecidableEq Ty] in
/-- One step selects the same under two valuations equal on its symbols. -/
theorem selStep_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} (sel : Sel) (s : StepR Ty)
    (h : ∀ i ∈ s.syms, v i = w i) : selStep tc v st sel s = selStep tc w st sel s := by
  cases s with
  | deref => cases sel <;> rfl
  | field _ => cases sel <;> rfl
  | payload _ _ => cases sel <;> rfl
  | key i | keys i | index _ i =>
    have hi : v i = w i := h i (by simp [StepR.syms])
    cases sel <;> simp only [selStep, hi]
  | segment t i =>
    have hi : v i = w i := h i (by simp [StepR.syms])
    cases sel <;> simp only [selStep, hi]
  | range t lo hi =>
    have hl : v lo = w lo := h lo (by simp [StepR.syms])
    have hh : v hi = w hi := h hi (by simp [StepR.syms])
    cases sel <;> simp only [selStep, hl, hh]
  | segAll _ => cases sel <;> rfl
  | page t k =>
    have hk : v k = w k := h k (by simp [StepR.syms])
    cases sel <;> simp only [selStep, hk]
  | part _ _ | content => cases sel <;> rfl
  | measure _ => cases sel <;> rfl

omit [DecidableEq Ty] in
/-- Steps from one selection select the same under two valuations equal on
their symbols. -/
theorem foldl_selStep_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} :
    ∀ (ss : List (StepR Ty)) (init : Option Sel), (∀ i ∈ ss.flatMap StepR.syms, v i = w i) →
      ss.foldl (fun acc s => acc.bind fun sel => selStep tc v st sel s) init =
        ss.foldl (fun acc s => acc.bind fun sel => selStep tc w st sel s) init
  | [], _, _ => rfl
  | s :: ss, init, h => by
    simp only [List.foldl_cons]
    have hs : ∀ i ∈ s.syms, v i = w i := fun i hi =>
      h i (List.mem_flatMap.mpr ⟨s, List.mem_cons_self, hi⟩)
    have hrest : ∀ i ∈ ss.flatMap StepR.syms, v i = w i := fun i hi => by
      obtain ⟨s', hs', hi'⟩ := List.mem_flatMap.mp hi
      exact h i (List.mem_flatMap.mpr ⟨s', List.mem_cons_of_mem _ hs', hi'⟩)
    have hb : (init.bind fun sel => selStep tc v st sel s) = (init.bind fun sel => selStep tc w st sel s) := by
      cases init with
      | none => rfl
      | some sel => exact selStep_congr sel s hs
    rw [hb]
    exact foldl_selStep_congr ss _ hrest

omit [DecidableEq Ty] in
/-- A place selects the same under two valuations equal on its symbols. -/
theorem concretize_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} {act : ActId} (p : RPlace Ty)
    (h : ∀ i ∈ p.steps.flatMap StepR.syms, v i = w i) :
    concretize tc v st act p = concretize tc w st act p := by
  unfold concretize
  exact foldl_selStep_congr p.steps _ h

omit [DecidableEq Ty] in
/-- A place is bounded in a store under two valuations equal on its
symbols alike. -/
theorem boundedIn_holds_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} {act : ActId} (p : RPlace Ty)
    (h : ∀ i ∈ p.steps.flatMap StepR.syms, v i = w i) :
    boundedIn (fun q => q.holds tc v st act) p = boundedIn (fun q => q.holds tc w st act) p := by
  unfold boundedIn
  apply own_all_congr
  intro n _
  try dsimp only
  have hpre : ∀ i ∈ (p.take n).steps.flatMap StepR.syms, v i = w i := by
    intro i hi
    obtain ⟨s', hs', hi'⟩ := List.mem_flatMap.mp hi
    exact h i (List.mem_flatMap.mpr ⟨s', List.mem_of_mem_take hs', hi'⟩)
  have hlen : lenOf tc v st act (p.take n) = lenOf tc w st act (p.take n) := by
    unfold lenOf
    rw [concretize_congr (p.take n) hpre]
  cases hs : p.steps[n]? with
  | none => rfl
  | some s =>
    have hsyms : ∀ i ∈ s.syms, v i = w i := by
      intro i hi
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hs
      have hmem : s ∈ p.steps := heq ▸ List.getElem_mem hlt
      exact h i (List.mem_flatMap.mpr ⟨s, hmem, hi⟩)
    cases s with
    | deref => rfl
    | field _ => rfl
    | payload _ _ => rfl
    | index t i | segment t i =>
      have hi : v i = w i := hsyms i (by simp [StepR.syms])
      simp only [Query.holds, hlen, hi]
    | range t lo hi =>
      have hh : v hi = w hi := hsyms hi (by simp [StepR.syms])
      simp only [Query.holds, hlen, hh]
    | key _ | keys _ | segAll _ | content => rfl
    | page t i =>
      have hi : v i = w i := hsyms i (by simp [StepR.syms])
      simp only [Query.holds, concretize_congr (p.take n) hpre, hi]
    | part _ _ => rfl
    | measure _ => rfl

omit [DecidableEq Ty] in
theorem stepShaped_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} (sel : Sel) (s : StepR Ty)
    (h : ∀ i ∈ s.syms, v i = w i) :
    sel.stepShaped tc v st s = sel.stepShaped tc w st s := by
  cases s with
  | segment t i =>
    have hi := h i (by simp [StepR.syms])
    cases sel <;> simp only [Sel.stepShaped, hi]
  | range t lo hi =>
    have hl := h lo (by simp [StepR.syms])
    have hh := h hi (by simp [StepR.syms])
    simp only [Sel.stepShaped, hl, hh]
  | _ => rfl

omit [DecidableEq Ty] in
theorem shapedAlong_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} {act : ActId} (p : RPlace Ty)
    (h : ∀ i ∈ p.steps.flatMap StepR.syms, v i = w i) :
    shapedAlong tc v st act p = shapedAlong tc w st act p := by
  unfold shapedAlong
  apply own_all_congr
  intro n _
  try dsimp only
  have hpre : ∀ i ∈ (p.take n).steps.flatMap StepR.syms, v i = w i := by
    intro i hi
    obtain ⟨s, hs, hi'⟩ := List.mem_flatMap.mp hi
    exact h i (List.mem_flatMap.mpr ⟨s, List.mem_of_mem_take hs, hi'⟩)
  cases hs : p.steps[n]? with
  | none => rfl
  | some s =>
    have hsyms : ∀ i ∈ s.syms, v i = w i := by
      intro i hi
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hs
      exact h i (List.mem_flatMap.mpr ⟨s, heq ▸ List.getElem_mem hlt, hi⟩)
    simp only [concretize_congr (p.take n) hpre, stepShaped_congr _ s hsyms]

omit [DecidableEq Ty] in
/-- The symbols of a location's known prefix are among its captured symbols. -/
theorem Loc.mem_syms_of_known {l : Loc Ty} {i : Sym} (hi : i ∈ l.known.steps.flatMap StepR.syms) :
    i ∈ l.syms := by
  cases l with
  | path p => exact hi
  | cover a t suf _ => exact List.mem_append.mpr (.inl hi)

omit [DecidableEq Ty] in
/-- A location holds a reference in a store under two valuations equal on the
symbols of its known prefix alike (`locHolds`). -/
theorem locHolds_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} {act : ActId} (l : Loc Ty)
    (ts : List Place) (base : Option RunBase) (h : ∀ i ∈ l.known.steps.flatMap StepR.syms, v i = w i) :
    locHolds tc v st act l ts base = locHolds tc w st act l ts base := by
  have hb : l.boundedAt tc v st act = l.boundedAt tc w st act := by
    unfold Loc.boundedAt
    rw [boundedIn_holds_congr l.known h, shapedAlong_congr l.known h]
  have hs : locSelects tc v st act l ts base = locSelects tc w st act l ts base := by
    cases l with
    | path p =>
      have hc := concretize_congr (tc := tc) (st := st) (act := act) p h
      simp only [locSelects, hc]
    | cover a t s crossed =>
      have hc := concretize_congr (tc := tc) (st := st) (act := act) a h
      have hf : concretizesB tc v st act (.cover a t s crossed) = concretizesB tc w st act (.cover a t s crossed) := by
        funext q
        simp only [concretizesB, hc]
      simp only [locSelects, hf, hc]
  unfold locHolds
  rw [hs, hb]

end

section Results

variable {Ty : Type} [DecidableEq Ty] {b : Body Ty} {ds : List String} {ts : List Ty}

theorem resultsTyped_nodup (h : resultsTyped b ds ts = true) : ds.Nodup :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem resultsTyped_map (h : resultsTyped b ds ts = true) :
    ds.map b.decl? = ts.map fun t => some (t, BindMode.own) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

theorem resultsTyped_length (h : resultsTyped b ds ts = true) : ds.length = ts.length := by
  simpa using congrArg List.length (resultsTyped_map h)

/-- The binding a result goes to is an own binding of the result's type. -/
theorem resultsTyped_at (h : resultsTyped b ds ts = true) {i : Nat} {x : String} (hx : ds[i]? = some x) :
    ∃ t, ts[i]? = some t ∧ b.decl? x = some (t, .own) := by
  have same := congrArg (fun l => l[i]?) (resultsTyped_map h)
  simp only [List.getElem?_map, hx, Option.map_some] at same
  cases ht : ts[i]? with
  | none => rw [ht] at same; cases same
  | some t =>
    rw [ht] at same
    exact ⟨t, rfl, Option.some.inj same⟩

/-- One destination receives the only result. -/
theorem resultsTyped_one {x : String} (h : resultsTyped b [x] ts = true) :
    ∃ t, ts = [t] ∧ b.decl? x = some (t, .own) := by
  obtain ⟨t, ht, decl⟩ := resultsTyped_at h (i := 0) rfl
  have len := resultsTyped_length h
  match ts, len, ht with
  | [_], _, rfl => exact ⟨_, rfl, decl⟩

/-- A call with destinations binds its callee's results in order. -/
theorem evTyped_dests {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn f : Nat} {cb : Body Ty} {args : List (Arg Ty)}
    {ws : List (RPlace Ty)} {tail : Bool} (h : evTyped tc prog fn b (.call f args ws ds tail) = true)
    (callee : prog[f]? = some cb) (some_ : ds ≠ []) : resultsTyped b ds cb.results = true := by
  simp only [evTyped, callee, Bool.and_eq_true] at h
  have typed := h.2
  cases ds with
  | nil => exact absurd rfl some_
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_or, Bool.and_eq_true] at typed
    exact typed.1

/-- The binding a call's result goes to is an own binding of its type. -/
theorem evTyped_dest_at {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn f : Nat} {cb : Body Ty}
    {args : List (Arg Ty)} {ws : List (RPlace Ty)} {tail : Bool}
    (h : evTyped tc prog fn b (.call f args ws ds tail) = true) (callee : prog[f]? = some cb) {i : Nat} {x : String}
    (hx : ds[i]? = some x) : ∃ t, cb.results[i]? = some t ∧ b.decl? x = some (t, .own) :=
  resultsTyped_at (evTyped_dests h callee fun none_ => by rw [none_] at hx; cases hx) hx

end Results

end Kernel

namespace Kernel.ReleaseOwners

variable {Ty : Type}

variable {ok : String → Prop}

variable [DecidableEq Ty]

variable {tc : TypeCells Ty}

def afterEvents (c : Ctx Ty) (a : AState Ty) (es : List (Ev Ty)) :=
  es.foldl (fun s e => (evStep c s e).1) a

variable {C P : Type} [Code C P] {R : SeqRun C P Ty} {s : StrandId} {fn j : Nat} {b : Body Ty}
  {node : Node Ty} {a : AState Ty} {evs : List RowEvent}

/-- A successful program-wide event check holds at each event in the state left by its prefix. -/
theorem check_at (ok : Nat → Body Ty → Ctx Ty → AState Ty → Ev Ty → Bool)
    (hg : programEvsAll R.tc R.pr R.prog ok = true)
    (hb : R.prog[fn]? = some b) (hj : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    {pre post : List (Ev Ty)} {e : Ev Ty} (h : node.evs = pre ++ e :: post) :
    let c := ctxAt R.tc (R.pr fn) b j
    ok fn b c (afterEvents c a pre) e = true := by
  have hi := Realized.ins_of_stateAt hb ha
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨lj, _⟩ := List.getElem?_eq_some_iff.mp hj
  unfold programEvsAll at hg
  have hf := List.all_eq_true.mp hg fn (List.mem_range.mpr lt)
  simp only [hb] at hf
  have hn := List.all_eq_true.mp hf j (List.mem_range.mpr lj)
  simp only [hi, hj, Option.bind_some, id, h] at hn
  let c := ctxAt R.tc (R.pr fn) b j
  let step := fun (acc : Bool × AState Ty) (d : Ev Ty) =>
    (acc.1 && ok fn b c acc.2 d, (evStep c acc.2 d).1)
  have state (es : List (Ev Ty)) (z : Bool × AState Ty) :
      (es.foldl step z).2 = afterEvents c z.2 es := by
    induction es generalizing z with
    | nil => rfl
    | cons d ds ih => exact ih (step z d)
  have kept (es : List (Ev Ty)) (z : Bool × AState Ty) :
      (es.foldl step z).1 = true → z.1 = true := by
    induction es generalizing z with
    | nil => exact id
    | cons d ds ih => exact fun ht => (Bool.and_eq_true_iff.mp (ih (step z d) ht)).1
  change ((pre ++ e :: post).foldl step (true, a)).1 = true at hn
  rw [List.foldl_append, List.foldl_cons] at hn
  have ht := (Bool.and_eq_true_iff.mp (kept post _ hn)).2
  change ok fn b c (pre.foldl step (true, a)).2 e = true at ht
  rw [state] at ht
  exact ht

end Kernel.ReleaseOwners
