import Whitefoot.TypeProof.Sources

/-! # Sources and reports of CONST-1

Name resolution reads both operands of every const token. The semantic
check reads a slot, which keeps the scope of the writer and the site of
the application that receives the argument.
-/

namespace Kernel
namespace L3

open Modules (Program Params ModId FileId DeclView Site TyW WTok indexed)

private theorem indexed_iff {α : Type} {xs : List α} {i : Nat} {x : α} :
    (i, x) ∈ indexed xs ↔ xs[i]? = some x := by
  unfold indexed
  constructor
  · intro h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hj
    have bound : j < xs.length := by simpa using lt
    rw [List.getElem_zip, List.getElem_range] at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact List.getElem?_eq_getElem bound
  · intro h
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp h
    have bound : i < ((List.range xs.length).zip xs).length := by simpa using lt
    simpa [List.getElem_zip] using List.getElem_mem bound

/-! ## Module reports -/

-- Both lists survive the filtering of coarser diagnostics in argumentReports.
private theorem module_report {pr : Params} {l3 : L3Params} {p : Program} {m : ModId}
    {f : FileId} {d : DeclView} (hd : (f, d) ∈ moduleDecls p m) {bad : Staged}
    (h : let sc := NameScope.of pr l3 p m f d
         bad ∈ constResolution sc ∨ bad ∈ (d.constSlots sc).flatMap ConstSlot.faults) :
    bad ∈ moduleStaged pr l3 p m := by
  let sc := NameScope.of pr l3 p m f d
  let inv := Inventory.ofProgram pr l3 p
  unfold moduleStaged
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(sc, d, typeDeclState sc inv), ?_, ?_⟩))))
  · exact List.mem_map.mpr ⟨(sc, d), List.mem_map.mpr ⟨(f, d), hd, rfl⟩, rfl⟩
  · refine List.mem_append_left _ (List.mem_append.mpr ?_)
    rcases h with name | slot
    · exact .inl (List.mem_append_right _ name)
    · exact .inr slot

private theorem name_failure {sc : NameScope} {n : String} {pt : Point} {site : Site} {miss : Miss}
    (failed : lookup sc (constNameUse n pt site) = .error miss) :
    ∃ r, missRejection (constNameUse n pt site) miss = some r := by
  cases miss with
  | qualified =>
    -- A const term is one unqualified identifier.
    have single : (constNameUse n pt site).path.single? = some n := rfl
    have lexical : ((constNameUse n pt site).domain == .label) = false := rfl
    have other (b : Bool) (os : List String) (cs : List DeclClass) :
        (if b then Except.error (Miss.invisible os) else Except.error (Miss.absent cs)) ≠
          (Except.error Miss.qualified : Except Miss Found) := by
      cases b <;> simp
    simp only [lookup, single, lexical, Bool.false_eq_true, ↓reduceIte] at failed
    cases hc : sc.candidates (constNameUse n pt site) with
    | nil =>
      rw [hc] at failed
      exact (other _ _ _ failed).elim
    | cons x xs =>
      cases xs <;> rw [hc] at failed
      · cases failed
      · exact (other _ _ _ failed).elim
  | _ => exact ⟨_, rfl⟩

private theorem lookup_reports {pr : Params} {l3 : L3Params} {p : Program} {m : ModId}
    {f : FileId} {d : DeclView} (hd : (f, d) ∈ moduleDecls p m) :
    ConstLookups (NameScope.of pr l3 p m f d) (moduleStaged pr l3 p m) := by
  simp only [ConstLookups]
  intro root tok pt w s c hw hc
  intro n site operand miss failed
  obtain ⟨r, hr⟩ := name_failure failed
  refine ⟨r, hr, module_report hd (.inl ?_)⟩
  refine List.mem_flatMap.mpr ⟨(root, pt, w, s), indexed_iff.mpr hw, ?_⟩
  refine List.mem_flatMap.mpr ⟨(tok, .const c), indexed_iff.mpr hc, ?_⟩
  refine List.mem_flatMap.mpr ⟨constNameUse n pt site, ?_, ?_⟩
  · change constNameUse n pt site ∈ constUses c pt (d.sitesAt root tok s)
    unfold constUses
    rcases operand with ⟨left, rfl⟩ | ⟨op, mode, right, rfl⟩
    · apply List.mem_append_left
      simp [left, NameScope.of]
    · apply List.mem_append_right
      simp [right, NameScope.of]
  · simp [lookupFault, failed, hr]

private theorem slot_reports {pr : Params} {l3 : L3Params} {p : Program} {m : ModId}
    {f : FileId} {d : DeclView} (hd : (f, d) ∈ moduleDecls p m) :
    ∀ slot ∈ d.constSlots (NameScope.of pr l3 p m f d), ∀ bad ∈ slot.faults,
      bad ∈ moduleStaged pr l3 p m := by
  intro slot hs bad hb
  exact module_report hd (.inr (List.mem_flatMap.mpr ⟨slot, hs, hb⟩))

/-! ## Where written items are inspected

A signature type is already a root. An argument written separately
from its head is part of the flattened list in the reconstructed root.
-/

private def Rooted (d : DeclView) (x : ConstRoot) : Prop :=
  ∀ c, WTok.const c ∈ x.2.1 →
    ∃ w s, (x.1, w, s) ∈ d.constRoots ∧ WTok.const c ∈ w

private theorem whole {d : DeclView} {x : ConstRoot} (h : x ∈ d.constRoots) : Rooted d x :=
  fun _ hc => ⟨x.2.1, x.2.2, h, hc⟩

private theorem header_root {d : DeclView} {x : ConstRoot} (h : x ∈ d.constHeader) : Rooted d x :=
  whole (by simp only [Modules.DeclView.constRoots, List.mem_append, h, true_or])

private theorem argument_root {d : DeclView} {pt : Point} {s : Site} {xs : List TyW}
    (head : Nat → WTok) {w : TyW} (hw : w ∈ xs) (h : appRoot pt s head xs ∈ d.constRoots) :
    Rooted d (pt, w, s) := by
  intro c hc
  refine ⟨head xs.length :: xs.flatten, s, h, List.mem_cons_of_mem _ ?_⟩
  exact List.mem_flatten.mpr ⟨w, hw, hc⟩

private theorem entry_root {d : DeclView} {e : Modules.BindEntry} (he : e ∈ d.entries) :
    appRoot none e.site (WTok.fnArg e.fn) e.targs ∈ d.constRoots := by
  simp only [Modules.DeclView.constRoots, List.mem_append]
  exact .inl (.inl (.inr (List.mem_map.mpr ⟨e, he, rfl⟩)))

private theorem call_item {d : DeclView} {i : Nat} {c : Modules.CallW} (h : (i, c) ∈ d.writtenCalls)
    {w : TyW} (hw : w ∈ c.bare ++ c.targs) : Rooted d (some i, w, c.site) := by
  have nonempty {xs : List TyW} (mem : w ∈ xs) : xs.isEmpty = false := by
    cases xs with
    | nil => contradiction
    | cons => rfl
  rcases List.mem_append.mp hw with bare | targs
  · apply argument_root (WTok.name c.callee) bare
    simp only [Modules.DeclView.constRoots, List.mem_append]
    refine .inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨(i, c), h, ?_⟩)))))
    apply List.mem_append_right
    simp [nonempty bare]
  · apply argument_root (WTok.fnArg c.callee) targs
    simp only [Modules.DeclView.constRoots, List.mem_append]
    refine .inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨(i, c), h, ?_⟩)))))
    apply List.mem_append_left
    simp [nonempty targs]

private theorem written_type {d : DeclView} {x : ConstRoot} (h : x ∈ d.writtenTypes) : Rooted d x := by
  simp only [Modules.DeclView.writtenTypes, List.mem_append] at h
  rcases h with ((((param | gen) | field) | constTy) | stmt) | call
  · apply header_root
    simp only [Modules.DeclView.constHeader, List.mem_append, param, true_or, or_true]
  · apply whole
    simp only [Modules.DeclView.constRoots, List.mem_append, gen, true_or, or_true]
  · apply header_root
    simp only [Modules.DeclView.constHeader, List.mem_append, field, true_or, or_true]
  · apply header_root
    simp only [Modules.DeclView.constHeader, List.mem_append, constTy, or_true]
  · obtain ⟨⟨i, t⟩, ht, mem⟩ := List.mem_flatMap.mp stmt
    rcases List.mem_append.mp mem with lit | destr
    · apply whole
      simp only [Modules.DeclView.constRoots, List.mem_append]
      exact .inr (List.mem_flatMap.mpr ⟨(i, t), ht, lit⟩)
    · dsimp only at destr
      split at destr
      · rename_i q args _ _ _ _ kind
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp destr
        apply argument_root (WTok.name q) hw
        simp only [Modules.DeclView.constRoots, List.mem_append]
        refine .inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨(i, t), ht, ?_⟩))))
        simp [kind]
      · contradiction
  · obtain ⟨⟨i, c⟩, hc, mem⟩ := List.mem_flatMap.mp call
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
    exact call_item hc hw

private theorem raw_item {d : DeclView} {x : ConstRoot} (h : x ∈ rawItems d) : Rooted d x := by
  simp only [rawItems, List.mem_append] at h
  rcases h with ((((types | formal) | member) | entry) | binding) | init
  · exact written_type types
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp formal
    obtain ⟨sig, hs, mem⟩ := List.mem_flatMap.mp hw
    obtain ⟨arg, ha, rfl⟩ := List.mem_map.mp mem
    apply header_root
    simp only [Modules.DeclView.constHeader, List.mem_append]
    exact .inl (.inl (.inl (.inr
      (List.mem_flatMap.mpr ⟨sig, hs, List.mem_map.mpr ⟨arg, ha, rfl⟩⟩))))
  · obtain ⟨mem, hm, item⟩ := List.mem_flatMap.mp member
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp item
    obtain ⟨arg, ha, rfl⟩ := List.mem_map.mp hw
    apply header_root
    simp only [Modules.DeclView.constHeader, List.mem_append]
    exact .inl (.inl (.inr
      (List.mem_flatMap.mpr ⟨mem, hm, List.mem_map.mpr ⟨arg, ha, rfl⟩⟩)))
  · obtain ⟨e, he, item⟩ := List.mem_flatMap.mp entry
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp item
    exact argument_root _ hw (entry_root he)
  · cases hb : d.bindsTo with
    | none => simp [hb] at binding
    | some pair =>
      obtain ⟨q, args⟩ := pair
      simp only [hb, Option.map_some, Option.getD_some] at binding
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp binding
      apply argument_root (WTok.name q) hw
      have hdr : appRoot none d.site (WTok.name q) args ∈ d.constHeader := by
        simp [Modules.DeclView.constHeader, hb]
      simp only [Modules.DeclView.constRoots, List.mem_append, hdr, true_or]
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp init
    apply whole
    simp only [Modules.DeclView.constRoots, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨c, hc, rfl⟩))))))

private theorem written_root (sc : NameScope) (pt : Point) (s : Site) (w : TyW)
    (hw : WrittenItem sc pt s w) : Rooted sc.d (pt, w, s) := by
  rcases hw with raw | ⟨rfl, e, he, rfl, rfl⟩
  · exact raw_item raw
  · exact whole (entry_root he)

/-! ## Semantic diagnostics at an existing slot -/

-- Changing the diagnostic span leaves candidate selection unchanged.
private theorem lookup_site (sc : NameScope) (u : NameUse) (s : Site) :
    lookup sc { u with site := s } = lookup sc u := by
  rfl

private theorem group_site (sc : NameScope) (pt : Point) (s : Site) (q : Modules.Path) :
    groupTarget sc pt s q = groupTarget sc pt default q := by
  unfold groupTarget
  rw [show lookup sc (groupUse q pt s) = lookup sc (groupUse q pt default) from
    lookup_site sc (groupUse q pt default) s]

private theorem term_facts {sc : NameScope} {pt : Point} {s : Site} {t : Modules.CTerm} {a : CArg}
    (h : elabCTerm sc pt s t = .ok a) :
    (∀ s', elabCTerm sc pt s' t = .ok a) ∧
    (a.closed = true → ctermSymbolic sc pt s t = false) := by
  cases t with
  | num n => exact ⟨fun _ => h, fun _ => rfl⟩
  | name n =>
    simp only [elabCTerm] at h
    cases e : lookup sc (constNameUse n pt s) with
    | error miss => rw [e] at h; contradiction
    | ok f =>
      constructor
      · intro s'
        simp only [elabCTerm, show lookup sc (constNameUse n pt s') = .ok f from
          (lookup_site sc (constNameUse n pt s) s').trans e]
        rw [e] at h
        cases f with
        | «local» _ => exact h
        | target target _ => cases target <;> exact h
      · cases f with
        | target _ _ => simp [ctermSymbolic, e]
        | «local» l =>
          rw [e] at h
          cases h
          intro closed
          contradiction

private theorem const_facts {sc : NameScope} {pt : Point} {s : Site} {c : Modules.ConstW} {a : CArg}
    (h : elabConst sc pt s c = .ok a) :
    (∀ s', elabConst sc pt s' c = .ok a) ∧
    (a.closed = true →
      (c.left :: (c.op.map (·.2.2)).toList).any (ctermSymbolic sc pt s) = false) := by
  obtain ⟨l, _ | ⟨op, mode, r⟩⟩ := c
  · cases hl : elabCTerm sc pt s l with
    | error err => simp only [elabConst, hl] at h; cases h
    | ok x =>
      simp only [elabConst, hl] at h
      cases h
      obtain ⟨left, fixed⟩ := term_facts hl
      exact ⟨fun s' => by simp only [elabConst, left s']; rfl,
        fun closed => by simp [fixed closed]⟩
  · cases hl : elabCTerm sc pt s l with
    | error err => simp only [elabConst, hl] at h; cases h
    | ok x =>
      cases hr : elabCTerm sc pt s r with
      | error err => simp only [elabConst, hl, hr] at h; cases h
      | ok y =>
        simp only [elabConst, hl, hr] at h
        cases h
        obtain ⟨left, fixedL⟩ := term_facts hl
        obtain ⟨right, fixedR⟩ := term_facts hr
        refine ⟨fun s' => by simp only [elabConst, left s', right s']; rfl, ?_⟩
        intro closed
        simp only [CArg.closed, Bool.and_eq_true] at closed
        simp [fixedL closed.1, fixedR closed.2]

-- Condition 3 reports just the first mismatch, in operand order.
private theorem first_mapped {α β γ : Type} {xs : List α} {f : α → Option β}
    (report : β → γ) {answer : Option β} (hm : xs.findSome? f = answer)
    {g : α → Option γ} {fallback : List γ} (eq : ∀ x, g x = (f x).map report) :
    (if !(xs.filterMap g).isEmpty then (xs.filterMap g).take 1 else fallback) =
      (answer.map fun x => [report x]).getD fallback := by
  subst answer
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f x <;> simp only [List.filterMap_cons, List.findSome?_cons, eq, hx,
      Option.map_none, Option.map_some]
    · exact ih
    · rfl

private theorem typed_reports {a : ConstSlot} {ty : Ty} {errors : List Staged}
    (incl : ∀ bad ∈ a.faults, bad ∈ errors) (recv : a.receiver = some ty) :
    WrittenReports a ty errors := by
  let report := fun p : String × Ty =>
    (Modules.Stage.semantic, condRej "CONST-1" 3 a.sites.argument [p.1, p.2.text, ty.text])
  simp only [ConstSlot.faults, recv, constSemantics] at incl
  dsimp only [WrittenReports]
  split
  next mode =>
    rw [ite_eq_left mode] at incl
    exact incl _ List.mem_cons_self
  next mode =>
    rw [ite_eq_right mode] at incl
    split
    all_goals
      rename_i hm
      rw [first_mapped report hm] at incl
      · first
        | exact incl _ List.mem_cons_self
        | intro arg fault elaborated closed failed
          have fixed := (const_facts elaborated).2 closed
          apply incl
          simp only [fixed, Bool.false_eq_true, ↓reduceIte, elaborated]
          simp [const4Fault, failed]
      intro t
      cases t with
      | num _ => rfl
      | name n =>
        cases ctermTy a.source a.point a.sites.argument (.name n) with
        | none => rfl
        | some tt =>
          by_cases ht : (tt == ty) = true <;> simp only [ht, ↓reduceIte] <;> rfl

/-! ## Slot keys and application boundaries -/

private def key (a : ConstSlot) := (a.root, a.head, a.position)

private theorem indices_unique {α : Type} (xs : List α) :
    ((indexed xs).map Prod.fst).Nodup := by
  have proj : ∀ (ns : List Nat) (ys : List α), ns.length = ys.length →
      (ns.zip ys).map Prod.fst = ns := by
    intro ns
    induction ns with
    | nil => intro ys _; rfl
    | cons n ns ih =>
      intro ys eq
      cases ys with
      | nil => simp at eq
      | cons y ys => rw [List.zip_cons_cons, List.map_cons, ih ys (by simpa using eq)]
  rw [indexed, proj _ _ (by simp)]
  exact List.nodup_range

private theorem step_fields {sc : NameScope} {pt : Point} {s : Site} {root head j : Nat}
    {ps : List XParam} {step : ConstStep} {a : ConstSlot}
    (h : stepSlot sc pt s root head ps j step = some a) :
    a.root = root ∧ a.head = head ∧ a.position = j ∧
      a.sites = sc.d.sitesAt root a.token s ∧ a.receiver = slotReceiver ps j := by
  cases step with
  | other => cases h
  | direct tok c => cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | binding tok src k =>
    simp only [stepSlot] at h
    obtain ⟨⟨owner, atTok, value⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem app_mem {sc : NameScope} {pt : Point} {s : Site} {root head : Nat}
    {ps : List XParam} {items : List TyW} {a : ConstSlot} :
    a ∈ applicationSlots sc pt s root head ps items ↔
      ∃ step, (constSteps sc pt (head + 1) items)[a.position]? = some step ∧
        stepSlot sc pt s root head ps a.position step = some a := by
  unfold applicationSlots
  constructor
  · intro h
    obtain ⟨⟨j, step⟩, hj, hs⟩ := List.mem_filterMap.mp h
    have pos := (step_fields hs).2.2.1
    rw [pos]
    exact ⟨step, indexed_iff.mp hj, hs⟩
  · rintro ⟨step, hj, hs⟩
    exact List.mem_filterMap.mpr ⟨(a.position, step), indexed_iff.mpr hj, hs⟩

private theorem keys_filter {α : Type} (f : Nat × α → Option ConstSlot)
    (atIndex : ∀ i x a, f (i, x) = some a → a.position = i)
    (xs : List (Nat × α)) (nd : (xs.map Prod.fst).Nodup) :
    ((xs.filterMap f).map key).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨i, x⟩ := x
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.filterMap_cons]
    cases h : f (i, x) with
    | none => exact ih tail
    | some a =>
      refine List.nodup_cons.mpr ⟨?_, ih tail⟩
      intro bad
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp bad
      obtain ⟨⟨j, y⟩, mem, got⟩ := List.mem_filterMap.mp hb
      have same : b.position = a.position := congrArg (fun k => k.2.2) eq
      rw [atIndex j y b got, atIndex i x a h] at same
      exact fresh (List.mem_map.mpr ⟨(j, y), mem, same⟩)

private def Block (root head : Nat) (xs : List ConstSlot) : Prop :=
  (xs.map key).Nodup ∧ ∀ a ∈ xs, a.root = root ∧ a.head = head

private theorem app_block (sc : NameScope) (pt : Point) (s : Site) (root head : Nat)
    (ps : List XParam) (items : List TyW) :
    Block root head (applicationSlots sc pt s root head ps items) := by
  constructor
  · apply keys_filter _ _ _ (indices_unique _)
    intro j step a h
    exact (step_fields h).2.2.1
  · intro a ha
    obtain ⟨_, _, hs⟩ := app_mem.mp ha
    exact ⟨(step_fields hs).1, (step_fields hs).2.1⟩

private theorem head_block (sc : NameScope) (pt : Point) (s : Site) (root head : Nat)
    (tok : WTok) (ts : TyW) : Block root head (slotsAt sc pt s root head tok ts) := by
  have empty : Block root head [] := ⟨.nil, by simp⟩
  cases tok <;> simp only [slotsAt]
  all_goals repeat' first | exact empty | apply app_block | split

private theorem suffix_block (sc : NameScope) (pt : Point) (s : Site) (root head : Nat) (ts : TyW) :
    let xs := slotsIn sc pt s root head ts
    (xs.map key).Nodup ∧ ∀ a ∈ xs, a.root = root ∧ head ≤ a.head := by
  induction ts generalizing head with
  | nil => exact ⟨.nil, by simp [slotsIn]⟩
  | cons t ts ih =>
    obtain ⟨nd, here⟩ := head_block sc pt s root head t ts
    obtain ⟨more, later⟩ := ih (head + 1)
    simp only [slotsIn, List.map_append]
    constructor
    · refine List.nodup_append.mpr ⟨nd, more, ?_⟩
      intro x hx y hy eq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      have same : a.head = b.head := congrArg (fun k => k.2.1) eq
      have := (here a ha).2
      have := (later b hb).2
      omega
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact ⟨(here a h).1, by rw [(here a h).2]; exact Nat.le_refl _⟩
      · exact ⟨(later a h).1, Nat.le_trans (Nat.le_succ _) (later a h).2⟩

private theorem keys_unique (sc : NameScope) : ((sc.d.constSlots sc).map key).Nodup := by
  unfold Modules.DeclView.constSlots
  have nd := indices_unique sc.d.constRoots
  generalize indexed sc.d.constRoots = xs at nd ⊢
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨root, pt, w, s⟩ := x
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons, List.map_append]
    obtain ⟨unique, first⟩ := suffix_block sc pt s root 0 w
    refine List.nodup_append.mpr ⟨unique, ih tail, ?_⟩
    intro x hx y hy eq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    obtain ⟨⟨j, pt', w', s'⟩, mem, got⟩ := List.mem_flatMap.mp hb
    have same : a.root = b.root := congrArg Prod.fst eq
    rw [(first a ha).1, ((suffix_block sc pt' s' j 0 w').2 b got).1] at same
    exact fresh (List.mem_map.mpr ⟨(j, pt', w', s'), mem, same.symm⟩)

end L3
end Kernel
