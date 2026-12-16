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

section Applications

variable {sc : NameScope} {pt : Point} {s : Site} {root head : Nat}
  {dom : Modules.Domain} {q : Modules.Path} {items : List TyW}

private theorem root_mem {w : TyW} (atRoot : sc.d.constRoots[root]? = some (pt, w, s))
    {a : ConstSlot} (hr : a.root = root) :
    a ∈ sc.d.constSlots sc ↔ a ∈ slotsIn sc pt s root 0 w := by
  unfold Modules.DeclView.constSlots
  constructor
  · intro ha
    obtain ⟨⟨i, pt', w', s'⟩, mem, got⟩ := List.mem_flatMap.mp ha
    have eq := (suffix_block sc pt' s' i 0 w').2 a got
    have same := eq.1.symm.trans hr
    subst i
    have e := Option.some.inj ((indexed_iff.mp mem).symm.trans atRoot)
    cases e
    exact got
  · intro ha
    exact List.mem_flatMap.mpr ⟨(root, pt, w, s), indexed_iff.mpr atRoot, ha⟩

private theorem focus_head {a : ConstSlot} (hh : a.head = head)
    (pre : TyW) (t : WTok) (ts : TyW) (start : Nat) (len : start + pre.length = head) :
    a ∈ slotsIn sc pt s root start (pre ++ t :: ts) ↔
      a ∈ slotsAt sc pt s root head t ts := by
  induction pre generalizing start with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    subst start
    rw [List.nil_append, slotsIn, List.mem_append]
    refine ⟨fun h => h.elim id ?_, Or.inl⟩
    intro bad
    have := ((suffix_block sc pt s root (head + 1) ts).2 a bad).2
    omega
  | cons u pre ih =>
    simp only [List.length_cons] at len
    rw [List.cons_append, slotsIn, List.mem_append, ih (start + 1) (by omega)]
    refine ⟨fun h => h.elim ?_ id, Or.inr⟩
    intro bad
    have := ((head_block sc pt s root start u (pre ++ t :: ts)).2 a bad).2
    omega

private def paramsAt (sc : NameScope) (pt : Point) (s : Site) (dom : Modules.Domain)
    (q : Modules.Path) : List XParam :=
  if dom == .typeName then nominalParams sc q pt else functionParams sc (fnArgUse q pt s)

private theorem application_mem (app : ConstApplication sc root head pt s dom q items)
    {a : ConstSlot} (hr : a.root = root) (hh : a.head = head) :
    a ∈ sc.d.constSlots sc ↔ a ∈ applicationSlots sc pt s root head (paramsAt sc pt s dom q) items := by
  obtain ⟨w, pre, rest, tail, hw, len, take, shape⟩ := app
  rw [root_mem hw hr]
  have offset : 0 + pre.length = head := (Nat.zero_add _).trans len
  rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl, allowed⟩
  · rw [focus_head hh pre _ _ 0 offset]
    cases items with
    | nil => rfl
    | cons it more =>
      simp only [List.length_cons] at take
      simp [slotsAt, take, paramsAt, show (Modules.Domain.callable == .typeName) = false from rfl]
  · rw [focus_head hh pre _ _ 0 offset]
    cases items with
    | nil => rfl
    | cons it more =>
      simp only [List.length_cons] at take
      rcases allowed with rfl | noGroup
      · simp [slotsAt, take, paramsAt, show (Modules.Domain.typeName == .typeName) = true from rfl]
      · simp [slotsAt, take, paramsAt, noGroup, show (Modules.Domain.typeName == .typeName) = true from rfl]

-- A slot's root and head fix the entire application, including its domain.
private theorem application_unique {pt' : Point} {s' : Site} {dom' : Modules.Domain}
    {q' : Modules.Path} {items' : List TyW}
    (app : ConstApplication sc root head pt s dom q items)
    (other : ConstApplication sc root head pt' s' dom' q' items') :
    pt = pt' ∧ s = s' ∧ dom = dom' ∧ q = q' ∧ items = items' := by
  obtain ⟨w, pre, rest, tail, hw, len, take, shape⟩ := app
  obtain ⟨w', pre', rest', tail', hw', len', take', shape'⟩ := other
  have fields := Option.some.inj (hw.symm.trans hw')
  obtain ⟨rfl, rfl, rfl⟩ := (show pt = pt' ∧ w = w' ∧ s = s' by simpa using fields)
  refine ⟨rfl, rfl, ?_⟩
  rcases shape with ⟨rfl, ht⟩ | ⟨rfl, ht, _⟩ <;>
    rcases shape' with ⟨rfl, ht'⟩ | ⟨rfl, ht', _⟩
  all_goals
    have same := congrArg (List.drop head) (ht.symm.trans ht')
    rw [← len, List.drop_left, len, ← len', List.drop_left] at same
    obtain ⟨heads, rfl⟩ := List.cons.inj same
    try contradiction
  all_goals
    obtain ⟨rfl, width⟩ := (show q = q' ∧ items.length = items'.length by simpa using heads)
    rw [width] at take
    exact ⟨rfl, rfl, congrArg Prod.fst (Option.some.inj (take.symm.trans take'))⟩

/-! ## The written token of a direct or forwarded argument -/

private theorem steps_cons (sc : NameScope) (pt : Point) (start : Nat) (it : TyW)
    (rest : List TyW) :
    constSteps sc pt start (it :: rest) =
      constItemSteps sc pt start it ++ constSteps sc pt (start + it.length) rest := by
  let f := fun (acc : Nat × List (List ConstStep)) (item : TyW) =>
    (acc.1 + item.length, constItemSteps sc pt acc.1 item :: acc.2)
  have acc : ∀ (xs : List TyW) (n : Nat) (out : List (List ConstStep)),
      (xs.foldl f (n, out)).2 = (xs.foldl f (n, [])).2 ++ out := by
    intro xs
    induction xs with
    | nil => intro n out; rfl
    | cons x xs ih =>
      intro n out
      rw [List.foldl_cons, List.foldl_cons]
      change (xs.foldl f (n + x.length, constItemSteps sc pt n x :: out)).2 =
        (xs.foldl f (n + x.length, [constItemSteps sc pt n x])).2 ++ out
      rw [ih _ (_ :: out), ih _ [_], List.append_assoc, List.singleton_append]
  change (rest.foldl f (start + it.length, [constItemSteps sc pt start it])).2.reverse.flatten =
    constItemSteps sc pt start it ++ (rest.foldl f (start + it.length, [])).2.reverse.flatten
  rw [acc _ _ [_]]
  simp

private theorem step_of_item {it : TyW} {i : Nat} (hi : items[i]? = some it)
    (start : Nat) {step : ConstStep}
    (mem : step ∈ constItemSteps sc pt (start + (items.take i).flatten.length) it) :
    step ∈ constSteps sc pt start items := by
  induction items generalizing i start with
  | nil => simp at hi
  | cons x xs ih =>
    rw [steps_cons]
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hi
      exact List.mem_append_left _ mem
    | succ i =>
      apply List.mem_append_right
      apply ih (i := i) hi
      simpa only [List.take_succ_cons, List.flatten_cons, List.length_append, Nat.add_assoc] using mem

private theorem placed_direct (app : ConstApplication sc root head pt s dom q items)
    {tok : Nat} {c : Modules.ConstW}
    (step : ConstStep.direct tok c ∈ constSteps sc pt (head + 1) items) :
    ∃ a ∈ sc.d.constSlots sc, a.root = root ∧ a.head = head ∧ a.token = tok ∧ a.value = c := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp step
  let a : ConstSlot := ⟨root, head, j, tok, sc.d.sitesAt root tok s, sc, (root, tok), pt, c,
    slotReceiver (paramsAt sc pt s dom q) j⟩
  exact ⟨a, (application_mem app rfl rfl).mpr (app_mem.mpr ⟨_, hj, rfl⟩), rfl, rfl, rfl, rfl⟩

private theorem written_tokens (app : ConstApplication sc root head pt s dom q items) :
    ConstTokens sc pt s root head items := by
  intro i it hi
  constructor
  · rintro c rfl
    exact placed_direct app (step_of_item hi (head + 1) List.mem_cons_self)
  · rintro q' k ts r iface args gi g j c rfl group take introOf arg
    apply placed_direct app
    apply step_of_item hi (head + 1)
    rw [group_site] at group
    simp only [constItemSteps, group, take, introOf]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(j, [.const c]), indexed_iff.mpr arg, rfl⟩)

/-! ## Independent checks of the receiving header -/

private theorem receiver_iff (ps : List XParam) (j : Nat) (ty : Ty) :
    slotReceiver ps j = some ty ↔ ∃ name, ps[j]? = some (XParam.c name ty) := by
  unfold slotReceiver
  cases ps[j]? with
  | none => simp
  | some p => cases p <;> simp [eq_comm]

private theorem prelude_find {id : DeclId} {d : Decl} (mem : (id, d) ∈ Prelude.decls) :
    Prelude.decls.find? (·.1 == id) = some (id, d) := by
  have distinct : (Prelude.decls.map Prod.fst).Nodup := by decide
  generalize Prelude.decls = ds at mem distinct ⊢
  induction ds with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    · have ne : x.1 ≠ id := fun eq =>
        distinct.1 (List.mem_map.mpr ⟨(id, d), later, eq.symm⟩)
      simp [ne, ih later distinct.2]

private theorem capacity (d : Decl) (j : Nat) (ty : Ty) :
    slotReceiver (d.tparams.map (XParam.ty "") ++
      (List.range d.cparams).map fun _ => XParam.c "" Ty.u64) j = some ty ↔
      d.tparams.length ≤ j ∧ j < d.tparams.length + d.cparams ∧ ty = Ty.u64 := by
  unfold slotReceiver
  by_cases lt : j < d.tparams.length
  · rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map,
      List.getElem?_eq_getElem lt]
    simp [Nat.not_le.mpr lt]
  · have le := Nat.le_of_not_lt lt
    rw [List.getElem?_append_right (by simpa using le), List.length_map, List.getElem?_map]
    by_cases within : j < d.tparams.length + d.cparams
    · rw [List.getElem?_eq_getElem (by simp; omega)]
      simp [le, within, eq_comm]
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [within]

private theorem prelude_receiver (n : String) (j : Nat) (ty : Ty) :
    slotReceiver (match Prelude.decls.find? (·.1 == .prelude n) with
      | some (_, d) => d.tparams.map (XParam.ty "") ++ (List.range d.cparams).map fun _ => XParam.c "" Ty.u64
      | none => []) j = some ty ↔
      ∃ d, (DeclId.prelude n, d) ∈ Prelude.decls ∧ d.tparams.length ≤ j ∧
        j < d.tparams.length + d.cparams ∧ ty = Ty.u64 := by
  constructor
  · intro h
    cases found : Prelude.decls.find? (·.1 == DeclId.prelude n) with
    | none => rw [found] at h; simp [slotReceiver] at h
    | some pair =>
      obtain ⟨id, d⟩ := pair
      have name : id = DeclId.prelude n := by simpa using List.find?_some found
      subst id
      rw [found] at h
      exact ⟨d, List.mem_of_find?_eq_some found, (capacity d j ty).mp h⟩
  · rintro ⟨d, mem, bounds⟩
    rw [prelude_find mem]
    exact (capacity d j ty).mpr bounds

private theorem header_receiver (agree : ConstHeadAgrees sc pt s dom q) (j : Nat) (ty : Ty) :
    slotReceiver (paramsAt sc pt s dom q) j = some ty ↔ ReceivesConst sc dom q j ty := by
  obtain ⟨target, cls, resolved, selected⟩ := agree
  unfold ReceivesConst
  rw [resolved]
  by_cases nominal : (dom == .typeName) = true
  · simp only [nominal, ↓reduceIte, constNominalUse] at selected
    simp only [paramsAt, nominal, ↓reduceIte, nominalParams, selected]
    cases target with
    | decl r d =>
      cases dst : scopeOf sc r d <;> simp [dst, receiver_iff]
    | prelude n _ => exact prelude_receiver n j ty
    | module _ | variant .. => simp [slotReceiver]
  · simp only [nominal, ↓reduceIte] at selected
    simp only [paramsAt, nominal, ↓reduceIte, functionParams, selected]
    cases target with
    | decl r d =>
      cases dst : scopeOf sc r d <;> simp [dst, receiver_iff]
    | prelude n _ =>
      cases sig : sc.l3.prelSig n <;> simp [sig, nominal, receiver_iff]
    | module _ | variant .. => simp [slotReceiver]

private theorem slot_receiver (app : ConstApplication sc root head pt s dom q items)
    (agree : ConstHeadAgrees sc pt s dom q) {a : ConstSlot} (mem : a ∈ sc.d.constSlots sc)
    (hr : a.root = root) (hh : a.head = head) (ty : Ty) :
    a.receiver = some ty ↔ ReceivesConst sc dom q a.position ty := by
  obtain ⟨_, _, hs⟩ := app_mem.mp ((application_mem app hr hh).mp mem)
  rw [(step_fields hs).2.2.2.2]
  exact header_receiver agree _ _

end Applications

end L3
end Kernel
