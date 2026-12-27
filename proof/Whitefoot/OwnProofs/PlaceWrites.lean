import Whitefoot.OwnProofs.BindingEvents

/-!
# A write of a place inside an event goes on (part L4)

A write goes on where its place exists, the strand may make it, and the place
takes the value (`Usable.place_goes`). Every place but a part of a map takes any
owned value. A part of a map takes a value that fits an entry's type
(`source_value`, `ReturnWrites.pack_of_fits`), and at such a part the type
written is an entry's, by what the boundary before the event holds
(`part_entry`).

`assign_goes` is the assignment. Its target is judged after its operands, which
took none of what it uses (`after_usable`), and what it writes is the value its
source gives, whose operands fitted their types where the row read them
(`found_fit`).
-/

namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

section Values
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {b : Body Ty} {t : Ty}

omit [DecidableEq Ty] in
/-- An entry's type is an enum with an empty variant and one with a payload,
and neither a primitive nor a storage. -/
theorem entry_shape (entry : ReturnWrites.Entry tc t) :
    ∃ x l, tc.variants t = [[], x :: l] ∧ tc.elem t = none ∧ tc.primitive t = false := by
  obtain ⟨type, n, absent⟩ := entry
  obtain ⟨x, l, vars⟩ : ∃ x l, tc.variants t = [[], x :: l] := by
    unfold TypeCells.entryType at type
    split at type
    · exact ⟨_, _, by assumption⟩
    · cases type
  have top : ([] : List Path).contains [] = false := rfl
  cases n with
  | zero => simp [fitsF] at absent
  | succ n =>
    simp only [fitsF, top, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at absent
    obtain ⟨⟨⟨prim, _⟩, _⟩, shape⟩ := absent
    refine ⟨x, l, vars, ?_, by simpa using prim⟩
    cases el : tc.elem t with
    | none => rfl
    | some e => simp [el, windowShapedExcept] at shape

theorem mapM_cons_some {α β : Type} {f : α → Option β} {x : α} {xs : List α} {ys : List β}
    (h : (x :: xs).mapM f = some ys) : ∃ z zs, ys = z :: zs := by
  rw [List.mapM_cons] at h
  obtain ⟨z, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨zs, _, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨z, zs, (Option.some.inj h).symm⟩

/-- What a typed source gives is an owned value, and an entry of a map can hold
it where its type is an entry's, given that of an operand that is the whole
source. -/
theorem source_value {s : Src Ty} {vs : List (Option Held)} {v : Held} (typed : srcTyped tc b t s = true)
    (gives : srcGives tc s vs v = true) (size : vs.length = s.leaves.length)
    (leaf : ∀ l, s = .leaf l → ∃ w, v = .owned w ∧ (ReturnWrites.Entry tc t → fitsTy tc t w = true)) :
    ∃ w, v = .owned w ∧ (ReturnWrites.Entry tc t → ∀ i, ∃ qs, Sparse.pack false i (some w) = some qs) := by
  cases s with
  | leaf l =>
    obtain ⟨w, eq, fit⟩ := leaf l rfl
    refine ⟨w, eq, fun entry i => ?_⟩
    obtain ⟨n, absent⟩ := entry.2
    exact ReturnWrites.pack_of_fits entry.1 absent (fit entry)
  | op u ps =>
    obtain rfl : u = t := beq_iff_eq.mp typed
    cases v with
    | owned w =>
      refine ⟨w, rfl, fun entry i => ?_⟩
      obtain ⟨n, absent⟩ := entry.2
      exact ReturnWrites.pack_of_fits entry.1 absent gives
    | ref | range => cases gives
  | agg heap tag parts =>
    simp only [srcGives] at gives
    split at gives
    · rename_i os all
      refine ⟨_, beq_iff_eq.mp gives, fun entry i => ?_⟩
      obtain ⟨x, l, vars, elem, _⟩ := entry_shape entry
      simp only [srcTyped, elem, vars, Bool.and_eq_true] at typed
      have shape := typed.2
      have size : vs.length = parts.length := size
      cases heap with
      | true => simp at shape
      | false =>
        match tag, shape with
        | 0, shape =>
          have none_ : parts.length = 0 := by simpa using shape
          obtain rfl := List.length_eq_zero_iff.mp (size.trans none_)
          obtain rfl : os = [] := by simpa using all.symm
          exact ⟨none, by simp [Sparse.pack, Sparse.packOther, Sparse.absent, Parts.ofList]⟩
        | 1, shape =>
          have some_ : parts.length = l.length + 1 := by
            have h := shape
            simp at h
            exact h.1
          cases vs with
          | nil => exact absurd (size.trans some_) (by simp)
          | cons y ys =>
            obtain ⟨z, zs, rfl⟩ := mapM_cons_some all
            exact ⟨_, rfl⟩
        | tag + 2, shape => simp at shape
    · cases gives

omit [DecidableEq Ty] in
theorem leafValues_length {kw : ReadWidths} {c : Ctx Ty} {a : AState Ty} {before : Nat → Option Store}
    {as : List Access} : ∀ (ls : List (Leaf Ty)) (n : Nat), (leafValues kw c a before as n ls).length = ls.length
  | [], _ => rfl
  | _ :: ls, _ => congrArg Nat.succ (leafValues_length ls _)

omit [DecidableEq Ty] in
/-- A place resolves alike in states whose variables name the same locations. -/
theorem resolve_same {kw : ReadWidths} {c : Ctx Ty} {a a' : AState Ty} (same : ∀ q, resolve a' q = resolve a q)
    (p : RPlace Ty) : resolveAccesses kw c a' p = resolveAccesses kw c a p := by
  unfold resolveAccesses keyAccesses
  simp only [same]

end Values

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
variable {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)} {sa : SAccess Ty}
  {acc : Access} {value : Option Held}

/-! ## What the row writes and what it found -/

/-- What the write the row attempts leaves is the event's entry for it. -/
theorem Tries.wrote (I : Inside d pre post e) (T : Tries d acc value sa) (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {v : Held}
    (hv : value = some v) : ∃ w, writeEntryAt left.length (accs d pre e) (evWrites d.widths d.context (d.after pre)
      (CutRow.snap d) (RowEvent.accesses d.events) pre.length (nodeAccesses d.widths d.context d.input pre).length e) =
        some w ∧ w.stores d.R.tc v = true := by
  have stores := T.stores
  rw [hv, Option.all_some] at stores
  obtain ⟨w, at_, stores⟩ := any_witness stores
  refine ⟨w, ?_, stores⟩
  have lt : left.length < (evAccesses d.widths d.context (d.after pre) (0 + pre.length) e).length := by
    rw [Nat.zero_add, show evAccesses d.widths d.context (d.after pre) pre.length e = _ from eq, List.length_append,
      List.length_cons]
    omega
  have entry := CutRow.nodeWriteAt_at (kw := d.widths) (c := d.context) (before := CutRow.snap d)
    (accs := RowEvent.accesses d.events) (post := post) pre 0 0 d.input left.length lt
  rw [Nat.zero_add, Nat.zero_add] at entry
  rw [I.split, count] at at_
  exact entry.symm.trans at_

/-- What an earlier access of the event found at a place that was usable there
is an owned value, and fits the place's type. -/
theorem found_fit (I : Inside d pre post e) {n : Nat} {v : Held}
    (lt : (nodeAccesses d.widths d.context d.input pre).length + n < d.made)
    (found : foundAt (CutRow.snap d) (RowEvent.accesses d.events)
      ((nodeAccesses d.widths d.context d.input pre).length + n) = some v)
    {p : RPlace Ty} {kind : AccessKind} {mark : Bool} {key : Option KeyRead}
    (at_ : (accs d pre e)[n]? = some ⟨kind, resolve (d.after pre) p, mark, some p, key⟩)
    (usable : ∀ {row : Row P} {s : Store} {acc : List RowEvent}
      (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc),
      (RowEvent.accesses acc).length = (nodeAccesses d.widths d.context d.input pre).length + n →
      ∃ b gone left, Usable (I.recut path) b gone left [] p) :
    ∃ w, v = .owned w ∧ ((∀ i, p.steps.getLast? ≠ some (.measure i)) → ∀ t, d.b.placeTy d.R.tc p = some t →
      fitsTy d.R.tc t w = true) := by
  obtain ⟨row₁, s₁, acc₁, a, added, next, t, rest, path₁, move, size, eq⟩ := CutRow.cut_at d.path lt
  have made := (CutRow.access_made move eq).1
  obtain ⟨_, sa, index, matched, held, _⟩ := CutRow.access_at d path₁ move
  rw [size] at made index
  have here : (accs d pre e)[n]? = some sa := by
    rw [← node_at I.split (List.getElem?_eq_some_iff.mp at_).1]
    exact index
  obtain rfl := Option.some.inj (at_.symm.trans here)
  have snap := CutRow.snap_at path₁
  rw [size] at snap
  have read : s₁.get? a.place = some v := by
    unfold foundAt at found
    rw [made, snap] at found
    exact found
  obtain ⟨b, gone, left, U⟩ := usable path₁ size
  obtain ⟨_, ⟨w, get⟩, fit⟩ := U.itself ((I.recut path₁).under (List.mem_of_getElem? at_)) matched held (by simp)
  have get : s₁.get? a.place = some (.owned w) := get
  refine ⟨w, Option.some.inj (read.symm.trans get), fun nm t ty => ?_⟩
  have fit : holdsFitExcept d.R.tc s₁ t a.place [] = true := fit nm t ty
  obtain ⟨w', get', fit⟩ := holdsFit_get fit rfl
  rw [get] at get'
  cases get'
  exact fit

/-! ## The write of a place -/

/-- A part of a map the strand writes as the place `p` has an entry's type,
where the boundary before the event held a value there. The reference variable
`p` goes through is valid at the boundary, and the binding `p` is rooted at is
live there. -/
theorem part_entry (I : Inside d pre post e) {p : RPlace Ty}
    (refs : ∀ x, d.b.isRef x = true → d.store.root? (.binding d.f.act x) = I.s₁.root? (.binding d.f.act x))
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x)
    (own : ∀ y, ownRoot d.context p = some y → y ∈ (d.after pre).live) {l : Loc Ty} (hl : l ∈ resolve (d.after pre) p)
    (binder : ∀ y, l.known.root = .state y → y ∈ d.b.atomicBinders)
    (plain : holderOf d.context p = none → .deref ∉ p.steps)
    (under : underRow d.R.tc (d.R.pr d.fn d.j) d.b.row true l = true) {W : Place}
    (stores : l.stored d.R.tc (d.R.val d.m d.f) (formationStore d.m.store d.store d.f.act l.known.root) d.f.act
      W = true) (origin : OwnOrigin d.context d.store d.f.act (boundSoFar d.f.act d.events) p W.root) {u : Ty}
    (address : RowEdit.addressTy d.R.tc I.s₁ (d.R.rootTy d.st.frames I.s₁) W = some u)
    (full : ∃ w, I.s₁.get? W = some (.owned w)) {m : Sparse} (deep : W.path ≠ [])
    (parent : I.s₁.get? ⟨W.root, W.path.dropLast⟩ = some (.owned (.keyed m))) :
    m.numbers = false ∧ ReturnWrites.Entry d.R.tc u := by
  refine entry_write (d := d.cut I.path₁) I.S I.B (now := d.store) refs binder under stores
    (fun y root => ?_) (fun o root => ?_) address full deep parent
  · have known := stored_root (d := d.cut I.path₁) (u := d.store) under stores root
    obtain ⟨T, top, _⟩ := Option.bind_eq_some_iff.mp address
    rw [show W.root = .binding d.f.act y from root] at top
    have decl := CutRow.own_of_type (d := d) top
    rcases RowShape.resolve_cases I.inv.declared I.inv.targets (fun r hr => valid r hr) hl with ⟨_, live⟩ | ⟨none_, rfl⟩
    · exact live y ((RowKept.root_known l).trans known)
    · have root : p.root = .binding y := known
      have owned : d.context.body.isOwn y = true := by
        have decl : d.context.body.decl? y = some (T, .own) := decl
        simp [Body.isOwn, decl]
      exact own y (by simp [ownRoot, root, owned, plain none_])
  · rcases origin with ⟨x, at_⟩ | ⟨x, _, at_⟩ | ⟨x, z, through, hz, q, hq, at_⟩ | inside
    rotate_right
    · rw [show W.root = .state o from root] at inside
      cases inside
    · cases at_.symm.trans root
    · cases at_.symm.trans root
    · obtain ⟨_, src⟩ := state_src I.ordinary I.path₁ I.S I.B refs (valid x through) hz hq
      obtain ⟨g, _, src⟩ := src o (at_.symm.trans root)
      exact ⟨g.targets, src⟩

namespace Usable
variable {I : Inside d pre post e} {b : AState Ty} {gone left' : List String} {K : List Place} {p : RPlace Ty}

/-- What the access that writes the place itself matches: the type at its
address is the place's. -/
theorem address (kept : RowEditEvents.Kept d.context (d.after pre) p) {mark : Bool} {key : Option KeyRead}
    (nf : acc.place.root.isFrozen = false) (T : Tries d acc value ⟨.write, resolve (d.after pre) p, mark, some p, key⟩) :
    (∀ i, p.steps.getLast? ≠ some (.measure i)) ∧ ∃ t, d.b.placeTy d.R.tc p = some t ∧
      RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) acc.place = some t := by
  obtain ⟨kind, l, hl, _⟩ := RowOwners.match_loc T.matched
  have nm := RowEditEvents.nonmeasure_of_kept kept hl
  refine ⟨nm, ?_⟩
  have held := T.held
  simp only [accessHeld] at held
  split at held
  · have typed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).2
    have write : acc.kind = .write := kind
    rw [RowEdit.editTyped_root (RowEdit.writtenTy_of nf)] at typed
    unfold RowEdit.editTyped at typed
    rw [ite_eq_right (by simp [write])] at typed
    split at typed
    · rename_i i last
      exact absurd last (nm i)
    · obtain ⟨t, ty, at_⟩ := any_witness typed
      exact ⟨t, ty, beq_iff_eq.mp at_⟩
  · cases held

/-- The write of the place itself goes on, where the other places are as the
boundary left them and what it writes is an owned value an entry of the place's
type can hold. -/
theorem place_goes (U : Usable I b gone left' [] p) (plain : ∀ y ∈ left', d.b.isRef y = false)
    (same : ∀ R, Off d left' R → d.store.root? R = I.s₁.root? R)
    (kept : RowEditEvents.Kept d.context (d.after pre) p) {mark : Bool} {key : Option KeyRead}
    (inside : (⟨.write, resolve (d.after pre) p, mark, some p, key⟩ : SAccess Ty) ∈ accs d pre e)
    (T : Tries d acc value ⟨.write, resolve (d.after pre) p, mark, some p, key⟩)
    (fits : ∀ t, d.b.placeTy d.R.tc p = some t → ∀ v, value = some v → ∃ w, v = .owned w ∧
      (ReturnWrites.Entry d.R.tc t → ∀ i, ∃ qs, Sparse.pack false i (some w) = some qs)) : GoesOn d acc := by
  have kind : acc.kind = .write := (RowOwners.match_loc T.matched).1
  obtain ⟨l, hl, stores⟩ := match_stored T.matched (by simp [kind])
  have under : ∀ l ∈ resolve (d.after pre) p, underRow d.R.tc (d.R.pr d.fn d.j) d.b.row true l = true :=
    I.under inside
  obtain ⟨⟨origin, there, _⟩, full, _⟩ := U.itself (I.under inside) T.matched T.held (by simp)
  obtain ⟨_, t, ty, address⟩ := address kept (I.unfrozen T.matched (by simp) under) T
  have direct := Usable.plain T.held
  refine advance T.starts T.plain there (fun no => absurd kind no) (fun rd => ?_) (fun _ => ?_) fun _ v hv => ?_
  · rw [kind] at rd
    cases rd
  · exact U.writes (by simp) under (I.writable inside (by simp)) T.matched T.held origin
  obtain ⟨w, rfl, pack⟩ := fits t ty v hv
  refine ReturnWrites.put_part (Bool.and_eq_true_iff.mp there).2 fun m parent deep => ?_
  refine And.imp_right pack ?_
  have off : Off d left' acc.place.root := by
    intro y mem root
    refine (U.located hl direct).1 y (stored_root (d := d.cut I.path₁) (u := d.store) (under l hl) stores root) ?_ mem
    obtain ⟨T, top, _⟩ := Option.bind_eq_some_iff.mp address
    rw [root] at top
    have decl : d.context.body.decl? y = some (T, .own) := CutRow.own_of_type (d := d) top
    simp [Body.isOwn, decl]
  have root := same _ off
  have types := types_since plain same
  refine part_entry (m := m) I U.carries.refs (fun x hx => U.valid x (.inl hx))
    (fun y hy => U.operands.restricts.live y (U.ready.2 y hy)) hl (U.located hl direct).2 direct (under l hl) stores origin
    ?_ ?_ deep ?_
  · rw [← address]
    exact RowTail.addressTy_congr root.symm (congrFun types.symm _)
  · obtain ⟨w, get⟩ := full
    exact ⟨w, (RowTail.get_congr root.symm).trans get⟩
  · exact (RowTail.get_congr (p := ⟨acc.place.root, acc.place.path.dropLast⟩) root.symm).trans parent

end Usable

/-! ## A place judged after an event's operands -/

/-- A machine name is declared by no body. -/
theorem temp_undeclared (I : Inside d pre post e) (kind : String) (k : Nat) : d.b.decl? (tempName kind k) = none := by
  cases found : d.b.decl? (tempName kind k) with
  | none => rfl
  | some m =>
    have no := RowTail.decl_not_machine I.S.row.toRowRun found
    rw [RowEditEvents.machine_tempName] at no
    cases no

/-- A place judged after all of an event's operands is as the boundary left it,
but for the bindings those took and the undeclared ones written since. -/
theorem after_usable (I : Inside d pre post e) {xs : List (Arg Ty)} {rest : ReadWidths → Nat → List (SAccess Ty)}
    (made : ∀ kw k, evAccesses kw d.context (d.after pre) k e =
      xs.flatMap (RowTail.argAccesses kw d.context (d.after pre)) ++ rest kw k)
    (clean : (RowEditEvents.argsFrom d.context xs (d.after pre) []).2 = [])
    (places : ∀ x ∈ xs, ∀ p, FirstEvent.argPlace x = some p → p ∈ e.places)
    (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {left' : List (SAccess Ty)}
    (before : left = xs.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) ++ left') {more : List String}
    (writes : ∀ s ∈ left', s.kind ≠ .read → ∃ y ∈ more, Strikes s y) (undeclared : ∀ y ∈ more, d.b.decl? y = none)
    {p : RPlace Ty} (mem : p ∈ e.places)
    (ready : FirstEvent.Ready d.context (RowEditEvents.argsFrom d.context xs (d.after pre) []).1 p)
    (keys : ∀ x, KeyRef d.context p x →
      FirstEvent.Valid (RowEditEvents.argsFrom d.context xs (d.after pre) []).1.holders x)
    (parts : namesPart p = false)
    (later : ∀ sb ∈ resolveAccesses oneRead d.context (d.after pre) p, sb ∈ rest oneRead 0) :
    Usable I (RowEditEvents.argsFrom d.context xs (d.after pre) []).1 (xs.flatMap (takes d.context))
        (xs.flatMap (takes d.context) ++ more) [] p ∧
      (∀ y ∈ xs.flatMap (takes d.context) ++ more, d.b.isRef y = false) ∧
      ∀ R, Off d (xs.flatMap (takes d.context) ++ more) R → d.store.root? R = I.s₁.root? R := by
  have rooted : ∀ y ∈ xs, Rooted y := by
    rintro y hy q m rfl z hz
    rcases (I.typed.2 q (places _ hy q rfl)).root with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rw [hw] at hz <;> cases hz
  obtain ⟨O, owns⟩ := operands_all xs (.start I.inv I.good.liveNodup) rooted clean
  rw [List.nil_append] at O
  have named := I.typed.2 p mem
  have le : (RowEvent.accesses I.acc₁).length ≤ (RowEvent.accesses d.events).length := by
    have : (RowEvent.accesses d.events).length = _ := count
    rw [this, I.count₁]
    exact Nat.le_add_right _ _
  have roots := roots_since (gone := xs.flatMap (takes d.context) ++ more) (N := d.made) I.path₁
    (fun i s low high at_ nonread => by
      have hs := I.since eq count low high at_
      rw [before] at hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨y, hy, hs⟩ := List.mem_flatMap.mp hs
        obtain ⟨z, taken, strikes⟩ := operand_strikes hs nonread (owns y hy)
        exact ⟨z, List.mem_append_left _ (List.mem_flatMap.mpr ⟨y, hy, taken⟩), strikes⟩
      · obtain ⟨y, hy, strikes⟩ := writes s hs nonread
        exact ⟨y, List.mem_append_right _ hy, strikes⟩) d.path le (Nat.le_refl _)
  have plain : ∀ y ∈ xs.flatMap (takes d.context) ++ more, d.b.isRef y = false := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨t, decl⟩ := own_decl (O.dead y hy).1
      have decl : d.b.decl? y = some (t, .own) := decl
      simp [Body.isRef, decl]
    · simp [Body.isRef, undeclared y hy]
  have unowned : ∀ y ∈ more, d.context.body.isOwn y = true → False := by
    intro y hy own
    have decl : d.context.body.decl? y = none := undeclared y hy
    simp [Body.isOwn, decl] at own
  refine ⟨⟨O, fun y hy live => ?_, .of_roots plain (d.acts.trans (d.cut I.path₁).acts.symm) roots, ready, keys, named,
    parts, fun y cap => ?_⟩, plain, roots⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact (O.dead y hy).2 live
    · exact unowned y hy (O.inv.own y live)
  · have readable : (d.after pre).readable y = true := by
      obtain ⟨s, hs, i, hi, z, found, rfl⟩ := cap
      exact named.syms s hs i hi z found
    refine ⟨readable, fun taken => ?_, by simp⟩
    rcases List.mem_append.mp taken with taken | hy
    · obtain ⟨sb, sits, consumes, strikes⟩ := taken_access (kw := oneRead) (a := d.after pre) taken
      exact I.captured (made oneRead 0) mem later sits consumes strikes.hit cap
    · rcases Bool.or_eq_true_iff.mp readable with alive | valid
      · exact unowned y hy (I.inv.own y (List.contains_iff_mem.mp alive))
      · obtain ⟨g, found, _⟩ := any_witness valid
        have ref := I.inv.declared g (List.mem_of_find?_eq_some found)
        have name : g.name = y := by simpa using List.find?_some found
        rw [name] at ref
        have decl : d.context.body.decl? y = none := undeclared y hy
        simp [Body.isRef, decl] at ref

/-! ## Assignments -/

/-- An event writes through no place in a frozen value. -/
theorem Inside.outsideFrozen (I : Inside d pre post e) : writesFrozen d.R.prog (d.after pre) e = false :=
  frozenUnwritten_of_accepted d.reached.1.1 d.body d.atNode (Realized.ins_of_stateAt d.body d.state) I.split

/-- An event writes through no descriptor word. -/
theorem Inside.unmeasured (I : Inside d pre post e) : writesMeasure d.R.prog (d.after pre) e = false :=
  measuresUnwritten_of_accepted d.reached.1.1 d.body d.atNode (Realized.ins_of_stateAt d.body d.state) I.split

/-- An accepted assignment's target has its keys read through references that
are valid after the operands. -/
theorem assign_keys {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {s : Src Ty} (clean : (evStep c a (.assign p s)).2 = []) :
    ∀ x, KeyRef c p x → FirstEvent.Valid (useLeaves c a s.leaves).1.holders x := by
  have ok : keyRejection c (useLeaves c a s.leaves).1 p = none := by
    simp only [evStep] at clean
    split at clean
    · simp at clean
    · rename_i held
      split at held
      · exact (Option.or_eq_none_iff.mp held).2
      · exact held
  exact keys_valid ok

/-- The operands of an accepted assignment: none is rejected, their places are
the event's, and the state after them, in which its target is judged, resolves
each place as the one before them. -/
theorem assign_operands {p : RPlace Ty} {s : Src Ty} (I : Inside d pre post (.assign p s)) :
    (RowEditEvents.argsFrom d.context (s.leaves.map .own) (d.after pre) []).2 = [] ∧
      (∀ x ∈ s.leaves.map Arg.own, ∀ q, FirstEvent.argPlace x = some q → q ∈ (Ev.assign p s).places) ∧
      (useLeaves d.context (d.after pre) s.leaves).1 =
        (RowEditEvents.argsFrom d.context (s.leaves.map .own) (d.after pre) []).1 ∧
      ∀ q, resolve (useLeaves d.context (d.after pre) s.leaves).1 q = resolve (d.after pre) q := by
  have args := leaves_args (c := d.context) s.leaves (d.after pre) []
  have clean : (RowEditEvents.argsFrom d.context (s.leaves.map .own) (d.after pre) []).2 = [] := by
    rw [← args]
    exact (FirstEvent.assigned (d.clean I.split)).1
  have places : ∀ x ∈ s.leaves.map Arg.own, ∀ q, FirstEvent.argPlace x = some q → q ∈ (Ev.assign p s).places := by
    intro x hx q hq
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    cases l with
    | lit v => cases hq
    | use r m =>
      obtain rfl := Option.some.inj hq
      exact List.mem_cons_of_mem _ (source_place hl)
  have after : (useLeaves d.context (d.after pre) s.leaves).1 =
      (RowEditEvents.argsFrom d.context (s.leaves.map .own) (d.after pre) []).1 := congrArg Prod.fst args
  have O := (operands_all (s.leaves.map .own) (.start I.inv I.good.liveNodup) (by
    rintro y hy q m rfl z hz
    rcases (I.typed.2 q (places _ hy q rfl)).root with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rw [hw] at hz <;> cases hz) clean).1
  refine ⟨clean, places, after, ?_⟩
  rw [after]
  exact O.res

/-- Each access of an assignment goes on. -/
theorem assign_goes {p : RPlace Ty} {s : Src Ty} (I : Inside d pre post (.assign p s))
    (eq : accs d pre (.assign p s) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (T : Tries d acc value sa) :
    GoesOn d acc := by
  have clean := d.clean I.split
  have ok := (FirstEvent.assigned clean).1
  obtain ⟨valid, accepted, _⟩ := RowOwners.assign_after clean
  have places : ∀ q m, .use q m ∈ s.leaves → q ∈ (Ev.assign p s).places :=
    fun q m mem => List.mem_cons_of_mem _ (source_place mem)
  have typed := I.typed.1
  simp only [evTyped, Bool.and_eq_true, Bool.not_eq_true'] at typed
  obtain ⟨parts, typed⟩ := typed
  obtain ⟨clean', places', after, same⟩ := assign_operands I
  have H := T.handles I eq count
  cases judged : targetJudgment d.context (useLeaves d.context (d.after pre) s.leaves).1 p with
  | rejected r => exact absurd judged (accepted r)
  | reinit x =>
    have whole := ExitPlaces.reinit_whole judged
    obtain rfl : p = wholeOf x := by
      rcases p with ⟨r, steps⟩
      cases r <;> cases steps <;> simp [RPlace.wholeBinding] at whole
      rw [whole]
      rfl
    have quiet : ∀ kw, resolveAccesses kw d.context (d.after pre) (wholeOf x) = [] := by
      intro kw
      simp [resolveAccesses, writtenSteps, holderOf, wholeOf]
    rcases leaves_split I s.leaves (fun _ _ => [⟨.write, [bindingLoc x], false, some (wholeOf x), none⟩])
      (fun kw k => by
        simp only [evAccesses, judged, same, resolve_same same, quiet, List.append_assoc, List.nil_append]
        rfl) ok places eq H with go | ⟨l, _, rest⟩
    · exact go
    · refine writes_go H rest fun s hs => ?_
      rw [List.mem_singleton.mp hs]
      exact ⟨rfl, x, rfl⟩
  | displaces =>
    have made : ∀ kw k, evAccesses kw d.context (d.after pre) k (.assign p s) =
        s.leaves.flatMap (leafAccesses kw d.context (d.after pre)) ++
          (resolveAccesses kw d.context (d.after pre) p ++
            [⟨.read, resolve (d.after pre) p, false, some p, none⟩,
              ⟨.write, [bindingLoc (tempName "old" k)], false, none, none⟩,
              ⟨.write, resolve (d.after pre) p, false, some p, none⟩]) := by
      intro kw k
      simp only [evAccesses, judged, same, resolve_same same, List.append_assoc, List.cons_append, List.nil_append]
    rcases leaves_split I s.leaves _ made ok places eq H with go | ⟨l, before, tail⟩
    · exact go
    have made' : ∀ kw k, evAccesses kw d.context (d.after pre) k (.assign p s) =
        (s.leaves.map Arg.own).flatMap (RowTail.argAccesses kw d.context (d.after pre)) ++
          (resolveAccesses kw d.context (d.after pre) p ++
            [⟨.read, resolve (d.after pre) p, false, some p, none⟩,
              ⟨.write, [bindingLoc (tempName "old" k)], false, none, none⟩,
              ⟨.write, resolve (d.after pre) p, false, some p, none⟩]) := fun kw k => by
      rw [← leaves_accesses]
      exact made kw k
    have ready : FirstEvent.Ready d.context
        (RowEditEvents.argsFrom d.context (s.leaves.map .own) (d.after pre) []).1 p := by
      rw [← after]
      exact ⟨valid, fun x hx => RowOwners.displaces_live judged hx⟩
    have keys : ∀ x, KeyRef d.context p x → FirstEvent.Valid
        (RowEditEvents.argsFrom d.context (s.leaves.map .own) (d.after pre) []).1.holders x := by
      rw [← after]
      exact assign_keys clean
    have before' := before
    rw [leaves_accesses] at before'
    have usable := fun {more : List String} writes undeclared => after_usable (more := more) I made' clean' places' eq
      count before' writes undeclared List.mem_cons_self ready keys parts (fun sb hsb => List.mem_append_left _ hsb)
    have mem : sa ∈ accs d pre (.assign p s) := by rw [eq]; simp
    have reads : ∀ x ∈ resolveAccesses d.widths d.context (d.after pre) p, x.kind = .read :=
      fun x hx => resolveAccesses_read hx
    rcases split_append _ _ tail with ⟨r, inside⟩ | ⟨l', rfl, rest⟩
    · have U := (usable (more := []) (fun s hs nr => absurd (reads s (by rw [inside]; exact List.mem_append_left _ hs)) nr)
        (by simp)).1
      exact U.resolves (by rw [inside]; simp) mem T (fun _ => by simp) (by simp)
    cases l' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at rest
      obtain ⟨rfl, _⟩ := rest
      have U := (usable (more := []) (fun s hs nr => absurd (reads s (by simpa using hs)) nr) (by simp)).1
      exact U.takes (by simp) mem T (by simp)
    | cons x l' =>
      simp only [List.cons_append, List.cons.injEq] at rest
      obtain ⟨rfl, rest⟩ := rest
      cases l' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at rest
        obtain ⟨rfl, _⟩ := rest
        exact bound_goes I T rfl rfl
      | cons x l' =>
        simp only [List.cons_append, List.cons.injEq] at rest
        obtain ⟨rfl, rest⟩ := rest
        cases l' with
        | cons x l' => simp at rest
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at rest
          obtain ⟨rfl, rfl⟩ := rest
          obtain ⟨U, plain, roots⟩ := usable (more := [tempName "old" pre.length]) (fun s hs nr => by
              rcases List.mem_append.mp hs with hs | hs
              · exact absurd (reads s hs) nr
              · rcases List.mem_cons.mp hs with rfl | hs
                · exact absurd rfl nr
                · rw [List.mem_singleton.mp hs]
                  exact ⟨_, List.mem_singleton_self _, strikes_binding _ _ _ _⟩)
            (fun y hy => by rw [List.mem_singleton.mp hy]; exact temp_undeclared I "old" _)
          have kept : RowEditEvents.Kept d.context (d.after pre) p := by
            have no := I.unmeasured
            simp only [writesMeasure, List.any_eq_false, Bool.not_eq_true] at no
            exact no
          refine U.place_goes plain roots kept mem T fun t ty v hv => ?_
          have ty' : d.b.placeTy d.R.tc p = some t := ty
          rw [ty'] at typed
          obtain ⟨w, at_, stores⟩ := T.wrote I eq count hv
          -- the entry is the source's
          have quiet : RowOwners.NoWrites (s.leaves.flatMap (leafAccesses d.widths d.context (d.after pre)) ++
              (resolveAccesses d.widths d.context (d.after pre) p ++
                [⟨.read, resolve (d.after pre) p, false, some p, none⟩])) := by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · obtain ⟨l, _, hx⟩ := List.mem_flatMap.mp hx
              cases l with
              | lit v => cases hx
              | use q m =>
                cases m <;> rcases List.mem_append.mp hx with hx | hx
                · rw [resolveAccesses_read hx]; simp
                · rw [valueRead_read hx]; simp
                · rw [resolveAccesses_read hx]; simp
                · rw [List.mem_singleton.mp hx]; simp
            · rcases List.mem_append.mp hx with hx | hx
              · rw [resolveAccesses_read hx]; simp
              · rw [List.mem_singleton.mp hx]; simp
          have entry := AttemptsRealized.entry_index (i := 1) (w := w)
            (rest := [⟨.write, [bindingLoc (tempName "old" pre.length)], false, none, none⟩,
              ⟨.write, resolve (d.after pre) p, false, some p, none⟩]) (by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · rfl
              · rw [List.mem_singleton.mp hx]) _ (evWrites d.widths d.context (d.after pre) (CutRow.snap d)
                (RowEvent.accesses d.events) pre.length (nodeAccesses d.widths d.context d.input pre).length
                (.assign p s)) quiet (by
              rw [← at_, before, show accs d pre (.assign p s) = _ from made d.widths pre.length]
              simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc, List.cons_append,
                List.nil_append, Nat.add_assoc])
          simp [evWrites, judged] at entry
          subst entry
          have gives : srcGives d.R.tc s _ v = true := stores
          refine source_value typed gives (leafValues_length _ _) fun l whole => ?_
          subst whole
          have gives : leafValues d.widths d.context (d.after pre) (CutRow.snap d) (RowEvent.accesses d.events)
              (nodeAccesses d.widths d.context d.input pre).length [l] = [some v] := beq_iff_eq.mp gives
          simp only [leafValues, List.cons.injEq, and_true] at gives
          cases l with
          | lit x =>
            obtain rfl := Option.some.inj gives
            exact ⟨x, rfl, fun _ => typed⟩
          | use q m =>
            have ty : d.b.placeTy d.R.tc q = some t := beq_iff_eq.mp typed
            have unmeasured {i : Nat} (last : q.steps.getLast? = some (.measure i)) (entry : ReturnWrites.Entry d.R.tc t) :
                False := by
              obtain rfl := RowShape.measure_ty last ty
              obtain ⟨_, _, _, _, prim⟩ := entry_shape entry
              rw [(law d).word_primitive] at prim
              cases prim
            rcases leaf_split d.widths d.context (d.after pre) q m with ⟨kind, _, own, value⟩ | ⟨_, _, last, _, value⟩
            rotate_left
            · rw [value] at gives
              obtain ⟨_, _, counted⟩ := Option.bind_eq_some_iff.mp gives
              obtain ⟨_, rfl⟩ := capturedCount_some counted
              exact ⟨_, rfl, fun entry => (unmeasured last entry).elim⟩
            have length : (leafAccesses d.widths d.context (d.after pre) (.use q m)).length =
                (resolveAccesses d.widths d.context (d.after pre) q).length + 1 := by
              rw [own, List.length_append, List.length_singleton]
            have split : accs d pre (.assign p (.leaf (.use q m))) =
                resolveAccesses d.widths d.context (d.after pre) q ++
                  ⟨kind, resolve (d.after pre) q, false, some q, none⟩ ::
                    (resolveAccesses d.widths d.context (d.after pre) p ++
                      [⟨.read, resolve (d.after pre) p, false, some p, none⟩,
                        ⟨.write, [bindingLoc (tempName "old" pre.length)], false, none, none⟩,
                        ⟨.write, resolve (d.after pre) p, false, some p, none⟩]) :=
              (made d.widths pre.length).trans (by simp [Src.leaves, own])
            have found : foundAt (CutRow.snap d) (RowEvent.accesses d.events)
                ((nodeAccesses d.widths d.context d.input pre).length +
                  (resolveAccesses d.widths d.context (d.after pre) q).length) = some v := by
              rw [← value]
              exact gives
            obtain ⟨w, rfl, fit⟩ := found_fit (p := q) (kind := kind) (mark := false) (key := none) I
              (n := (resolveAccesses d.widths d.context (d.after pre) q).length) (v := v) (by
                rw [count, before]
                simp only [Src.leaves, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, length]
                omega) found (by rw [split, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
              (fun {row s acc} path size => by
                obtain ⟨b, U⟩ := operand_usable (I.recut path) (xs := [.own (.use q m)]) made' clean' places' split size
                  (l := []) (r := []) rfl (left' := resolveAccesses d.widths d.context (d.after pre) q) rfl
                  (fun s hs => resolveAccesses_read hs) rfl
                exact ⟨b, _, _, U⟩)
            exact ⟨w, rfl, fun entry => fit (fun _ last => unmeasured last entry) t ty⟩

end EventCut
end Kernel
