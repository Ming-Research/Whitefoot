module

public import Whitefoot.ReadProgram.OffsetSyntax

/-! # Ordered correspondence for nested offset reads -/

@[expose] public section

namespace Kernel.ReadRecords

open DeliveryProof Ebnf ReadProgram
open Modules (AtomW PlaceW)
open DescribeProof.RootTypes (ref_one)

private theorem move_not_literal (t : Tok) (move : t.text = "move") :
    satisfies t .literal = false := by
  obtain ⟨shape, text, start, stop⟩ := t
  change text = "move" at move
  subst text
  cases shape <;> try rfl
  case num =>
    change (numericShape "move").isSome = false
    decide +kernel
  case chr =>
    change (charShape "move").isSome = false
    decide +kernel

private theorem literal_offset {a : Tree} {t : Tok} (good : Good a) (kind : a.prod = "atom")
    (hit : leaf? a .literal = some t) : a.kids = [.leaf t] := by
  have shape := good.rhs kind (e := .alt [.term .literal, .seq [.k "move", .r "place"],
    .r "place", .r "borrow_expr"]) (by decide +kernel)
  obtain ⟨x, mem, shape⟩ := inv_alt shape
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  unfold leaf? leaves at hit
  rcases mem with rfl | rfl | rfl | rfl
  · obtain ⟨tok, eq, sat⟩ := inv_term shape
    rw [eq] at hit
    change [tok].find? (satisfies · .literal) = some t at hit
    simp [sat] at hit
    subst t
    exact eq
  · obtain ⟨_, _, eq, first, rest⟩ := inv_seqCons shape
    obtain ⟨_, _, rfl, second, last⟩ := inv_seqCons rest
    cases inv_seqNil last
    obtain ⟨tok, rfl, sat⟩ := inv_term (t := .fixed "move") first
    obtain ⟨_, rfl⟩ := ref_one second
    rw [eq] at hit
    change [tok].find? (satisfies · .literal) = some t at hit
    simp [move_not_literal tok (text_of_fixed sat)] at hit
  · obtain ⟨_, eq⟩ := ref_one shape
    rw [eq] at hit
    cases hit
  · obtain ⟨_, eq⟩ := ref_one shape
    rw [eq] at hit
    cases hit

private theorem offset_kind {a : Tree} {w : Where} {fuel : Nat} {actual : AtomW}
    (good : Good a) (kind : a.prod = "atom") (small : a.size ≤ fuel)
    (read : (atomAt fuel w a).1 = some actual) :
    (Kernel.literalAtom a = true ∧ nestedAtoms a = [] ∧ atomPlaces actual = []) ∨
    (Kernel.literalAtom a = false ∧ 3 ≤ fuel ∧ ∃ p, namedPlace actual = some p) := by
  cases fuel with
  | zero => cases read
  | succ n =>
    rw [atomAt] at read
    cases lit : leaf? a .literal with
    | some t =>
      rw [lit] at read
      cases read
      have kids := literal_offset good kind lit
      left
      unfold Kernel.literalAtom nestedAtoms offsetPlace child?
      rw [kids]
      exact ⟨rfl, rfl, rfl⟩
    | none =>
      rw [lit] at read
      have named : ∀ p, Good p → p.prod = "place" → p.size + 1 ≤ a.size → 3 ≤ n + 1 := by
        intro p valid prod size
        obtain ⟨base, found⟩ := valid.has prod "pbase" (by decide +kernel)
        have := (valid.child found).size
        have := size_pos' base
        omega
      have nonlit : ∀ k ∈ a.kids, k.prod ≠ "" → Kernel.literalAtom a = false := by
        intro k mem nonempty
        cases h : Kernel.literalAtom a with
        | false => rfl
        | true =>
          have test := List.all_eq_true.mp h k mem
          cases k with
          | leaf _ => exact (nonempty rfl).elim
          | node _ _ => cases test
      right
      cases borrow : child? a "borrow_expr" with
      | some b =>
        have fb := good.child borrow
        obtain ⟨p, hp⟩ := fb.good.has fb.prod "place" (by decide +kernel)
        have fp := fb.good.child hp
        rw [borrow] at read
        dsimp only at read
        rw [hp] at read
        cases read
        have := fb.size
        have := fp.size
        exact ⟨nonlit b fb.mem (by rw [fb.prod]; decide),
          named p fp.good fp.prod (by omega), _, rfl⟩
      | none =>
        rw [borrow] at read
        cases place : child? a "place" with
        | none => rw [place] at read; cases read
        | some p =>
          have fp := good.child place
          rw [place] at read
          refine ⟨nonlit p fp.mem (by rw [fp.prod]; decide), named p fp.good fp.prod fp.size, ?_⟩
          dsimp only at read
          split at read <;> cases read <;> exact ⟨_, rfl⟩

/-- The index in the common list distinguishes even repeated reads of
the same place. Keep the original subtree and the reader's exact record. -/
def OffsetOrder (w : Where) (ts : List Tree) (ps : List PlaceW) : Prop :=
  ∃ pairs : List (Tree × PlaceW), pairs.map Prod.fst = ts ∧ pairs.map Prod.snd = ps ∧
    ∀ pair ∈ pairs, ∃ p fuel, offsetPlace pair.1 = some p ∧ p.size ≤ fuel ∧
      (placeAt fuel w p).1 = pair.2 ∧ (placeAt fuel w p).2.unread = []

theorem OffsetOrder.nil (w : Where) : OffsetOrder w [] [] :=
  ⟨[], rfl, rfl, fun _ mem => by cases mem⟩

theorem OffsetOrder.append {w : Where} {xs ys : List Tree} {ps qs : List PlaceW}
    (left : OffsetOrder w xs ps) (right : OffsetOrder w ys qs) :
    OffsetOrder w (xs ++ ys) (ps ++ qs) := by
  obtain ⟨a, rfl, rfl, ha⟩ := left
  obtain ⟨b, rfl, rfl, hb⟩ := right
  refine ⟨a ++ b, by rw [List.map_append], by rw [List.map_append], ?_⟩
  intro pair mem
  exact (List.mem_append.mp mem).elim (ha pair) (hb pair)

theorem offset_places_atoms (ss : List Modules.PStep) :
    offsetPlaces ss = (ss.flatMap recordedAtoms).flatMap atomPlaces := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [offsetPlaces, ih, List.flatMap_cons, List.flatMap_append]
    cases s <;> simp [stepPlaces, recordedAtoms]

private theorem atom_places_named {a : AtomW} {p : PlaceW} (named : namedPlace a = some p) :
    atomPlaces a = (p.steps.flatMap recordedAtoms).flatMap atomPlaces ++ [p] := by
  have whole : offsetPlaceReads p = (p.steps.flatMap recordedAtoms).flatMap atomPlaces ++ [p] := by
    cases p
    rw [offsetPlaceReads, offset_places_atoms]
  cases a <;> cases named <;> exact whole

private theorem ordered_children {w : Where} {fuel : Nat} {xs : List Tree} {ys : List AtomW}
    {f : Tree → List Tree}
    (read : xs.mapM (fun t => (atomAt fuel w t).1) = some ys)
    (each : ∀ t ∈ xs, ∀ y, (atomAt fuel w t).1 = some y → OffsetOrder w (f t) (atomPlaces y)) :
    OffsetOrder w (xs.flatMap f) (ys.flatMap atomPlaces) := by
  induction xs generalizing ys with
  | nil => cases read; exact .nil w
  | cons x xs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨y, head, rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨zs, tail, done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (each x List.mem_cons_self y head).append
      (ih tail fun t ht => each t (List.mem_cons_of_mem _ ht))

theorem nested_order {a : Tree} {w : Where} {fuel n : Nat} {actual : AtomW}
    (good : Good a) (kind : a.prod = "atom") (small : a.size ≤ fuel) (depth : a.size ≤ n)
    (clean : (atomAt fuel w a).2.unread = []) (read : (atomAt fuel w a).1 = some actual) :
    OffsetOrder w (atomReads n a) (atomPlaces actual) := by
  induction n generalizing a fuel actual with
  | zero => have := size_pos' a; omega
  | succ n ih =>
    rw [atomReads]
    rcases offset_kind good kind small read with ⟨lit, empty, none⟩ | ⟨named, room, place, atPlace⟩
    · rw [lit, empty, none]
      exact .nil w
    · obtain ⟨k, eq⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
      subst fuel
      obtain ⟨p, picked, size, valid, result, children, each⟩ := named_offset good small clean read atPlace
      rw [named, atom_places_named atPlace]
      refine (ordered_children (f := atomReads n) children ?_).append ?_
      · intro t ht y found
        obtain ⟨ok, isAtom, fits, quiet⟩ := each t ht
        have less := nestedAtoms_lt ht
        exact ih ok isAtom fits (by omega) quiet found
      · refine ⟨[(a, place)], rfl, rfl, ?_⟩
        intro pair mem
        rw [List.mem_singleton.mp mem]
        exact ⟨p, k + 2, picked, size, result, valid⟩

/-- Read every offset of one argument in syntax order. A borrow
contributes the places in its steps, not the borrowed place itself. -/
theorem borrow_order {a : Tree} {w : Where} {actual : AtomW}
    (good : Good a) (kind : a.prod = "atom") (clean : (readAtom w a).2.unread = [])
    (read : (readAtom w a).1 = some actual) :
    OffsetOrder w ((offsetsOf a).flatMap fun t => atomReads t.size t)
      (match actual with | .borrow p => offsetPlaces p.steps | _ => []) := by
  have size := size_pos' a
  obtain ⟨fuel, eq⟩ : ∃ fuel, steps a = fuel + 3 := by
    unfold steps
    exact ⟨2 * a.size - 1, by omega⟩
  have small : a.size ≤ fuel + 3 := by rw [← eq]; unfold steps; omega
  unfold readAtom at clean read
  rw [eq] at clean read
  have order : OffsetOrder w ((offsetsOf a).flatMap fun t => atomReads t.size t)
      ((borrowAtoms actual).flatMap atomPlaces) := by
    refine ordered_children (borrow_atoms_at good kind small clean read) ?_
    intro t ht y found
    obtain ⟨valid, prod, fits, quiet⟩ := borrow_atom_clean good kind small clean ht
    exact nested_order valid prod fits (Nat.le_refl _) quiet found
  cases actual with
  | borrow p =>
    change OffsetOrder w _ (offsetPlaces p.steps)
    rw [offset_places_atoms]
    exact order
  | _ => exact order

/-- An occurrence number fixes its record even when two reads have the
same spelling or the same eventual target. -/
theorem OffsetOrder.at_index {w : Where} {ts : List Tree} {ps : List PlaceW}
    (order : OffsetOrder w ts ps) {k : Nat} {t : Tree} (hit : ts[k]? = some t) :
    ∃ place p fuel, ps[k]? = some place ∧ offsetPlace t = some p ∧ p.size ≤ fuel ∧
      (placeAt fuel w p).1 = place ∧ (placeAt fuel w p).2.unread = [] := by
  obtain ⟨pairs, rfl, rfl, valid⟩ := order
  rw [List.getElem?_map] at hit
  obtain ⟨⟨atom, place⟩, pair, rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨p, fuel, rest⟩ := valid _ (List.mem_of_getElem? pair)
  exact ⟨place, p, fuel, by rw [List.getElem?_map, pair]; rfl, rest⟩

open DescribeProof.RootTypes (args_found fieldinit_parts)

theorem gather_clean {α : Type} {read : Tree → Got (Option α)} {xs : List Tree}
    (clean : (gather read xs).2.unread = []) {x : Tree} (mem : x ∈ xs) :
    (read x).2.unread = [] := by
  change (xs.map fun n => (read n).2).flatMap Met.unread = [] at clean
  exact List.flatMap_eq_nil_iff.mp clean _ (List.mem_map.mpr ⟨x, mem, rfl⟩)

/-- Both list forms pass the atom's reports to the enclosing call. -/
private theorem operand_clean {w : Where} {ck : List Tree} {arg : Option String × Tree}
    (good : Good (.node "call" ck)) (clean : (readArguments w (.node "call" ck)).2.unread = [])
    (mem : arg ∈ callArgs ck) :
    Good arg.2 ∧ arg.2.prod = "atom" ∧ (readAtom w arg.2).2.unread = [] := by
  unfold readArguments at clean
  unfold callArgs at mem
  cases atoms : child? (.node "call" ck) "atom_list" with
  | some l =>
    have fl := good.child atoms
    have kind := fl.prod
    rw [args_found (ck := ck) good.derived fl.mem (by rw [kind]; decide)] at mem
    cases l with
    | leaf => exact absurd kind (by change "" ≠ "atom_list"; decide)
    | node q ks =>
      change q = "atom_list" at kind
      subst q
      rw [atoms] at clean
      dsimp only at clean
      change arg ∈ (children (.node "atom_list" ks) "atom").map (fun a => (none, a)) at mem
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
      have fa := fl.good.childIn ha
      exact ⟨fa.good, fa.prod, gather_clean clean ha⟩
  | none =>
    rw [atoms] at clean
    cases fields : child? (.node "call" ck) "fieldinit_list" with
    | none =>
      have empty : ck.find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") = none := by
        apply List.find?_eq_none.mpr
        intro t ht
        unfold child? at atoms fields
        simp [List.find?_eq_none.mp atoms t ht, List.find?_eq_none.mp fields t ht]
      rw [empty] at mem
      cases mem
    | some l =>
      have fl := good.child fields
      have kind := fl.prod
      rw [args_found (ck := ck) good.derived fl.mem (by rw [kind]; decide)] at mem
      cases l with
      | leaf => exact absurd kind (by change "" ≠ "fieldinit_list"; decide)
      | node q ks =>
        change q = "fieldinit_list" at kind
        subst q
        rw [fields] at clean
        dsimp only at clean
        change arg ∈ (children (.node "fieldinit_list" ks) "fieldinit").filterMap (fun f =>
          match f.kids with
          | [.leaf n, _, a] => some (some n.text, a)
          | _ => none) at mem
        obtain ⟨f, hf, hit⟩ := List.mem_filterMap.mp mem
        change f ∈ children (.node "fieldinit_list" ks) "fieldinit" at hf
        have quiet := gather_clean clean hf
        have ff := fl.good.childIn hf
        have prod := ff.prod
        cases f with
        | leaf => exact absurd prod (by change "" ≠ "fieldinit"; decide)
        | node name kids =>
          change name = "fieldinit" at prod
          subst name
          obtain ⟨n, c, a, rfl, ident⟩ := fieldinit_parts (ks := kids) ff.good.derived
          let field := Tree.node "fieldinit" [.leaf n, .leaf c, .node "atom" a]
          have atom : child? field "atom" = some (.node "atom" a) := rfl
          have label : leaf? field .ident = some n := by
            simp [field, leaf?, leaves, Tree.kids, ident]
          change some (some n.text, Tree.node "atom" a) = some arg at hit
          cases hit
          change (readInit w field).2.unread = [] at quiet
          unfold readInit at quiet
          rw [label, atom] at quiet
          exact ⟨(ff.good.child atom).good, rfl, quiet⟩

/-- The same argument number selects the written label, atom and ordered
offset records, even when the call fails the later name comparison. -/
theorem call_offset_order {w : Where} {ck : List Tree} {c : Modules.CallW}
    (good : Good (.node "call" ck)) (read : (readCall w (.node "call" ck)).1 = some c)
    (clean : (readCall w (.node "call" ck)).2.unread = [])
    {i : Nat} {arg : Option String × Tree} (hit : (callArgs ck)[i]? = some arg) :
    ∃ actual, c.args[i]? = some (arg.1.getD "", actual) ∧ (readAtom w arg.2).1 = some actual ∧
      OffsetOrder w ((offsetsOf arg.2).flatMap fun t => atomReads t.size t)
        (match actual with | .borrow p => offsetPlaces p.steps | _ => []) := by
  obtain ⟨⟨k, hk⟩, _, _, atArg⟩ := call_arguments_at good read
  have args : (readArguments w (.node "call" ck)).2.unread = [] := by
    change child? (.node "call" ck) "callee" = some k at hk
    obtain ⟨_, hc, _⟩ := readCallee_ok (w := w) good false hk
    unfold readCall at clean
    dsimp only at clean
    rw [hc, hk] at clean
    dsimp only at clean
    rw [append_unread] at clean
    exact (List.append_eq_nil_iff.mp clean).2
  obtain ⟨valid, kind, quiet⟩ := operand_clean good args (List.mem_of_getElem? hit)
  obtain ⟨actual, found, _⟩ := readAtom_ok (w := w) valid kind
  refine ⟨actual, ?_, found, ?_⟩
  · rw [← atArg i arg hit, recordOperand, found]
    rfl
  · have order := borrow_order valid kind quiet found
    cases actual <;> exact order

end Kernel.ReadRecords
