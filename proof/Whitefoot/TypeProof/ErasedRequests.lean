import Whitefoot.TypeProof.InstanceChecks
import Whitefoot.TypeProof.PartTypes

/-! # Nominal checks at one representative of each erased key

A written nominal head can be instantiated again at the representative.
A head supplied by a callback can disappear from the key altogether. Its
coverage comes from the full arguments at the step that supplied it. -/

namespace Kernel

namespace L3.ErasedRequests

open Modules (ModId FileId DeclView Params)
open GeneratedProof (Head)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
  {xs ys : List Argument} {a b : Argument} {d d' : NominalDemand}

/-! ## The declaring record -/

private def Source (pr : Params) (l3 : L3Params) (p : Modules.Program) (sc : NameScope) : Prop :=
  (sc.m, sc.f, sc.d) ∈ p.nominals ∧ sc = NameScope.of pr l3 p sc.m sc.f sc.d

private theorem source {i : Instance} (h : Requested pr l3 p i d) : Source pr l3 p d.scope := by
  cases h with
  | argument _ _ _ hd _ | inferred _ _ _ _ hd _ | written _ _ _ _ _ _ _ _ hd _
  | nested _ _ _ _ _ _ _ _ hd _ => exact ⟨hd.1, hd.2.1⟩

private theorem inInventory {f : FileId} {x : DeclView} (h : (m, f, x) ∈ p.nominals) :
    m ∈ p.unitModules ∧ (f, x) ∈ Modules.inventory p m ∧ (x.kind = .struct ∨ x.kind = .enum) := by
  obtain ⟨hm, mem, kind⟩ := PartTypes.nominal_source.mp h
  refine ⟨hm, List.mem_filter.mpr ⟨mem, ?_⟩, kind⟩
  have keep : (x.kind != .func) = true := by rcases kind with h|h <;> rw [h] <;> rfl
  simp [keep]

private theorem noEarlier {ls : List DeclView} {x y : DeclView}
    (ok : topCondition pr l3 ls y = none) (before : x ∈ ls)
    (kx : x.kind = .struct ∨ x.kind = .enum) (ky : y.kind = .struct ∨ y.kind = .enum)
    (same : x.name = y.name) : False := by
  unfold topCondition at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i absent
  have miss := List.find?_eq_none.mp absent x before
  rcases kx with hx|hx <;> rcases ky with hy|hy <;>
    simp [same, hx, hy, kindClasses, competes, DeclClass.domain] at miss

private theorem ordered {inv : List (FileId × DeclView)}
    (clean : ∀ z ∈ Modules.indexed (inv.map Prod.snd),
      topCondition pr l3 ((inv.map Prod.snd).take z.1) z.2 = none)
    {i j : Nat} (hi : i < inv.length) (hj : j < inv.length)
    (ki : inv[i].2.kind = .struct ∨ inv[i].2.kind = .enum)
    (kj : inv[j].2.kind = .struct ∨ inv[j].2.kind = .enum)
    (same : inv[i].2.name = inv[j].2.name) : ¬ i < j := by
  intro lt
  have atJ : (j, inv[j].2) ∈ Modules.indexed (inv.map Prod.snd) := by
    apply List.mem_iff_getElem.mpr
    refine ⟨j, by simp [Modules.indexed, hj], ?_⟩
    simp [Modules.indexed, List.getElem_zip]
  apply noEarlier (clean _ atJ) _ ki kj same
  apply List.mem_iff_getElem.mpr
  refine ⟨i, by simp; omega, ?_⟩
  simp

private theorem uniqueRecord (formed : Formed pr l3 p) {f g : FileId} {x y : DeclView}
    (hx : (m, f, x) ∈ p.nominals) (hy : (m, g, y) ∈ p.nominals) (same : x.name = y.name) :
    (f, x) = (g, y) := by
  obtain ⟨hm, mx, kx⟩ := inInventory hx
  obtain ⟨_, my, ky⟩ := inInventory hy
  have clean := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp (formed.2 m hm).1).1
  obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp mx
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp my
  have ij := ordered clean hi hj (by rw [ei]; exact kx) (by rw [ej]; exact ky)
    (by rw [ei, ej]; exact same)
  have ji := ordered clean hj hi (by rw [ej]; exact ky) (by rw [ei]; exact kx)
    (by rw [ej, ei]; exact same.symm)
  have eq : i = j := by omega
  subst j
  exact ei.symm.trans ej

private theorem sameScope (formed : Formed pr l3 p)
    (hd : Source pr l3 p d.scope) (hd' : Source pr l3 p d'.scope)
    (eq : d.term.erase = d'.term.erase) :
    d.scope = d'.scope ∧ eraseArgs true d.args = eraseArgs true d'.args := by
  simp only [NominalDemand.term, Argument.erase, Argument.nominal.injEq, DeclId.program.injEq] at eq
  obtain ⟨⟨moduleEq, name⟩, args⟩ := eq
  have other := hd'.1
  rw [← moduleEq] at other
  have records := uniqueRecord formed hd.1 other name
  obtain ⟨file, decl⟩ := Prod.mk.inj records
  refine ⟨hd.2.trans (Eq.trans ?_ hd'.2.symm), args⟩
  rw [moduleEq, file, decl]

/-! ## What the template reads -/

private theorem constantsErase (xs : List Argument) : constants (eraseArgs true xs) = constants xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold constants at *
    cases a <;> simp [eraseArgs, Argument.kind, Argument.erase, ih]

mutual
private theorem typeErase (a : Argument) : typePart a.erase = typePart a := by
  cases a with
  | nominal id xs => simp only [Argument.erase, typePart, typesErase xs, constantsErase]
  | _ => rfl

private theorem typesErase (xs : List Argument) : typeParts (eraseArgs true xs) = typeParts xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [eraseArgs]
    split
    · rename_i test
      have fn : a.kind = .fn := beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).2
      have empty : typePart a = none := by cases a <;> first | rfl | contradiction
      rw [typeParts, empty, typesErase xs]
      rfl
    · rw [typeParts, typeErase a, typesErase xs, typeParts]
end

private theorem projections (h : eraseArgs true xs = eraseArgs true ys) :
    typeParts xs = typeParts ys ∧ constants xs = constants ys :=
  ⟨(typesErase xs).symm.trans ((congrArg typeParts h).trans (typesErase ys)),
   (constantsErase xs).symm.trans ((congrArg constants h).trans (constantsErase ys))⟩

theorem faults (e : EntryCase) (formed : Formed e.pr e.l3 e.p) : SameFaults e := by
  intro i j _ _ d d' hd hd' eq
  obtain ⟨scope, args⟩ := sameScope formed (source hd) (source hd') eq
  obtain ⟨types, consts⟩ := projections args
  simp only [nominalFaults, scope, types, consts]

/-! ## Recovering the arguments that survive erasure -/

private def fnArgs (xs : List Argument) := xs.filter fun x => x.kind == .fn

/-- A forwarded function still needs a slot, even where the result
of substitution will drop it. Its value is immaterial to this key. -/
private structure Agree (xs ys : List Argument) : Prop where
  kept : eraseArgs true xs = eraseArgs true ys
  functions : (fnArgs xs).length = (fnArgs ys).length

private theorem counts (xs : List Argument) :
    (typeParts xs).length = (xs.map Argument.kind).count .ty ∧
    (constants xs).length = (xs.map Argument.kind).count .const ∧
    (fnArgs xs).length = (xs.map Argument.kind).count .fn := by
  induction xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨t, c, f⟩ := ih
    unfold constants at c ⊢
    unfold fnArgs at f ⊢
    cases x <;> simp [typeParts, typePart, Argument.kind, t, c] <;> exact f

private theorem fitsKinds {sc : NameScope} {id : DeclId}
    (hx : fitsNominal sc id xs = true) (hy : fitsNominal sc id ys = true)
    (cs : constants xs = constants ys) : xs.map Argument.kind = ys.map Argument.kind := by
  have n := (counts xs).2.1.symm.trans ((congrArg List.length cs).trans (counts ys).2.1)
  cases h : nominalHeader sc id with
  | none => simp [fitsNominal, h] at hx
  | some ks =>
    simp only [fitsNominal, h, Option.any_some, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hx hy
    rcases hx with x | ⟨x, _⟩ <;> rcases hy with y | ⟨y, _⟩
    · exact x.trans y.symm
    · rw [x.trans y.symm] at n
      simp at n
    · rw [y.trans x.symm] at n
      simp at n
    · exact List.append_cancel_right (x.trans y.symm)

private theorem splitParts {α : Type} {l r u v : List α}
    (eq : l ++ r = u ++ v) (len : l.length = u.length) : l = u ∧ r = v := by
  have first := congrArg (List.take l.length) eq
  simp only [List.take_left] at first
  rw [len, List.take_left] at first
  subst u
  exact ⟨rfl, List.append_cancel_left eq⟩

private theorem eraseCons (a : Argument) (xs : List Argument) :
    eraseArgs true (a :: xs) = eraseArgs true [a] ++ eraseArgs true xs := by
  simp only [eraseArgs]
  split <;> rfl

private theorem constantsCons (a : Argument) (xs : List Argument) :
    constants (a :: xs) = constants [a] ++ constants xs := by
  cases a <;> rfl

mutual
private theorem recoverArg (sc : NameScope) (a b : Argument)
    (ha : fullArgument sc [] a = true) (hb : fullArgument sc [] b = true)
    (k : a.kind = b.kind) (t : typeParts [a] = typeParts [b]) (c : constants [a] = constants [b]) :
    eraseArgs true [a] = eraseArgs true [b] := by
  cases a <;> cases b <;>
    simp [Argument.kind, typeParts, typePart, constants] at k t c <;> try rfl
  all_goals try solve
    | simp [eraseArgs, Argument.kind, Argument.erase, c]
    | obtain ⟨rfl, rfl⟩ := t; rfl
    | subst_vars; rfl
  rename_i id as' id' bs
  obtain ⟨rfl, types, consts⟩ := t
  rw [fullArgument, Bool.and_eq_true] at ha hb
  have args := recoverList sc as' bs ha.2 hb.2 (fitsKinds ha.1 hb.1 consts) types consts
  simp [eraseArgs, Argument.kind, Argument.erase, args]

private theorem recoverList (sc : NameScope) (xs ys : List Argument)
    (hx : fullList sc [] xs = true) (hy : fullList sc [] ys = true)
    (ks : xs.map Argument.kind = ys.map Argument.kind)
    (ts : typeParts xs = typeParts ys) (cs : constants xs = constants ys) :
    eraseArgs true xs = eraseArgs true ys := by
  cases xs with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [fullList, Bool.and_eq_true] at hx hy
      obtain ⟨k, ks'⟩ := List.cons.inj ks
      have k1 : [x].map Argument.kind = [y].map Argument.kind := by simp [k]
      have lenT : (typeParts [x]).length = (typeParts [y]).length := by
        rw [(counts [x]).1, (counts [y]).1, k1]
      have lenC : (constants [x]).length = (constants [y]).length := by
        rw [(counts [x]).2.1, (counts [y]).2.1, k1]
      have tcons (z : Argument) (zs : List Argument) :
          typeParts (z :: zs) = typeParts [z] ++ typeParts zs := by simp [typeParts]
      rw [tcons x xs, tcons y ys] at ts
      rw [constantsCons x xs, constantsCons y ys] at cs
      obtain ⟨t, ts'⟩ := splitParts ts lenT
      obtain ⟨c, cs'⟩ := splitParts cs lenC
      rw [eraseCons x xs, eraseCons y ys, recoverArg sc x y hx.1 hy.1 k t c,
        recoverList sc xs ys hx.2 hy.2 ks' ts' cs']
end

private theorem functionsEq (h : xs.map Argument.kind = ys.map Argument.kind) :
    (fnArgs xs).length = (fnArgs ys).length := by
  rw [(counts xs).2.2, (counts ys).2.2, h]

private theorem parents {e : EntryCase} {i j : Instance} (formed : Formed e.pr e.l3 e.p)
    (hi : e.reaches i) (hj : e.reaches j) (hd : e.requests i d) (hd' : e.requests j d')
    (eq : d.term.erase = d'.term.erase) : d.scope = d'.scope ∧ Agree d.args d'.args := by
  obtain ⟨scope, args⟩ := sameScope formed (source hd) (source hd') eq
  have a := (e.view e.r e.entry i hi).2.2.2.1 d hd
  have b := (e.view e.r e.entry j hj).2.2.2.1 d' hd'
  rw [NominalDemand.term, fullArgument, Bool.and_eq_true, scope] at a
  rw [NominalDemand.term, fullArgument, Bool.and_eq_true] at b
  exact ⟨scope, args, functionsEq (fitsKinds a.1 b.1 (projections args).2)⟩

private theorem callers {e : EntryCase} {enc : Encoding} {i j : Instance}
    (formed : Formed e.pr e.l3 e.p) (faith : EncodingFaithful enc) (view : ViewOf enc e.pr e.l3 e.p)
    (hi : e.reaches i) (hj : e.reaches j) (key : enc.pack i = enc.pack j)
    (fn : i.fn = j.fn) (sc : NameScope)
    (scope : Defined e.pr e.l3 e.p i.fn sc ∨ boundaryScope e.pr e.l3 e.p i.fn = some sc) :
    Agree i.args j.args := by
  have vi := view e.r e.entry i hi
  have vj := view e.r e.entry j hj
  obtain ⟨ki, fi⟩ := vi.2.1 sc scope
  obtain ⟨kj, fj⟩ := vj.2.1 sc (fn ▸ scope)
  have kinds := ki.trans kj.symm
  have len : (typeParts i.args).length = (typeParts j.args).length := by
    rw [(counts i.args).1, (counts j.args).1, kinds]
  have read := faith.2.2.2.2.2
  have ri := read _ i formed.1 vi.1 vi.2.2.2.2.2.1
  have rj := read _ j formed.1 vj.1 vj.2.2.2.2.2.1
  rw [key, len, rj] at ri
  obtain ⟨ts, cs⟩ := Prod.mk.inj (Option.some.inj ri.symm)
  exact ⟨recoverList sc _ _ fi fj kinds ts cs, functionsEq kinds⟩

/-! ## Substitution -/

private def singletonKey (x : Argument) := eraseArgs true [x]

private theorem typeSlots (xs : List Argument) :
    (xs.filter fun x => x.kind == .ty).map singletonKey =
    ((eraseArgs true xs).filter fun x => x.kind == .ty).map (fun x => [x]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [singletonKey, eraseArgs, Argument.erase, Argument.kind] at ih ⊢ <;> exact ih

private theorem typeSlot (agree : Agree xs ys) (j : Nat) :
    (actual xs .ty j).map singletonKey = (actual ys .ty j).map singletonKey := by
  have eq := typeSlots xs
  rw [agree.kept, ← typeSlots ys] at eq
  have h := congrArg (fun l => l[j]?) eq
  simpa only [List.getElem?_map, actual] using h

private theorem fnSlot (agree : Agree xs ys) (j : Nat) :
    (actual xs .fn j).map singletonKey = (actual ys .fn j).map singletonKey := by
  have drop (zs : List Argument) (lt : j < (fnArgs zs).length) :
      (actual zs .fn j).map singletonKey = some [] := by
    have k := (List.mem_filter.mp (List.getElem_mem lt)).2
    change ((fnArgs zs)[j]?).map singletonKey = _
    rw [List.getElem?_eq_getElem lt, Option.map_some]
    simp [singletonKey, eraseArgs, k]
  by_cases lt : j < (fnArgs xs).length
  · exact (drop xs lt).trans (drop ys (agree.functions ▸ lt)).symm
  · have le := Nat.le_of_not_gt lt
    change ((fnArgs xs)[j]?).map singletonKey = ((fnArgs ys)[j]?).map singletonKey
    rw [List.getElem?_eq_none le, List.getElem?_eq_none (agree.functions ▸ le)]

private theorem atHead {zs : List Argument} (head : Head) (same : Option.map (eraseArgs true) (substituteList xs ys) =
    Option.map (eraseArgs true) (substituteList zs ys)) :
    (substitute xs (head.term ys)).map singletonKey =
      (substitute zs (head.term ys)).map singletonKey := by
  cases hx : substituteList xs ys <;> cases hz : substituteList zs ys <;>
    simp only [hx, hz, Option.map_none, Option.map_some, Option.some.injEq] at same
  · cases head <;> simp [Head.term, substitute, hx, hz]
  · cases head <;>
      simp [Head.term, substitute, hx, hz, singletonKey, eraseArgs, Argument.erase, Argument.kind, same]

mutual
private theorem substArg (agree : Agree xs ys) (a : Argument) :
    (substitute xs a).map singletonKey = (substitute ys a).map singletonKey := by
  cases a with
  | typeParam j => exact typeSlot agree j
  | fnParam j => exact fnSlot agree j
  | constant c => simp only [substitute, (projections agree.kept).2]
  | nominal id l => exact atHead (.nominal id) (substList agree l)
  | function r l => exact atHead (.function r) (substList agree l)
  | _ => rfl

private theorem substList (agree : Agree xs ys) (l : List Argument) :
    (substituteList xs l).map (eraseArgs true) = (substituteList ys l).map (eraseArgs true) := by
  cases l with
  | nil => rfl
  | cons a l =>
    have one := substArg agree a
    have more := substList agree l
    cases hx : substitute xs a <;> cases hy : substitute ys a <;>
      simp only [hx, hy, Option.map_none, Option.map_some, Option.some.injEq] at one
    · simp [substituteList, hx, hy]
    · unfold singletonKey at one
      cases tx : substituteList xs l <;> cases ty : substituteList ys l <;>
        simp only [tx, ty, Option.map_none, Option.map_some, Option.some.injEq] at more
      · simp [substituteList, hx, hy, tx, ty]
      · rename_i x y us vs
        simp [substituteList, hx, hy, tx, ty, eraseCons x us, eraseCons y vs, one, more]
end

private theorem repeatSubst (agree : Agree xs ys) (sub : substitute xs a = some b) :
    ∃ b', substitute ys a = some b' := by
  have same := substArg agree a
  rw [sub, Option.map_some] at same
  obtain ⟨v, hv, _⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨v, hv⟩

private theorem childSubst {l t : List Argument} (sub : substituteList xs l = some t)
    (mem : a ∈ l) : ∃ b ∈ t, substitute xs a = some b := by
  obtain ⟨len, pos⟩ := GeneratedProof.substituted_args sub
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have lt := hi
  rw [← len] at lt
  obtain ⟨x, hx, he⟩ := pos i _ (List.getElem?_eq_getElem lt)
  rw [List.getElem?_eq_getElem hi] at hx
  cases hx
  exact ⟨_, List.getElem_mem lt, he⟩

/-- A head written inside a callback remains a subterm of the full
result, including when the callback is erased from an enclosing key. -/
private theorem written {id : DeclId} {l : List Argument} {t : Argument}
    (part : Subterm a t) (eq : t = .nominal id l) (sub : substitute xs a = some b) :
    ∃ u, substituteList xs l = some u ∧ Subterm b (.nominal id u) := by
  induction part generalizing b with
  | self =>
    rw [eq, substitute] at sub
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp sub
    exact ⟨u, hu, .self _⟩
  | nominal decl as' x _ mem _ ih | function decl as' x _ mem _ ih =>
    rw [substitute] at sub
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp sub
    obtain ⟨y, hy, sy⟩ := childSubst hb mem
    obtain ⟨u, hu, hp⟩ := ih eq sy
    exact ⟨u, hu, by first | exact .nominal _ _ y _ hy hp | exact .function _ _ y _ hy hp⟩
  | left _ _ _ _ hp _ | right _ _ _ _ hp _ =>
    subst t
    exact False.elim (GeneratedProof.no_const_app (d := .nominal id) (ys := l) hp)

/-! ## Transport all nominal subterms of a result -/

variable {e : EntryCase} {ds : Visits} {i : Instance}

private def Covered (e : EntryCase) (ds : Visits) (a : Argument) : Prop :=
  ∀ d, Demands e.pr e.l3 e.p a d → d.term.erase ∈ erasedKeys ds

private def Inputs (e : EntryCase) (ds : Visits) (xs : List Argument) : Prop :=
  ∀ x ∈ xs, Covered e ds x

private theorem Covered.part (cover : Covered e ds a) (part : Subterm a b) : Covered e ds b :=
  fun d hd => cover d ⟨hd.1, hd.2.1, GeneratedProof.trans part hd.2.2⟩

private theorem Covered.args (head : Head) (cover : Covered e ds (head.term xs)) :
    Inputs e ds xs :=
  fun _ hx => cover.part (GeneratedProof.child head hx)

/-- Only the head that was written has to be found at the representative.
The other case is already covered, even if its callback differs there. -/
private theorem transport (agree : Agree xs ys) (inputs : Inputs e ds xs)
    (sub : substitute xs a = some b)
    (replay : ∀ b', substitute ys a = some b' → Covered e ds b') : Covered e ds b := by
  intro d hd
  let id := DeclId.program d.scope.m d.scope.d.name
  rcases GeneratedProof.origin hd.2.2 (d := .nominal id) (ys := d.args) rfl sub with
    ⟨x, hx, part⟩ | ⟨l, part, substArgs⟩
  · exact inputs x hx d ⟨hd.1, hd.2.1, part⟩
  obtain ⟨b', sub'⟩ := repeatSubst agree sub
  obtain ⟨u, su, hu⟩ := written (id := id) (l := l) part rfl sub'
  have same := substList agree l
  rw [substArgs, su, Option.map_some, Option.map_some] at same
  have mem := replay b' sub' { d with args := u } ⟨hd.1, hd.2.1, hu⟩
  have eq : d.term.erase = (NominalDemand.mk d.scope u d.request).term.erase := by
    simp only [NominalDemand.term, Argument.erase, Option.some.inj same]
  exact eq.symm ▸ mem

private theorem atSite {s : Modules.Site} (demand : Demands e.pr e.l3 e.p a d) :
    Demands e.pr e.l3 e.p a { d with request := s } :=
  ⟨demand.1, demand.2.1, demand.2.2⟩

/-! ## The closure rows and their requests -/

private structure Run (e : EntryCase) (ds : Visits) where
  formed : Formed e.pr e.l3 e.p
  rows : RowReader
  vs : ClosureRows
  complete : CompleteRows e vs
  recoveredRows : Recovers rows e vs
  closed : VisitClosure rows e vs ds
  genuine : ∀ k d, (k, d) ∈ ds → ∃ i, e.reaches i ∧ e.requests i d

/-- Each use with a scope gets the same header and the two projections
from the one view witnessing recovery of the entire row list. -/
private theorem seeded (run : Run e ds) (hi : e.reaches i) :
    ∃ j, i.fn = j.fn ∧
      (∀ sc, Defined e.pr e.l3 e.p i.fn sc ∨ boundaryScope e.pr e.l3 e.p i.fn = some sc →
        Agree i.args j.args) ∧
      ∀ d, DirectRequest e.pr e.l3 e.p j d → d.term.erase ∈ erasedKeys ds := by
  obtain ⟨enc, faith, view, rows⟩ := run.recoveredRows
  have mem := (run.complete.2 enc faith view (enc.pack i)).mpr ⟨i, hi, rfl⟩
  obtain ⟨⟨key, parent⟩, hm, eq⟩ := List.mem_map.mp mem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨j, read, hj, packed, _⟩ := rows k key parent hk
  have same : enc.pack i = enc.pack j := eq.symm.trans packed
  have fn := (faith.2.1 i).symm.trans ((congrArg Modules.Inst.fn same).trans (faith.2.1 j))
  exact ⟨j, fn, callers run.formed faith view hi hj same fn, run.closed.seeds k _ hk j read⟩

private theorem writtenUse (run : Run e ds) (hi : e.reaches i) (inputs : Inputs e ds i.args)
    {sc : NameScope} {s : Modules.Site} (hsc : Defined e.pr e.l3 e.p i.fn sc)
    (used : Use sc s a) (sub : substitute i.args a = some b) : Covered e ds b := by
  obtain ⟨j, fn, agree, seeds⟩ := seeded run hi
  apply transport (agree sc (.inl hsc)) inputs sub
  intro b' sub' d hd
  exact seeds { d with request := s }
    (.inr (.inr ⟨sc, a, b', fn ▸ hsc, used, sub', atSite hd⟩))

private theorem inferredUse (run : Run e ds) (hi : e.reaches i) (inputs : Inputs e ds i.args)
    {s : Modules.Site} (inf : Inferred e.pr e.l3 e.p i s b) : Covered e ds b := by
  obtain ⟨j, fn, agree, seeds⟩ := seeded run hi
  cases inf with
  | constant sc s src a defined mem item =>
    intro d hd
    exact seeds { d with request := s }
      (.inr (.inl ⟨a, .constant sc s src a (fn ▸ defined) mem item, atSite hd⟩))
  | signature sc a b boundary item sub =>
    apply transport (agree sc (.inr boundary)) inputs sub
    intro b' sub' d hd
    exact seeds { d with request := sc.d.site }
      (.inr (.inl ⟨b', .signature sc a b' (fn ▸ boundary) item sub', atSite hd⟩))

/-- The call is itself a written use in the caller. This covers the full
actuals before the callee can be merged with another closure row. -/
private theorem alongCalls (run : Run e ds) {j : Instance}
    (path : Walk (Calls e.pr e.l3 e.p) i j) :
    e.reaches i → Inputs e ds i.args → Inputs e ds j.args := by
  induction path with
  | refl => exact fun _ h => h
  | next i j _ step _ ih =>
    intro hi inputs
    have hj := GeneratedProof.joinWalk hi (.next i j j step (.refl j))
    obtain ⟨s, sc, a, defined, call, sub⟩ := step
    have cover := writtenUse run hi inputs defined (.inl call) sub
    exact ih hj (Covered.args (.function j.fn) cover)

private theorem arguments (inputs : Inputs e ds i.args) :
    Covered e ds (.function i.fn i.args) := by
  intro d hd
  have part := hd.2.2
  unfold NominalDemand.term at part
  cases part with
  | function _ _ x _ hx hp => exact inputs x hx d ⟨hd.1, hd.2.1, hp⟩

private theorem fieldUse (run : Run e ds) (hi : e.reaches i) (req : e.requests i d)
    (parent : Covered e ds d.term) {s : Modules.Site}
    (used : Use d.scope s a) (sub : substitute d.args a = some b) : Covered e ds b := by
  have src := source req
  have mem := parent d ⟨src.1, src.2, .self _⟩
  obtain ⟨key, hk, eq⟩ := List.mem_map.mp mem
  obtain ⟨⟨k, d'⟩, hd', rfl⟩ := List.mem_map.mp hk
  obtain ⟨j, hj, req'⟩ := run.genuine k d' hd'
  obtain ⟨scope, agree⟩ := parents run.formed hi hj req req' eq.symm
  have inputs : Inputs e ds d.args :=
    Covered.args (.nominal (.program d.scope.m d.scope.d.name)) parent
  apply transport agree inputs sub
  intro b' sub' child hc
  exact run.closed.fields k d' hd' { child with request := d'.request }
    ⟨s, a, b', scope ▸ used, sub', atSite hc, rfl⟩

private theorem requested (run : Run e ds) (hi : e.reaches i) (req : e.requests i d) :
    Covered e ds d.term := by
  have inputs := alongCalls run hi (.refl _) (by simp [Inputs, root])
  induction req with
  | argument sc d boundary hd site => exact (arguments inputs).part hd.2.2
  | inferred s a d inf hd site => exact (inferredUse run hi inputs inf).part hd.2.2
  | written sc s a b d defined used sub hd site =>
    exact (writtenUse run hi inputs defined used sub).part hd.2.2
  | nested parent s a b d req used sub hd site ih =>
    exact (fieldUse run hi req ih used sub).part hd.2.2

theorem coverage (formed : Formed e.pr e.l3 e.p) (rows : RowReader) (vs : ClosureRows)
    (complete : CompleteRows e vs) (lifted : Recovers rows e vs)
    (closed : VisitClosure rows e vs ds)
    (genuine : ∀ k d, (k, d) ∈ ds → ∃ i, e.reaches i ∧ e.requests i d)
    (needed : Needed e.pr e.l3 e.p e.r a) : a.erase ∈ erasedKeys ds := by
  obtain ⟨i, d, hi, req, rfl⟩ := needed
  have src := source req
  exact requested ⟨formed, rows, vs, complete, lifted, closed, genuine⟩ hi req d
    ⟨src.1, src.2, .self _⟩

end L3.ErasedRequests

open L3 in
theorem erasedRequestsCovered_of (verdicts : ModuleVerdictSources) : ErasedRequestsCovered := by
  intro e
  obtain ⟨sel, u, passed⟩ := e.modules
  have formed := (verdicts e.pr e.l3 sel e.p u passed).1
  refine ⟨ErasedRequests.faults e formed, ?_⟩
  intro rows vs complete lifted ds closed genuine a needed
  exact ErasedRequests.coverage formed rows vs complete lifted closed genuine needed

end Kernel
