module

public import Whitefoot.DescribeStatements.References
public import Whitefoot.StateProof.AwayMidRow
public import Whitefoot.StateProof.ComparedCalls
public import Whitefoot.StateProof.RowTrail
public import Whitefoot.StateProof.WholeTyped

/-!
# The places a function's row and contract select at its entry are apart

EFF-5 has each caller compare the places the row and the contract of the function
it calls select from the arguments, where one is written. The states' form of the
comparison is `comparedApart`. This file proves it in one store, that of the
machine an activation begins in, from what chapter 9 says of the function's own
declaration there: the entries of two parameters are apart (`RowApartOn`,
`RowRangesApartOn`), and those of one parameter that EFF-5 compares are
(`OwnEntriesApart`).

- `region_typed`, `region_placed`: each region of a parameter (`EntryAt`) shows typed
  parts, each a word of a window or on the way chapter 9's path goes.
- `Origin`: what that says of a part the states compare.
- `compatible_origins`: two such parts pass the comparison.
- `comparedApart_entry`: so the whole comparison accepts.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace EntryApart

open Writes RegionReads PlacesSeen UnderRow TypedPath WholeTyped

variable {σ : StateSetting} {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]

/-- What an entry's comparison reads of the parameter `d` in the store `s` the activation
begins in, with the views of chapters 7 and 9.

- `listed`, `read`: its regions are the compared paths, each position with one value.
- `counted`, `known`: a position of the row is a natural number, and no clause names a
  position by a name that has no value.
- `sel`, `root`, `mode`: what it holds, `h`, which is what the machine has for it.
- `elem`, `keyed`: the type `u` of the places it selects, `t` being its own.
- `fit`, `comes`: the values there fit their types.
- `there`: it refers to values of its type. -/
structure ArgumentAt (σ : StateSetting) (tc : TypeCells T) (rt : Root → Option T) (val : Valuation) (own : Boundary T K)
    (o : OverlapAt T) (s : Store) (targets : String → Option Sel) (eval : Term → Option Int) (d : FormalReads) (ty : σ.Ty) (t u : T)
    (h : Held) (x : Sel) : Prop where
  listed : EntryListed σ tc own o d ty t
  read : CoversRead own o (positionTerms σ d) eval val
  counted : ∀ row ∈ d.rows, ∀ n ∈ row.positions, ∃ k : Nat, eval (.name n) = some (k : Int)
  known : ∀ r ∈ (clausesOf d).regions σ eval true, ObservationStep.missing ∉ r
  sel : h.sel? = some x
  root : targets d.parameter = some x
  mode : heldRange h = d.mode.isSome
  elem : if d.mode.isSome then tc.elem t = some u else t = u
  keyed : ∀ b es ks, h = .range b es ks → tc.entryView t = none → b.keyed = false
  fit : ∀ q ∈ x.places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b → ownedAt s c = some v →
    ∃ m, fitsF tc m b v [] = true
  comes : ∀ q ∈ x.places, Comes tc rt s s q u
  there : ReferentThere σ s ty h

/-- In a source activation the saved bindings supply the parameter targets.
At the caller the same argument facts can use the evaluated references. -/
abbrev EntryAt (σ : StateSetting) (tc : TypeCells T) (rt : Root → Option T) (val : Valuation)
    (own : Boundary T K) (o : OverlapAt T) (s : Store) (act : ActId) :=
  ArgumentAt σ tc rt val own o s (fun name => rootSel s act (.refParam name))

variable {targets : String → Option Sel}
variable {tc : TypeCells T} {rt : Root → Option T} {val : Valuation} {own : Boundary T K} {o : OverlapAt T} {s : Store}
  {act : ActId} {eval : Term → Option Int} {d : FormalReads} {ty : σ.Ty} {t u : T} {h : Held} {x : Sel}

/-! ## What a region shows -/

/-- What a reference shows lies under the roots of the places it holds. -/
theorem physical_root {c : Held} {y : ObservedPart} {z : Place} (h : physicalObservation c y = some z) :
    ∃ e ∈ heldPlaces c, z.root = e.root := by
  cases c with
  | owned => cases h
  | ref q ks =>
    have h : some (⟨q.root, q.path ++ y.path⟩ : Place) = some z := h
    cases h
    exact ⟨q, List.mem_singleton.2 rfl, rfl⟩
  | range b es ks =>
    cases path : y.path with
    | nil => simp [physicalObservation, path] at h
    | cons i rest =>
      simp only [physicalObservation, path] at h
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨e, List.mem_of_getElem? he, rfl⟩

/-- What is observed along a region of a parameter. -/
def shown (σ : StateSetting) (eval : Term → Option Int) (s : Store) (ty : σ.Ty) (h : Held) (r : ObservationPath) :
    List ObservedPart :=
  observePath σ (fun n => eval (.name n)) r [] ty (captureContents s h) (heldRange h)

/-- A part shown along a region that goes the way of a path is a word of a window's
layout, or lies on the path. -/
theorem region_placed (lawful : LawfulCells tc) (E : ArgumentAt σ tc rt val own o s targets eval d ty t u h x)
    {r : ObservationPath} {ts : List (StepR T)} (goes : RegionReads.Goes σ tc d (fun n => eval (.name n)) val ty t r ts) :
    .deref ∉ ts ∧ ∀ y ∈ shown σ eval s ty h r, y.typed = true → ∀ z, physicalObservation h y = some z →
      y.descriptor = true ∨ LiesOn tc val s x ts y.prefixOnly z := by
  obtain ⟨seen, path⟩ := goes_from goes E.sel E.mode E.elem E.keyed
  refine ⟨fun hd => Bool.false_ne_true (path.plain _ hd), fun y hy ht z hz => ?_⟩
  have done : FoundBefore tc rt val s s [] x ts y z → y.descriptor = true ∨ LiesOn tc val s x ts y.prefixOnly z := by
    rintro ((lies | ⟨e, ⟨he, _⟩, _⟩) | ⟨hd, _⟩)
    · exact .inr lies
    · exact absurd he List.not_mem_nil
    · exact .inl hd
  have sel := E.sel
  have fit := E.fit
  have comes := E.comes
  cases h with
  | owned => cases sel
  | ref b ks =>
    cases sel
    have hy : y ∈ observePath σ (fun n => eval (.name n)) r [] ty (ownedAt s b) false := hy
    obtain ⟨p, hp, found⟩ := seen_before lawful .none fit path comes seen [] y hy ht
    have e : z = b.below p := by
      have hz' : some (⟨b.root, b.path ++ y.path⟩ : Place) = some z := hz
      rw [hp, List.nil_append] at hz'
      exact (Option.some.inj hz').symm
    rw [← e] at found
    exact done found
  | range b es ks =>
    cases sel
    have hy : y ∈ observePath σ (fun n => eval (.name n)) r [] ty (some (projectRange s es)) true := hy
    exact done (run_before lawful .none fit path comes seen.1 seen.2 y hy ht z hz)

/-- A region that selects shows typed parts of a parameter's referent. -/
theorem region_typed (laws : StateLaws σ) (there : ReferentThere σ s ty h) {r : ObservationPath}
    (sel : Selecting σ (fun n => eval (.name n)) r ty)
    (length : heldRange h = true → ∀ m rest, r = .measure m :: rest → (m == "len") = true)
    (given : heldRange h = true → ∀ g rest, r = .group g :: rest →
      ∃ lo hi, g = .interval lo hi ∧ (intervalOffsets (fun n => eval (.name n)) lo hi).isSome = true) :
    ∀ y ∈ shown σ eval s ty h r, y.typed = true := by
  intro y hy
  unfold shown at hy
  obtain ⟨w, content, there⟩ := there
  cases h with
  | owned => exact False.elim there
  | ref b ks =>
    rw [content] at hy
    exact whole_typed laws _ r [] ty (some w) sel (fun _ e => by cases e; exact (Bool.and_eq_true_iff.1 there).2)
      (fun e => nomatch e) y hy
  | range b es ks =>
    obtain ⟨_, _, el, he, each⟩ := there
    refine range_typed laws _ he (b := projectRange s es) (fun i hi => ?_) sel (length rfl) (fun g rest e => ?_) y hy
    · rw [projectRange_count] at hi
      rw [projectRange_get, List.getElem?_eq_getElem hi, Option.bind_some]
      obtain ⟨c, at_, typed⟩ := each es[i] (List.getElem_mem hi)
      exact ⟨c, at_, (Bool.and_eq_true_iff.1 typed).2⟩
    · obtain ⟨lo, hi, rfl, some_⟩ := given rfl g rest e
      exact some_

/-- A clause's region selects no group. -/
theorem clause_plain {includeEntry : Bool} :
    ∀ r ∈ (clausesOf d).regions σ eval includeEntry, Plain r := by
  intro r mem
  have clause : ∀ (req : Bool) (l : List ReadUse),
      r ∈ (l.filter fun u => includeEntry || u.selection == some false).map (ReadUse.region σ (clausesOf d) req eval) →
        Plain r := by
    intro req l mem
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 mem
    refine observation_plain _ (fun t g => ?_) u.term
    show (if u.keepPosition σ (clausesOf d) req t then keptStep eval t else .every) ≠ .group g
    split
    · unfold keptStep
      split
      · exact fun e => nomatch e
      · split <;> exact fun e => nomatch e
    · exact fun e => nomatch e
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_append.1 mem with mem | mem
    · exact (List.not_mem_nil (show r ∈ ([] : List ObservationPath) from mem)).elim
    · exact clause true _ mem
  · exact clause false _ mem

/-- The ends of the elements an entry selects first are positions of the entry. -/
theorem row_ends {row : RowRegion} {lo hi : String} {rest : ObservationPath}
    (e : row.region eval = .group (.interval lo hi) :: rest) : lo ∈ row.positions ∧ hi ∈ row.positions := by
  have no : ∀ (p : SPath) (tail : ObservationPath), p ≠ [] →
      p.map (stepOf eval) ++ tail ≠ .group (.interval lo hi) :: rest := by
    intro p tail ne e
    cases p with
    | nil => exact ne rfl
    | cons st p =>
      have head : stepOf eval st = .group (.interval lo hi) := (List.cons.inj e).1
      cases st with
      | field f => exact nomatch (show ObservationStep.field f = _ from head)
      | payload v f => exact nomatch (show ObservationStep.payload v f = _ from head)
      | index n =>
        unfold stepOf at head
        cases hn : eval (.name n) with
        | none => simp [hn] at head
        | some z => simp [hn] at head
  obtain ⟨path, selection, suffix⟩ := row
  cases path with
  | cons st p =>
    have whole : ∃ tail, (st :: p).map (stepOf eval) ++ tail = RowRegion.region eval ⟨st :: p, selection, suffix⟩ := by
      cases selection <;> exact ⟨_, (List.append_assoc _ _ _).symm⟩
    obtain ⟨tail, eq⟩ := whole
    exact absurd (eq.trans e) (no _ tail (List.cons_ne_nil _ _))
  | nil =>
    cases selection with
    | interval l r =>
      have head : ObservationStep.group (.interval l r) = .group (.interval lo hi) := (List.cons.inj e).1
      cases head
      exact ⟨by simp [RowRegion.positions], by simp [RowRegion.positions]⟩
    | whole =>
      cases suffix with
      | nil => exact nomatch (show ([] : ObservationPath) = _ :: _ from e)
      | cons st p =>
        refine absurd ?_ (no (st :: p) [] (List.cons_ne_nil _ _))
        rw [List.append_nil]
        exact e
    | _ => exact nomatch (List.cons.inj e).1

omit [DecidableEq T] in
/-- An entry's region shows typed parts. -/
theorem row_shown (laws : StateLaws σ) (E : ArgumentAt σ tc rt val own o s targets eval d ty t u h x) {row : RowRegion}
    (mem : row ∈ d.rows) : ∀ y ∈ shown σ eval s ty h (row.region eval), y.typed = true := by
  have among : row.region eval ∈ entryRegions σ d eval := List.mem_append_left _ (List.mem_map.2 ⟨row, mem, rfl⟩)
  refine region_typed laws E.there (row_selecting row (E.listed.selects row mem) (E.counted row mem)) (fun hr => ?_)
    fun hr g rest e => ?_
  · exact (E.listed.ranges (E.mode.symm.trans hr) eval _ among).1
  · obtain ⟨lo, hi, rfl⟩ := (E.listed.ranges (E.mode.symm.trans hr) eval _ among).2 g rest e
    obtain ⟨ml, mh⟩ := row_ends e
    obtain ⟨l, hl⟩ := E.counted row mem lo ml
    obtain ⟨k, hk⟩ := E.counted row mem hi mh
    refine ⟨lo, hi, rfl, ?_⟩
    show ((eval (.name lo)).bind fun l => (eval (.name hi)).bind fun h =>
      if 0 ≤ l ∧ 0 ≤ h then some (List.range' l.toNat (h - l).toNat) else none).isSome = true
    rw [hl, hk]
    exact (congrArg Option.isSome (ite_eq_left (e := none) (And.intro (Int.natCast_nonneg l) (Int.natCast_nonneg k)))).trans rfl

omit [DecidableEq T] in
/-- A clause's region shows typed parts. -/
theorem clause_shown (laws : StateLaws σ) (E : ArgumentAt σ tc rt val own o s targets eval d ty t u h x) {r : ObservationPath}
    (mem : r ∈ (clausesOf d).regions σ eval true) : ∀ y ∈ shown σ eval s ty h r, y.typed = true := by
  have plain := clause_plain r mem
  refine region_typed laws E.there (plain_selecting r ty plain (E.known r mem)) (fun hr => ?_) fun _ g rest e => ?_
  · exact (E.listed.ranges (E.mode.symm.trans hr) eval r (List.mem_append_right _ mem)).1
  · rw [e] at plain
    exact absurd List.mem_cons_self (plain g)

/-! ## A part the states compare -/

/-- The part `p`, compared at the entry, is of a parameter that selects `x`, and is a word
of a window or lies on the way of a compared path from there, a write where `p` is one.
Where `p` is an entry's, the path is what the entry of chapter 9's row declares. -/
def ArgumentOrigin (own : Boundary T K) (o : OverlapAt T) (val : Valuation) (s : Store)
    (targets : String → Option Sel) (p : ComparedPart) : Prop :=
  ∃ x ts v c, targets p.argument = some x ∧ .deref ∉ ts ∧ (v, c) ∈ comparedCovers own ∧
    o.resolve c = some (.path ⟨.refParam p.argument, ts⟩) ∧ (p.writes = true → v = true ∧ p.support = false) ∧
    (p.descriptor = true ∨ LiesOn o.tc val s x ts p.support p.place) ∧
    (p.contractRead = false → ∃ r e, p.declared = some r ∧ e ∈ own.row ∧ e.root = p.argument ∧
      writtenAs r e.steps = true ∧ (p.writes = true → (e.cat == .writes) = true) ∧
      c = { root := .refParam p.argument, steps := e.steps })

/-- The part `p` is under the root of a place the argument it is compared for selects. -/
def UnderArgument (targets : String → Option Sel) (p : ComparedPart) : Prop :=
  ∃ x, targets p.argument = some x ∧ ∃ q ∈ x.places, p.place.root = q.root

omit [DecidableEq T] in
theorem ArgumentAt.under (E : ArgumentAt σ tc rt val own o s targets eval d ty t u h x) {y : ObservedPart}
    {z : Place} (shows : physicalObservation h y = some z) : ∃ q ∈ x.places, z.root = q.root := by
  obtain ⟨e, he, eq⟩ := physical_root shows
  have sel := E.sel
  cases h with
  | owned => cases sel
  | ref | range =>
    cases sel
    exact ⟨e, he, eq⟩

abbrev Origin (own : Boundary T K) (o : OverlapAt T) (val : Valuation) (s : Store) (act : ActId) :=
  ArgumentOrigin own o val s (fun name => rootSel s act (.refParam name))

/-- EFF-5 compares the two parts: they are of two parameters, or of two entries of one
whose declared paths do not overlap at every position. -/
def Compared (a b : ComparedPart) : Prop :=
  a.argument ≠ b.argument ∨ (a.contractRead = false ∧ b.contractRead = false ∧
    ∀ r r', a.declared = some r → b.declared = some r' → overlapAtEveryPosition r.declared r'.declared = false)

theorem Compared.symm {a b : ComparedPart} (h : Compared a b) : Compared b a := by
  rcases h with h | ⟨ha, hb, h⟩
  · exact .inl fun e => h e.symm
  · exact .inr ⟨hb, ha, fun r r' hr hr' => by
      rw [ComparedCalls.overlapAtEveryPosition_symm]
      exact h r' r hr' hr⟩

/-- A written part does not cover another it is compared with, and is apart from one that
is no support. -/
theorem written_away (whole : RowApartOn (fun _ => True) own o val s act) (below : RowRangesApartOn own o val s act)
    (entries : OwnEntriesApart own o val s act) {a b : ComparedPart} (A : Origin own o val s act a)
    (B : Origin own o val s act b) (hw : a.writes = true) (da : a.descriptor = false) (db : b.descriptor = false)
    (compared : Compared a b) (nf : a.place.root.isFrozen = false) :
    a.place.covers b.place = false ∧ (b.support = false → a.place.overlaps b.place = false) := by
  obtain ⟨x, ts, v, c, root, nd, mem, res, wr, lies, row⟩ := A
  obtain ⟨x', ts', v', c', root', nd', mem', res', _, lies', row'⟩ := B
  obtain ⟨rfl, sup⟩ := wr hw
  have lies := lies.resolve_left (by rw [da]; exact Bool.false_ne_true)
  have lies' := lies'.resolve_left (by rw [db]; exact Bool.false_ne_true)
  rcases lies with ⟨hs, _⟩ | ⟨Y, hY, e, he, cov⟩
  · rw [sup] at hs
    cases hs
  have outside := (ov_frozen_covers cov).symm.trans nf
  have stands := selects_of root nd hY
  have away : Away o.tc val s e x' ts' := by
    by_cases same : a.argument = b.argument
    · rcases compared with ne | ⟨ca, cb, apart⟩
      · exact absurd same ne
      obtain ⟨r, en, hd, hen, hroot, wa, hcat, hc⟩ := row ca
      obtain ⟨r', en', hd', hen', hroot', wa', _, hc'⟩ := row' cb
      obtain ⟨one, two⟩ := ComparedCalls.written_agree wa wa' (apart r r' hd hd')
      have both : o.OwnEntries own a.argument true (en'.cat == .writes) ts ts' :=
        ⟨en, hen, en', hen', hroot, hroot'.trans same.symm, hcat hw, rfl, one, two, by rw [← hc]; exact res,
          by rw [same, ← hc']; exact res'⟩
      have root' : rootSel s act (.refParam a.argument) = some x' := by
        rw [same]
        exact root'
      obtain ⟨h1, h2⟩ := entries _ _ _ _ _ both (Bool.true_or _) Y stands e he
      exact ⟨fun y hy q hq => ov_unfrozen outside (h1 y (selects_of root' nd' hy) q hq),
        fun k w hk => ov_unfrozen outside (h2 k (.one w) (stands_of root' (fun hm => nd' (List.mem_of_mem_take hm)) hk))⟩
    · exact away_of_rowApart whole below (rowApart_of same mem mem' res res' nd nd')
        (.inl rfl) (.inl rfl) stands he root' nd' outside
  obtain ⟨h1, h2⟩ := lies'.away away.1 away.2
  exact ⟨Bool.eq_false_iff.2 fun hc => Bool.eq_false_iff.1 h1 (ov_covers_trans cov hc),
    fun hp => ov_apart_of_covers (h2 hp) cov (ov_covers_refl _)⟩

/-- Two parts of the entry pass EFF-5's comparison. -/
theorem compatible_origins (whole : RowApartOn (fun _ => True) own o val s act)
    (below : RowRangesApartOn own o val s act) (entries : OwnEntriesApart own o val s act) {a b : ComparedPart}
    (A : Origin own o val s act a) (B : Origin own o val s act b)
    (na : a.place.root.isFrozen = false) (nb : b.place.root.isFrozen = false) : a.compatible b = true := by
  unfold ComparedPart.compatible
  split
  · rfl
  rename_i writes
  split
  · rfl
  rename_i words
  split
  · rfl
  rename_i same
  have da : a.descriptor = false := Bool.eq_false_iff.2 fun h => words (by rw [h, Bool.true_or])
  have db : b.descriptor = false := Bool.eq_false_iff.2 fun h => words (by rw [h, Bool.or_true])
  have compared : Compared a b := by
    by_cases e : a.argument = b.argument
    · have none_ : (a.contractRead || b.contractRead ||
          a.declared.any fun x => b.declared.any fun y => overlapAtEveryPosition x.declared y.declared) = false :=
        Bool.eq_false_iff.2 fun h => same (Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 e, h⟩)
      obtain ⟨h1, h3⟩ := Bool.or_eq_false_iff.1 none_
      obtain ⟨ca, cb⟩ := Bool.or_eq_false_iff.1 h1
      refine .inr ⟨ca, cb, fun r r' hr hr' => ?_⟩
      rw [hr, hr'] at h3
      exact h3
    · exact .inl e
  have plain : ∀ {p : ComparedPart}, Origin own o val s act p → p.writes = true → p.support = false :=
    fun ⟨_, _, _, _, _, _, _, _, wr, _⟩ hw => (wr hw).2
  cases wa : a.writes with
  | true =>
    obtain ⟨h1, h2⟩ := written_away whole below entries A B wa da db compared na
    rw [plain A wa, ite_eq_right Bool.false_ne_true]
    cases sb : b.support with
    | true => rw [ite_eq_left rfl, h1]; rfl
    | false => rw [ite_eq_right Bool.false_ne_true, h2 sb]; rfl
  | false =>
    have wb : b.writes = true := by
      cases wb : b.writes with
      | true => rfl
      | false => exact absurd (by rw [wa, wb]; rfl) writes
    obtain ⟨h1, h2⟩ := written_away whole below entries B A wb db da compared.symm nb
    cases sa : a.support with
    | true => rw [ite_eq_left rfl, h1]; rfl
    | false => rw [ite_eq_right Bool.false_ne_true, plain B wb, ite_eq_right Bool.false_ne_true, overlaps_comm, h2 sa]; rfl

/-! ## The comparison -/

section Lists

variable {α β γ : Type} {P : β → Prop}

theorem mapM_all {F : α → Option (List β)} : ∀ {xs : List α},
    (∀ a ∈ xs, ∃ ys, F a = some ys ∧ ∀ y ∈ ys, P y) → ∃ yss, xs.mapM F = some yss ∧ ∀ y ∈ yss.flatten, P y
  | [], _ => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
  | a :: xs, h => by
    obtain ⟨ys, e, all⟩ := h a List.mem_cons_self
    obtain ⟨yss, es, alls⟩ := mapM_all fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨ys :: yss, by rw [List.mapM_cons, e, es]; rfl, fun y hy => ?_⟩
    rw [List.flatten_cons] at hy
    exact (List.mem_append.1 hy).elim (all y) (alls y)

theorem flatten_all {F : α → Option (List β)} {xs : List α}
    (h : ∀ a ∈ xs, ∃ ys, F a = some ys ∧ ∀ y ∈ ys, P y) :
    ∃ out, ((xs.mapM F).bind fun yss => some yss.flatten) = some out ∧ ∀ y ∈ out, P y := by
  obtain ⟨yss, e, all⟩ := mapM_all h
  exact ⟨yss.flatten, by rw [e]; rfl, all⟩

theorem both_all {F : α → Option (List β)} {G : γ → Option (List β)} {xs : List α} {zs : List γ}
    (h : ∀ a ∈ xs, ∃ ys, F a = some ys ∧ ∀ y ∈ ys, P y) (h' : ∀ a ∈ zs, ∃ ys, G a = some ys ∧ ∀ y ∈ ys, P y) :
    ∃ out, ((xs.mapM F).bind fun yss => (zs.mapM G).bind fun wss => some (yss ++ wss).flatten) = some out ∧
      ∀ y ∈ out, P y := by
  obtain ⟨yss, e, all⟩ := mapM_all h
  obtain ⟨wss, e', all'⟩ := mapM_all h'
  refine ⟨(yss ++ wss).flatten, by rw [e, e']; rfl, fun y hy => ?_⟩
  rw [List.flatten_append] at hy
  exact (List.mem_append.1 hy).elim (all y) (all' y)

theorem guard_all {parts : List ObservedPart} {g : ObservedPart → Option β} (typed : ∀ y ∈ parts, y.typed = true)
    (each : ∀ y ∈ parts, ∀ c, g y = some c → P c) :
    ∃ out, ((guard (parts.all (·.typed) = true) : Option Unit).bind fun _ => some (parts.filterMap g)) = some out ∧
      ∀ c ∈ out, P c := by
  have all : parts.all (·.typed) = true := List.all_eq_true.2 typed
  refine ⟨parts.filterMap g, by unfold guard; rw [ite_eq_left all]; rfl, fun c hc => ?_⟩
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hc
  exact each y hy c e

end Lists

/-- Only the typing guards of the observations at this call are needed.
A finite layout can check these locally. The general proof uses the state laws. -/
def ArgumentsTyped (sig : EntrySig σ) (params : List (RootEntry σ.toRelSetting))
    (own : Boundary T K) (o : OverlapAt T) (rt : Root → Option T) (val : Valuation)
    (s : Store) (targets : String → Option Sel) : Prop :=
  ∀ r d, (r, d) ∈ (entryRoots σ sig).known →
    ∀ e ty t u x, params.find? (fun y => y.name == d.parameter) = some e → σ.referent e.ty = some ty →
      ArgumentAt σ o.tc rt val own o s targets (entryIndex σ sig s params d) d ty t u e.held x →
      (∀ row ∈ d.rows, ∀ y ∈ shown σ (entryIndex σ sig s params d) s ty e.held
        (row.region (entryIndex σ sig s params d)), y.typed = true) ∧
      (∀ region ∈ (clausesOf d).regions σ (entryIndex σ sig s params d) true,
        ∀ y ∈ shown σ (entryIndex σ sig s params d) s ty e.held region, y.typed = true)

omit [DecidableEq T] in
theorem argumentsTyped_of_laws {sig : EntrySig σ} {params : List (RootEntry σ.toRelSetting)}
    (laws : StateLaws σ) : ArgumentsTyped sig params own o rt val s targets := by
  intro _ _ _ _ _ _ _ _ _ _ E
  exact ⟨fun _ hr => row_shown laws E hr, fun _ hr => clause_shown laws E hr⟩

/-- Evaluate all row and clause observations using just the parameter
targets. This precedes the choice of a caller or callee comparison. -/
theorem argument_parts {sig : EntrySig σ} {params : List (RootEntry σ.toRelSetting)}
    (typed : ArgumentsTyped sig params own o rt val s targets) (lawful : LawfulCells o.tc)
    (each : ∀ r d, (r, d) ∈ (entryRoots σ sig).known →
      ∃ e ty t u x, params.find? (fun y => y.name == d.parameter) = some e ∧ σ.referent e.ty = some ty ∧
        ArgumentAt σ o.tc rt val own o s targets (entryIndex σ sig s params d) d ty t u e.held x) :
    ∃ parts, comparisonParts σ sig s params = some parts ∧
      ∀ p ∈ parts, ArgumentOrigin own o val s targets p ∧ UnderArgument targets p := by
  refine flatten_all (F := _) fun ⟨r, d⟩ mem => ?_
  obtain ⟨e, ty, t, u, x, found, referent, E⟩ := each r d mem
  obtain ⟨rows, clauses⟩ := typed r d mem e ty t u x found referent E
  simp only [found, referent, Option.bind_eq_bind, Option.bind_some]
  have turn : ∀ {r : ObservationPath} {y : ObservedPart}, y ∈ observePath σ (fun n => frozenIndex (entryRoots σ sig) s
      (params.map fun e => (entryVerName e.name, some e.held)) d (.name n)) r [] ty (captureContents s e.held)
      (match e.held with | .range .. => true | _ => false) →
      y ∈ shown σ (frozenIndex (entryRoots σ sig) s (params.map fun e => (entryVerName e.name, some e.held)) d) s ty
        e.held r := by
    intro r y hy
    unfold shown
    revert hy
    cases e.held <;> exact id
  refine both_all (fun row hr => ?_) fun region hr => ?_
  · refine guard_all (fun y hy => ?_) fun y hy c hc => ?_
    · exact rows row hr y (turn hy)
    · have hy := turn hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hc
      obtain ⟨en, hen, hroot, hcat, written, ts, res, goes, -⟩ := E.listed.rows _ _ E.read row hr
      obtain ⟨nd, placed⟩ := region_placed lawful E goes
      refine ⟨⟨x, ts, en.cat == .writes, _, E.root, nd, ?_, res, fun hw => ?_, ?_,
        fun _ => ⟨row, en, rfl, hen, hroot, written, fun hw => ?_, rfl⟩⟩, x, E.root, E.under hz⟩
      · exact List.mem_append_left _ (List.mem_map.2 ⟨en, hen, by simp only [hroot]⟩)
      · obtain ⟨hw, sup⟩ := Bool.and_eq_true_iff.1 hw
        refine ⟨hcat (List.contains_iff_mem.1 hw), ?_⟩
        have sup : y.support = false := by simpa using sup
        show (y.support && !y.descriptor) = false
        rw [sup]
        rfl
      · exact placed y hy (rows row hr y hy) z hz
      · exact hcat (List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 hw).1)
  · refine guard_all (fun y hy => ?_) fun y hy c hc => ?_
    · exact clauses region hr y (turn hy)
    · have hy := turn hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hc
      rcases E.listed.contracts _ _ E.read region hr with ⟨ranged, m, rest, rfl⟩ | ⟨v, c, ts, mem', res, goes⟩
      · exfalso
        have held := E.mode.trans ranged
        revert held
        revert hz
        revert hy
        cases e.held with
        | range b es ks =>
          intro hy hz _
          have hy : y ∈ observePath σ (fun n => frozenIndex (entryRoots σ sig) s
              (params.map fun e => (entryVerName e.name, some e.held)) d (.name n)) (.measure m :: rest) [] ty
              (some (projectRange s es)) true := hy
          rw [observe_measure_range] at hy
          obtain rfl := List.mem_singleton.1 hy
          exact nomatch (show (none : Option Place) = some z from hz)
        | _ => exact fun _ _ held => absurd held Bool.false_ne_true
      · obtain ⟨nd, placed⟩ := region_placed lawful E goes
        refine ⟨⟨x, ts, v, c, E.root, nd, mem', res, fun hw => ?_, ?_, fun hc => ?_⟩, x, E.root, E.under hz⟩
        · exact absurd (show (false && !y.support) = true from hw) Bool.false_ne_true
        · exact placed y hy (clauses region hr y hy) z hz
        · exact absurd (show true = false from hc) (Bool.false_ne_true ∘ Eq.symm)

/-- The states' comparison at a function's entry accepts, where chapter 9 holds the entries
of the function's row and contract apart in the store the activation begins in and no
parameter leads into a frozen value. -/
theorem comparedApart_entry (laws : StateLaws σ) (lawful : LawfulCells o.tc)
    (whole : RowApartOn (fun _ => True) own o val s act) (below : RowRangesApartOn own o val s act)
    (entries : OwnEntriesApart own o val s act)
    (ordinary : ∀ y x, rootSel s act (.refParam y) = some x → ∀ q ∈ x.places, q.root.isFrozen = false) {sig : EntrySig σ} {params : List (RootEntry σ.toRelSetting)}
    (each : ∀ r d, (r, d) ∈ (entryRoots σ sig).known →
      ∃ e ty t u x, params.find? (fun y => y.name == d.parameter) = some e ∧ σ.referent e.ty = some ty ∧
        EntryAt σ o.tc rt val own o s act (entryIndex σ sig s params d) d ty t u e.held x) : comparedApart σ sig s params = true := by
  obtain ⟨parts, e, origins⟩ := argument_parts (argumentsTyped_of_laws laws) lawful each
  unfold comparedApart
  rw [e]
  show ComparedPart.separated (parts ++ []) = true
  rw [List.append_nil]
  have plain : ∀ p ∈ parts, p.place.root.isFrozen = false := by
    intro p hp
    obtain ⟨x, root, q, hq, eq⟩ := (origins p hp).2
    rw [eq]
    exact ordinary _ x root q hq
  exact ComparedCalls.separated_of fun a ha b hb =>
    compatible_origins whole below entries (origins a ha).1 (origins b hb).1 (plain a ha) (plain b hb)

end EntryApart
end StateProof
end Kernel
