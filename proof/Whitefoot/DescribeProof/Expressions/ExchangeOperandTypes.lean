module

import all Init.Data.String.Defs
public import Whitefoot.DescribeProof.Expressions.BindingKeys
public import Whitefoot.DescribeProof.Expressions.ExchangeSite
public import Whitefoot.DescribeProof.Expressions.ExchangeTypes
public import Whitefoot.DescribeProof.Expressions.ExchangeOperands
public import Whitefoot.DescribeProof.Expressions.OperandStores
public import Whitefoot.DescribeProof.Expressions.PlaceTypes
public import Whitefoot.DescribeProof.Expressions.ReachedTypes
public import Whitefoot.DescribeProof.WaysKept.Enters

/-!
# Chapter 7 gives an exchange's operand the type the source gives it [OP-11]

An operand that goes through a binding's referent reads the binding first. The row's
read of it is one chapter 7 admits, so the reference selects a place of the type the
binding refers to (`referent_placed`), and that is the type the source declares it with
(`declared_type`). The path below it leads to the operand's place at one type only, so the
type chapter 7 has there is the path's (`referent_same`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Extend StateProof.ValueActs RootTypes SelectedTypes

/-! ## The first read of an operand -/

section Rows

variable {Q : Type} {prm : RowParams} {source : Source} {act : ActId} {names : List (String × String)}

/-- The row of an operand that goes through a binding's referent begins with the read of
the binding, where the operand's walk gives a value. -/
theorem operand_reads {o p : Tree} (atom : o.prod = "atom") (refers : referredPlace? o = some p)
    (single : runBorrow? p = none) (key : entriesBorrow? (prm.key source) p = none)
    (plain : ∀ b, o = .node "atom" [.node "borrow_expr" [b, p]] →
      measured? prm source p = none ∧ descriptorBorrow? (prm.storage source) p = none)
    {x t : Tok} {first : Tree} {rest : List Tree} (kids : p.kids = .node "pbase" [.leaf x] :: first :: rest)
    (word : first.kids = [.leaf t]) {r : String} (scope : List.lookup x.text names = some r) {fuel : Nat}
    {reach : StrandReach} {s s' : Store} {es : List RowEvent} {h : Held}
    (walk : Walks (Q := Q) reach s (withAtom prm source act names fuel o) (.gives s' es h)) :
    ∃ after : (Held → Row Q) → Held → Row Q,
      ∀ k, withAtom prm source act names fuel o k = .read (Place.binding act r) (after k) := by
  have dead : ∀ {why : String}, (∀ k : Held → Row Q, withAtom prm source act names fuel o k = .outside why) → False := by
    intro why stops
    have other : Walks (Q := Q) reach s (withAtom prm source act names fuel o) (.stops why) := by
      intro k acc
      rw [stops k]
      simp only [execRow]
    cases Walks.unique walk other
  obtain ⟨ks, rfl⟩ := node_of atom (by decide)
  cases fuel with
  | zero => exact (dead (why := "an atom nested deeper than its tokens") fun k => by rw [withAtom]).elim
  | succ fuel =>
  unfold referredPlace? at refers
  split at refers
  · next b t' shape =>
    have shape : ks = [.node "borrow_expr" [b, t']] := shape
    subst ks
    cases refers
    obtain ⟨measure, descriptor⟩ := plain b rfl
    have form := fun k : Held → Row Q =>
      withAtom_borrow (act := act) (names := names) (fuel := fuel) (n := .node "atom" [.node "borrow_expr" [b, p]])
        rfl single key descriptor (fun e is => by rw [measure] at is; cases is) k
    cases fuel with
    | zero => exact (dead fun k => (form k).trans (withPlace_zero _ _)).elim
    | succ fuel =>
      cases fuel with
      | zero =>
        exact (dead fun k => (form k).trans ((withPlace_steps kids scope 0 _).trans (withSteps_zero _ _ _))).elim
      | succ fuel =>
        exact ⟨fun k h => afterReferent prm source act names fuel rest h fun q => k q.borrowed, fun k =>
          (form k).trans ((withPlace_steps kids scope (fuel + 1) _).trans (withSteps_referent word fuel _ _ _))⟩
  · next base shape =>
    have shape : ks = [.node "place" [base]] := shape
    subst ks
    cases refers
    have shape : base = .node "pbase" [.leaf x] := (List.cons.inj kids).1
    subst base
    have form := fun k : Held → Row Q =>
      withAtom_place (prm := prm) (source := source) (act := act) (names := names) (fuel := fuel)
        (n := .node "atom" [.node "place" [.node "pbase" [.leaf x]]]) rfl rfl k
    cases fuel with
    | zero => exact (dead fun k => (form k).trans (withPlace_zero _ _)).elim
    | succ fuel =>
      cases fuel with
      | zero =>
        exact (dead fun k =>
          (form k).trans ((withPlace_steps (steps := []) rfl scope 0 _).trans (withSteps_zero _ _ _))).elim
      | succ fuel =>
        exact ⟨fun k => k, fun k =>
          (form k).trans ((withPlace_steps (steps := []) rfl scope (fuel + 1) _).trans (withSteps_nil _ _ _))⟩
  · cases refers

end Rows

/-! ## The source's name of an operand's binding -/

/-- The base of an operand's place is a word of the source, not a name a part move holds a
value by. -/
theorem operand_token {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {fn : SourceFn} {q : SPos} {mv : PartMove}
    (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) (atoms : HeldAtoms mv.held) {o p : Tree}
    (atom : o.prod = "atom") (mem : (q, mv.written (atomExpr o)) ∈ typedExprs fn)
    (refers : referredPlace? o = some p) (single : runBorrow? p = none) {x : Tok} {steps : List Tree}
    (kids : p.kids = .node "pbase" [.leaf x] :: steps) : x.text.toList.head? ≠ some '#' := by
  have base : ∀ {p : Tree} {steps : List Tree}, (q, mv.written (atomExpr (.node "atom" [p]))) ∈ typedExprs fn →
      p.kids = .node "pbase" [.leaf x] :: steps → x.text.toList.head? ≠ some '#' := by
    intro p steps typed kids
    rw [written_expr, written_single] at typed
    have fit : Each Fit (mv.written p) :=
      ((typed_fit reads hf _ typed).kid (k := .node "atom" [mv.written p]) List.mem_cons_self).kid List.mem_cons_self
    exact (place_shape atoms fit kids).2.2.2
  obtain ⟨ks, rfl⟩ := node_of atom (by decide)
  unfold referredPlace? at refers
  split at refers
  · next b t shape =>
    have shape : ks = [.node "borrow_expr" [b, t]] := shape
    subst ks
    cases refers
    exact base ((borrow_back reads hf atoms mem).2 single).2 kids
  · next head shape =>
    have shape : ks = [.node "place" [head]] := shape
    subst ks
    cases refers
    have shape : head = .node "pbase" [.leaf x] := (List.cons.inj kids).1
    subst head
    exact base (steps := []) mem rfl
  · cases refers

/-- A path that selects a place reaches a type. -/
theorem selected_path_type {σ : StateSetting} {s : Store} {idx : String → Option Int} {ty : σ.Ty} {h : Held}
    {path : SPath} {p : Place} (sel : selectedPlace σ s idx ty h path = some p) : ∃ u, pathTy σ ty path = some u := by
  have one : ∀ {ty : σ.Ty} {g : Place} {ks : List Place} {path : SPath},
      selectedPlace σ s idx ty (.ref g ks) path = some p → ∃ u, pathTy σ ty path = some u := by
    intro ty g ks path sel
    rcases selected_from sel with ⟨rfl, _⟩ | ⟨_, _, _, u, _, walk, _⟩
    · exact ⟨ty, rfl⟩
    · exact ⟨u, StateProof.Writes.walk_type walk⟩
  cases h with
  | owned _ => simp [selectedPlace] at sel
  | ref g ks => exact one sel
  | range b es ks =>
    obtain ⟨i, rest, z, el, e, rfl, _, _, elem, _, sel⟩ := HeldReferences.selected_run.1 sel
    obtain ⟨u, last⟩ := one sel
    exact ⟨u, by simpa only [pathTy, elem, Option.bind_some] using last⟩

/-- What the acts name below a binding of the function's own is what the path selects from
the binding's place in the store. -/
theorem root_selected {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (covers : CoversUnder σ st a v) {r : String} {top p : Place} {path : SPath} {ty : σ.Ty} {ks : List Place}
    (own : st.formal? r = none) (typed : st.rootTyOf r = some ty) (placed : a.place r = some top)
    (named : placeUnder σ st v r path = some p) :
    selectedPlace σ a.store (intIn (evalAll σ v st)) ty (.ref top ks) (path.canonical st.canon) = some p := by
  obtain ⟨ver, version, type⟩ := rootTyOf_ver typed
  have here : v.place r = some top := by rw [covers.2.1, placed]
  have content := own_version covers own version here
  unfold placeUnder placeAtPath at named
  rw [here, version] at named
  dsimp only at named
  rw [unprojected own] at named
  dsimp only at named
  unfold selectedPlace
  dsimp only
  by_cases empty : (path.canonical st.canon).isEmpty = true
  · rw [ite_eq_left empty] at named ⊢
    exact named
  · rw [ite_eq_right empty] at named ⊢
    split at named
    · next w el holds has =>
      obtain rfl : ty = el := Option.some.inj (type.symm.trans has)
      obtain ⟨⟨q, u⟩, walk, last⟩ := Option.bind_eq_some_iff.1 named
      dsimp only at last
      split at last
      · cases last
        exact Option.bind_eq_some_iff.2 ⟨w, owned_of_get (content.trans holds),
          Option.bind_eq_some_iff.2 ⟨(q, u), walk, rfl⟩⟩
      · cases last
    · cases named

/-- Chapter 7 types the root of a binding of the newest frame by its declaration. -/
theorem binding_declared {P Ty : Type} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {f : Frame P}
    {callers : List (Frame P)} {store : Store} {x : String} {t : Ty}
    (typed : stackRootTy prog nodeOf (f :: callers) store (.binding f.act x) = some t) :
    ∃ n j b, nodeOf f.point = some (n, j) ∧ prog[n]? = some b ∧ b.decl? x = some (t, .own) := by
  unfold stackRootTy at typed
  dsimp only at typed
  have first : (f :: callers).find? (·.act == f.act) = some f := by simp
  rw [first] at typed
  dsimp only at typed
  split at typed
  · next t' declared =>
    cases typed
    obtain ⟨b, body, decl⟩ := Option.bind_eq_some_iff.1 declared
    obtain ⟨⟨n, j⟩, point, body⟩ := Option.bind_eq_some_iff.1 body
    exact ⟨n, j, b, point, body, decl⟩
  · cases typed

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

/-! ## The reference read -/

/-- Where the row reads a binding that holds a reference next, the reference selects what
the binding is declared to refer to, in the store of the row there. -/
theorem referent_placed (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {row : Row SourcePt} {r : String} {k : Held → Row SourcePt} {acc : List RowEvent} {st : State (R.setting src)}
    {a : ArrivalAt (R.setting src)} (stands : RowAt R src m s f strand False row acc st a)
    (cut : Cut row (.read (Place.binding f.readAct r) k)) {g : Held}
    (stored : a.store.get? (Place.binding f.readAct r) = some g) (ref : g.targets.isNone = false) :
    ∃ u n j b t z, KeepsComplete u a.store ∧ w.nodeOf f.point = some (n, j) ∧ (R.bodies src)[n]? = some b ∧
      b.decl? r = some (t, .ref) ∧ g.sel? = some z ∧
        RowEdit.selectionPlaced (R.cells src) u
          ((w.realized src env start received).run.rootTy strand.frames u) t z = true := by
  obtain ⟨k₀, rfl, _⟩ := cut.at_read
  obtain ⟨u, path, keeps, _⟩ := stands.stands
  have direct : (Place.binding f.readAct r).redirectBy strand.reach.redirect = Place.binding f.readAct r := by
    rw [plain]
    rfl
  have here : u.get? (Place.binding f.readAct r) = some g :=
    keeps.references (.binding f.readAct r) g stored ref
  have starts : (Row.read (Place.binding f.readAct r) k₀).attempt strand.reach =
      .access { kind := .read, place := Place.binding f.readAct r } none := by
    show Attempt.access { kind := .read, place := (Place.binding f.readAct r).redirectBy strand.reach.redirect } none = _
    rw [direct]
  rcases row_reads_typed (h.runsAt free reach) (h.tries free) stands.ordinary ready found path (by decide) starts here with
    none_ | ⟨n, j, b, t, z, point, body, decl, sel, placed⟩
  · rw [none_] at ref
    cases ref
  · exact ⟨u, n, j, b, t, z, keeps, point, body, decl, sel, placed⟩

/-- Chapter 7 declares a binding with the type its root has on an edge. -/
theorem declared_type (h : DescribePremises w permits src env start received)
    (found : (R.source src).fn? f.point.fn = some fn) {acts : List (Act (R.setting src))}
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (edge : OnEdge R src m prior s f acts st a held) {r : String} (bound : r ∈ bindingRoots fn) {n j : Nat}
    {b : Body R.BodyTy} {t : R.BodyTy} {mode : BindMode} (point : w.nodeOf f.point = some (n, j))
    (body : (R.bodies src)[n]? = some b) (decl : b.decl? r = some (t, mode)) {ty : (R.setting src).Ty}
    (typed : st.rootTyOf r = some ty) :
    (match mode with
      | .own => some ty
      | .ref => (R.setting src).referent ty).bind (R.ownType src) = some t := by
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have named : (SPt.of f.point).fn = fn.name := (eq_of_beq (by have is := List.find?_some found; exact is)).symm
  obtain ⟨st0, _, before, after, _, transfer, rfl, _⟩ := edge
  obtain ⟨wf, wanted⟩ := (coded R src h.accepts h.reads h.laws hf).along _ st0 _ before (acts ++ after) transfer named
    (List.append_assoc _ _ _)
  obtain ⟨rootTy, pageTy, pages, given, matches_⟩ := h.bindings fn hf f.point n j b named point body
  have roots := roots_typed h.reads hf ⟨pages, given⟩ wf wanted
  obtain ⟨ver, at_, type⟩ := rootTyOf_ver typed
  have type : rootTy r = some ty := (roots.bindings r bound ver at_).symm.trans type
  cases mode with
  | own => exact matches_ r ty t .own type decl
  | ref => exact matches_ r ty t .ref type decl

/-- What the row reads at a binding that holds a reference has the type the binding is
declared to refer to, in a store with the same tags above a place below it. -/
theorem stored_typed (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    (fn_ : (R.source src).fn? f.point.fn = some fn) {row : Row SourcePt} {r : String} {k : Held → Row SourcePt}
    {acc : List RowEvent} {acts : List (Act (R.setting src))} {st : State (R.setting src)}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop} (stands : RowAt R src m s f strand False row acc st b)
    (cut : Cut row (.read (Place.binding f.readAct r) k)) (bound : r ∈ bindingRoots fn)
    (edge : OnEdge R src m prior s f acts st b held) {g : Held}
    (stored : b.store.get? (Place.binding f.readAct r) = some g) {t target : (R.setting src).Ty}
    (base : st.rootTyOf r = some t) (refers : (R.setting src).referent t = some target)
    {placeTy : (R.setting src).Ty → Option R.BodyTy}
    (places : PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf)
    {T : Root → Option (R.setting src).Ty} {last : Store} {pl : Place}
    (roots : ∀ u, KeepsComplete u b.store →
      WaysKept.RootsMatch placeTy ((w.realized src env start received).run.rootTy strand.frames u) T)
    (tags : ∀ u, KeepsComplete u b.store → TagsAbove u last pl) {x : Place × (R.setting src).Ty}
    (mem : x ∈ g.typedPlaces target) (over : x.1.covers pl = true) :
    TypedHere (R.setting src) (R.cells src) (R.ownType src) placeTy T last x.1 x.2 := by
  have isRef : g.targets.isNone = false := by
    cases g with
    | owned _ => exact absurd mem (by simp [Held.typedPlaces])
    | ref | range => rfl
  obtain ⟨u, n, j, b', declared, y, keeps, point, body, decl, holds, read⟩ :=
    referent_placed h free reach ready found plain stands cut stored isRef
  have known : ((R.setting src).referent t).bind (R.ownType src) = some declared :=
    declared_type h fn_ edge bound point body decl base
  rw [refers, Option.bind_some] at known
  exact SelectedTypes.reference_typed h.types places.steps places.apart places.word places.one (roots u keeps) holds known read mem
    ((tags u keeps).above over)

/-- What the first act of an operand reads is what the store held there, and the name it
gives that keeps the type of the binding. -/
theorem read_kept {σ : StateSetting} (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true)
    {ref r : String} {as : List (Act σ)} (formed : st.actsFormed (.read ref r [] :: as) = true)
    (own : st.formal? r = none) (quiet : Formed.Rootless as) {b c : ArrivalAt σ} {held out : SValuation → Prop}
    {p : Place} (here : b.place r = some p) (taken : ActsTaken σ st (.read ref r [] :: as) b c held out)
    {v : SValuation} (holds : out v) (covers : CoversUnder σ (st.applyAll (.read ref r [] :: as)) c v) :
    ∃ g t, b.store.get? p = some g ∧ st.rootTyOf r = some t ∧
      contentIn (evalAll σ v (st.applyAll (.read ref r [] :: as)))
        ((st.applyAll (.read ref r [] :: as)).canon ref) = some g ∧
        valueTy (st.applyAll (.read ref r [] :: as)) ref = some t := by
  have started : (Act.read ref r [] : Act σ).formedIn st = true ∧ (st.perform (.read ref r [])).actsFormed as = true :=
    Bool.and_eq_true_iff.mp formed
  have capture : st.capturePath r [] = true := by
    have one := started.1
    simp only [Act.formedIn, Bool.and_eq_true] at one
    exact one.1.2
  obtain ⟨ver, version⟩ := version_of_captured capture
  obtain ⟨g, stored, _, content⟩ := BindingKeys.read_before laws wf formed own version quiet here taken holds covers
  have wf' := wellFormed_iff.1 wf
  obtain ⟨t, _, base, same, value⟩ := value_read laws wf' started.1
  cases same
  exact ⟨g, t, stored, base, content, (keeps_acts laws (RootTypes.perform_wf laws wf' started.1) started.2).value value⟩

/-- An operand that goes through a binding's referent: the type of its path is the one
chapter 7 has at its place, in a store of the row with the same types of roots and the same
tags above the place. -/
theorem referent_same (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    (fn_ : (R.source src).fn? f.point.fn = some fn) {tree : Tree} {top : Nat}
    (listed : (tree, rd, top, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {o p : Tree} (atom : o.prod = "atom") (mem : (q, written (atomExpr o)) ∈ typedExprs fn)
    (refers : referredPlace? o = some p) (single : runBorrow? p = none)
    (measure : ∀ b, o = .node "atom" [.node "borrow_expr" [b, p]] →
      measured? (R.params src) (R.source src) p = none)
    (descriptor : rd.descriptorFor p = none) {name : String} {depth fuel : Nat}
    {as : List (Act (R.setting src))} {z : PlaceAt} {x t : Tok} {first : Tree} {rest : List Tree} {r ref : String}
    (made : placeActs rd name depth p = some (.read ref r [] :: as, z))
    (kids : p.kids = .node "pbase" [.leaf x] :: first :: rest) (word : first.kids = [.leaf t])
    (scope : List.lookup x.text rd.names = some r) (through : z.through = some ref)
    {st : State (R.setting src)} {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : OnEdge R src m prior s f (.read ref r [] :: as) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (taken : ActsTaken (R.setting src) st (.read ref r [] :: as) b c held out) {acc es : List RowEvent} {pl : Place}
    {ks : List Place} (begins : OperandBegins R src m s f strand rd.names fuel o acc es st b c.store (.ref pl ks))
    {v : SValuation} (holds : out v)
    (covers : CoversUnder (R.setting src) (st.applyAll (.read ref r [] :: as)) c v)
    (is_ : z.Is (st.applyAll (.read ref r [] :: as)) c v pl) {ty : (R.setting src).Ty}
    (type : PathTyped (st.applyAll (.read ref r [] :: as)) z ty)
    {placeTy : (R.setting src).Ty → Option R.BodyTy}
    (places : PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf)
    {T : Root → Option (R.setting src).Ty} {last : Store} {want : R.BodyTy}
    (roots : ∀ u, KeepsComplete u b.store →
      WaysKept.RootsMatch placeTy ((w.realized src env start received).run.rootTy strand.frames u) T)
    (rootsLast : WaysKept.RootsMatch placeTy ((w.realized src env start received).run.rootTy strand.frames last) T)
    (tags : ∀ u, KeepsComplete u b.store → TagsAbove u last pl) (tagsLast : TagsAbove c.store last pl)
    (at_ : RowEdit.selectionPlaced (R.cells src) last
      ((w.realized src env start received).run.rootTy strand.frames last) want (.one pl) = true) :
    Same (R.ownType src) placeTy ty want := by
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some fn_
  obtain ⟨mv, atoms, rfl, names⟩ := reading_scope h.reads hf listed
  have bound := (names _ _ (operand_token h.reads hf atoms atom mem refers single kids) scope).2
  have key : entriesBorrow? ((R.params src).key (R.source src)) p = none := by
    rw [← reading_key listed]
    exact exchange_no_set_borrow made
  obtain ⟨next, reads⟩ := operand_reads (Q := SourcePt) atom refers single key (fun b eq => ⟨measure b eq, by
    unfold ActReads.descriptorFor at descriptor
    rw [reading_measure listed, reading_storage listed, measure b eq] at descriptor
    exact descriptor⟩) kids word scope begins.walk
  obtain ⟨row, k, stands, cut⟩ := begins.row
  rw [reads k] at cut
  obtain ⟨wf, formed⟩ := edge.formed h.accepts h.reads h.laws
  have own := (edge.named h.accepts h.reads h.laws fn_ listed scope).1
  have quiet := Formed.place_rootless made
  obtain ⟨v₀, admit, before⟩ := (acts_back taken ⟨v, holds, covers⟩).1
  obtain ⟨g, t₁, stored, base, content, saved⟩ := read_kept h.laws wf formed own
    (fun act mem => quiet act (List.mem_cons_of_mem _ mem)) (placed v₀ admit before x.text r scope) taken holds covers
  obtain ⟨⟨tg, _, goes⟩, _⟩ := is_.2 ref through
  obtain ⟨g', tr, rty, content', typed, target, sel⟩ := HeldReferences.through_parts goes
  have held_ : g' = g := Option.some.inj (content'.symm.trans content)
  rw [held_] at sel
  have read_ : tr = t₁ := Option.some.inj (typed.symm.trans saved)
  rw [read_] at target
  obtain ⟨end_, reached⟩ := selected_path_type sel
  have eq : end_ = ty := by
    refine type.through ref end_ through ?_
    rw [saved, Option.bind_some, target, Option.bind_some]
    exact (pathTy_canonical _ _ _).symm.trans reached
  subst eq
  exact (TypedHere.selected h.types places.within (CountRows.cells_lawful ((h.runsAt free reach).owned).1)
    (fun _ mem over => stored_typed h free reach ready found plain fn_ stands cut bound edge stored base target places
      roots tags mem over) sel reached tagsLast).same h.laws places.steps places.apart rootsLast at_

/-- A binding of the function's own has its type where chapter 7 types a place below it. -/
theorem binding_here (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    {acts : List (Act (R.setting src))} {st : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (edge : OnEdge R src m prior s f acts st c held) {r : String}
    (bound : r ∈ bindingRoots fn) {base : (R.setting src).Ty} (typed : st.rootTyOf r = some base)
    {placeTy : (R.setting src).Ty → Option R.BodyTy}
    (places : PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf)
    {T : Root → Option (R.setting src).Ty} {last : Store} {want : R.BodyTy}
    (rootsLast : WaysKept.RootsMatch placeTy ((w.realized src env start received).run.rootTy strand.frames last) T)
    {pl : Place} (above : (Place.binding f.readAct r).covers pl = true)
    (at_ : RowEdit.selectionPlaced (R.cells src) last
      ((w.realized src env start received).run.rootTy strand.frames last) want (.one pl) = true) :
    TypedHere (R.setting src) (R.cells src) (R.ownType src) placeTy T last (Place.binding f.readAct r) base := by
  obtain ⟨t, rooted⟩ := RowFormedStep.PlaceAt.rooted (selectionPlaced_one.1 at_)
  have root : pl.root = .binding f.readAct r := (StateProof.covers_iff.1 above).1
  rw [root] at rooted
  have own_ := Others.read_ready (h.runsAt free reach).toLandsAt ready
  obtain ⟨_, other, there, _, _, _, callers, frames⟩ := ready
  obtain rfl : strand = other := Option.some.inj (found.symm.trans there)
  have declared : stackRootTy (R.bodies src) w.nodeOf (f :: callers) last (.binding f.act r) = some t := by
    rw [← frames, ← own_]
    exact rooted
  obtain ⟨n, j, b, point, body, decl⟩ := binding_declared declared
  have known : R.ownType src base = some t := declared_type h fn_ edge bound point body decl typed
  obtain ⟨t', kept, placedT⟩ := rootsLast _ _ rooted
  obtain rfl := places.one base t' t known placedT
  exact ⟨.inl ⟨base, kept, .nil _ _⟩, t, known, placedT⟩

/-- The same of an operand below a binding of the function's own. -/
theorem direct_same (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand)
    (fn_ : (R.source src).fn? f.point.fn = some fn) {tree : Tree} {top : Nat}
    (listed : (tree, rd, top, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {o p : Tree} (atom : o.prod = "atom") (mem : (q, written (atomExpr o)) ∈ typedExprs fn)
    (refers : referredPlace? o = some p) (single : runBorrow? p = none) {x : Tok} {steps : List Tree} {r : String}
    {z : PlaceAt} (kids : p.kids = .node "pbase" [.leaf x] :: steps)
    (scope : List.lookup x.text rd.names = some r) (through : z.through = none) (root : z.root = some r)
    {acts : List (Act (R.setting src))} {st : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (edge : OnEdge R src m prior s f acts st c held)
    (placed : NamesPlaced rd.names f.readAct st c held) {pl : Place}
    {v : SValuation} (holds : held v) (covers : CoversUnder (R.setting src) st c v) (is_ : z.Is st c v pl)
    {ty : (R.setting src).Ty} (type : PathTyped st z ty) {placeTy : (R.setting src).Ty → Option R.BodyTy}
    (places : PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf)
    {T : Root → Option (R.setting src).Ty} {last : Store} {want : R.BodyTy}
    (rootsLast : WaysKept.RootsMatch placeTy ((w.realized src env start received).run.rootTy strand.frames last) T)
    (tagsLast : TagsAbove c.store last pl)
    (at_ : RowEdit.selectionPlaced (R.cells src) last
      ((w.realized src env start received).run.rootTy strand.frames last) want (.one pl) = true) :
    Same (R.ownType src) placeTy ty want := by
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some fn_
  obtain ⟨mv, atoms, rfl, names⟩ := reading_scope h.reads hf listed
  have bound := (names _ _ (operand_token h.reads hf atoms atom mem refers single kids) scope).2
  have own := (edge.named h.accepts h.reads h.laws fn_ listed scope).1
  obtain ⟨base, typed, path⟩ := type.direct r through root
  have sel := root_selected (ks := []) covers own typed (placed v holds covers x.text r scope) (is_.1 r root).1
  exact (TypedHere.selected h.types places.within (CountRows.cells_lawful ((h.runsAt free reach).owned).1)
    (h := .ref (Place.binding f.readAct r) []) (fun y mem _ => by
      obtain rfl := List.mem_singleton.1 mem
      exact binding_here h free reach ready found fn_ edge bound typed places rootsLast (selected_over sel) at_) sel
    ((pathTy_canonical _ _ _).trans path) tagsLast).same h.laws places.steps places.apart rootsLast at_

end Kernel.DescribeProof
