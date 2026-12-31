module

public import Whitefoot.DescribeProof.Expressions.RunBaseWalk
public import Whitefoot.DescribeProof.LedEvaluation

/-!
# The type of an operand below a run [OP-11]

The acts of a place below a range step form the run of its base and go on from the run's
name. Each element of the run is a slot of the base, so where the base has the type its
path has, the operand's place has the type of its own path (`ranged_same`).

The base has its type for one of three reasons. It is all that a binding refers to, and the
row reads that reference as chapter 7 types it. Or the acts that find it name the place the
row finds (`base_found`), and the reference or the binding they start from has its type. Or
the acts form the run at the root the reference refers into, and the path of the reference
from there has the type the reference refers to (`place_refers`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs RootTypes SelectedTypes RowReach
  KnownReferents

/-! ## Shapes -/

/-- An operand with a range step is a borrow. -/
theorem borrowed_operand {o p : Tree} (atom : o.prod = "atom") (refers : referredPlace? o = some p) {x : Tok}
    {above rest : List Tree} {step : Tree} (kids : p.kids = .node "pbase" [.leaf x] :: (above ++ step :: rest))
    (range : hasNode step.kids "range_tail" = true) : ∃ b, o = .node "atom" [.node "borrow_expr" [b, p]] := by
  obtain ⟨cs, rfl⟩ := node_of atom (by decide)
  unfold referredPlace? at refers
  split at refers
  · next b t shape =>
    have shape : cs = [.node "borrow_expr" [b, t]] := shape
    subst cs
    cases refers
    exact ⟨b, rfl⟩
  · next top shape =>
    have shape : cs = [.node "place" [top]] := shape
    subst cs
    cases refers
    exact (word_no_range (List.cons.inj kids).2 range).elim
  · cases refers

/-- The acts of a place without a range step go on from its binding, or from what that
refers to. -/
theorem base_way {σ : StateSetting} {rd : ActReads σ} {name : String} {fuel : Nat} {base : Tree} {bs : List (Act σ)}
    {at_ : PlaceAt} (made : placeActs rd name fuel base = some (bs, at_)) {x : Tok} {above : List Tree} {r : String}
    (kids : base.kids = .node "pbase" [.leaf x] :: above) (scope : List.lookup x.text rd.names = some r)
    (plain : ∀ k ∈ above, hasNode k.kids "range_tail" = false) :
    (∃ fl, stepsActs rd name fl 0 above = some (bs, at_.path) ∧ at_.root = some r ∧ at_.through = none) ∨
      ∃ t s mid as fl, above = s :: mid ∧ s.kids = [.leaf t] ∧ stepsActs rd name fl 0 mid = some (as, at_.path) ∧
        bs = .read (name ++ " reference") r [] :: as ∧ at_.root = rd.referent r ∧
          at_.through = some (name ++ " reference") ∧ at_.referent = rd.place r := by
  cases fuel with
  | zero =>
    unfold placeActs at made
    cases made
  | succ fuel =>
  obtain ⟨x', r', steps', kids', scope', ways⟩ := place_cases made
  rw [kids] at kids'
  cases kids'
  cases scope.symm.trans scope'
  rcases ways with ⟨fl, gives, root, direct, _⟩ | ⟨t, s0, mid, as, is_, word, gives, acts_, root, through, refers⟩ |
    ⟨above', step', rest', _, _, _, _, is_, _, range', _⟩
  · exact .inl ⟨fl, gives, root, direct⟩
  · exact .inr ⟨t, s0, mid, as, fuel, is_, word, gives, acts_, root, through, refers⟩
  · have none_ := plain step' (by rw [is_]; exact List.mem_append_right _ List.mem_cons_self)
    rw [range'] at none_
    cases none_

namespace RowReach

/-- What a reference to one place reaches is below that place. -/
theorem reached_over {g a : Place} {ks : List Place} {path : SPath} (row : Reached (.ref g ks) path a) :
    g.covers a = true := by
  rcases row with ⟨_, _, _, same, rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, same, _⟩
  · cases same
    exact below_covers _ _
  · cases same

/-- The names of the offsets of two paths, one after the other, say nothing of how far they lead. -/
theorem reached_renamed {h : Held} {front back : SPath} {a : Place} (f g : String → String) (some_ : front ≠ [])
    (row : Reached h (front ++ back) a) : Reached h (front.canonical f ++ back.canonical g) a := by
  cases front with
  | nil => exact absurd rfl some_
  | cons s front =>
  rcases row with ⟨p, ks, rel, same, at_, long, slot⟩ | ⟨b, es, ks, i, tail, e, rel, same, split, mem, at_, long⟩
  · refine .inl ⟨p, ks, rel, same, at_, ?_, fun i tail eq => ?_⟩
    · rw [long, size_append, size_append, size_canonical, size_canonical]
    · cases s with
      | index j => exact slot j (front ++ back) rfl
      | field _ => cases eq
      | payload _ _ => cases eq
  · obtain ⟨rfl, rfl⟩ := List.cons.inj split
    refine .inr ⟨b, es, ks, f i, SPath.canonical front f ++ SPath.canonical back g, e, rel, same, rfl, mem, at_, ?_⟩
    refine long.trans ((size_append front back).trans ?_)
    rw [size_append, size_canonical, size_canonical]

end RowReach

theorem path_canonical_append (xs ys : SPath) (f : String → String) :
    (xs ++ ys).canonical f = xs.canonical f ++ ys.canonical f := List.map_append

theorem unindexed_canonical {path : SPath} (plain : Unindexed path) (f : String → String) :
    Unindexed (path.canonical f) := by
  intro i mem
  obtain ⟨s, there, eq⟩ := List.mem_map.1 mem
  cases s with
  | index j => exact plain j there
  | field _ => cases eq
  | payload _ _ => cases eq

/-! ## The root a reference refers into -/

section Source

variable {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {fn : SourceFn} {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}

/-- The acts know where a reference refers from the reading, and at a guard also from the
binding itself. -/
theorem place_known {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) {r : String} {rp : ReferentPlace}
    (known : rd.place r = some rp) :
    selectedReferent (prm.storage source) fn pt.pos r = some rp ∨ rp = { root := referentName r } := by
  unfold rowReads at listed
  split at listed
  · cases listed
  · dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      exact .inl known
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, _, is⟩ := List.mem_map.1 listed
        cases is
        exact .inl known
      · split at listed
        · cases List.mem_singleton.1 listed
          unfold guardReadsAt at known
          dsimp only at known
          split at known
          · exact .inr (Option.some.inj known).symm
          · exact .inl known
        · cases listed

/-- The path of what a reference refers to leads from its root's type to the type the
reference refers to. -/
theorem place_refers (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns)
    (map : MapRead prm sp source fn rootTy pageTy) {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat}
    {q : SPos} {written : Tree → Tree} (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt)
    {r : String} {rp : ReferentPlace} (known : rd.place r = some rp) (run : rp.run = false) (plain : Unindexed rp.path)
    (binds : r ∈ bindingRoots fn) :
    ∃ start, StartsAt σ fn rootTy rp.root start ∧
      ∀ t0 t1, start = some t0 → pathTy σ t0 rp.path = some t1 → (rootTy r).bind σ.referent = some t1 := by
  rcases place_known listed known with selected | rfl
  · exact (part_refers reads hf map selected run plain binds).2
  · refine ⟨_, .inl ⟨r, binds, rfl, rfl⟩, fun t0 t1 e type => ?_⟩
    cases (show some t0 = some t1 from type)
    exact e

end Source

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

/-- The roots of a state on an edge have the source's types. -/
theorem roots_on (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (fn_ : (R.source src).fn? f.point.fn = some fn) {acts : List (Act (R.setting src))} {st : State (R.setting src)}
    {a : ArrivalAt (R.setting src)} {held : SValuation → Prop} (edge : OnEdge R src m prior s f acts st a held)
    {rootTy : String → Option (R.setting src).Ty} {pageTy : (R.setting src).Ty → Option (R.setting src).Ty}
    (map : MapGiven (R.params src) (R.stateParams src) (R.source src) fn rootTy pageTy) :
    RootsTyped (R.params src) (R.stateParams src) (R.source src) fn rootTy f.point.pos (SPt.of f.point).phase st := by
  obtain ⟨st0, _, before, after, _, transfer, rfl, _⟩ := edge
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some fn_
  have named : (SPt.of f.point).fn = fn.name := (eq_of_beq (by have is := List.find?_some fn_; exact is)).symm
  obtain ⟨wf, wanted⟩ := (coded R src accepts reads laws hf).along _ st0 _ before (acts ++ after) transfer named
    (List.append_assoc _ _ _)
  exact roots_typed reads hf map wf wanted

/-- A binding the row reads a reference from refers to a type. -/
theorem referent_some (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    (fn_ : (R.source src).fn? f.point.fn = some fn) {row : Row SourcePt} {r : String} {k : Held → Row SourcePt}
    {acc : List RowEvent} {acts : List (Act (R.setting src))} {st : State (R.setting src)}
    {b : ArrivalAt (R.setting src)} {held : SValuation → Prop} (stands : RowAt R src m s f strand False row acc st b)
    (cut : Cut row (.read (Place.binding f.readAct r) k)) (bound : r ∈ bindingRoots fn)
    (edge : OnEdge R src m prior s f acts st b held) {g : Held}
    (stored : b.store.get? (Place.binding f.readAct r) = some g) (ref : g.targets.isNone = false)
    {t : (R.setting src).Ty} (base : st.rootTyOf r = some t) : ∃ target, (R.setting src).referent t = some target := by
  obtain ⟨_, n, j, b', declared, _, _, point, body, decl, _⟩ :=
    referent_placed h free reach ready found plain stands cut stored ref
  have known : ((R.setting src).referent t).bind (R.ownType src) = some declared :=
    declared_type h fn_ edge bound point body decl base
  obtain ⟨target, refers, _⟩ := Option.bind_eq_some_iff.1 known
  exact ⟨target, refers⟩

/-! ## The place the acts find for the base -/

/-- The acts of a base that the row walks as a place name the place it finds, in the store
the walk leaves. -/
theorem base_found (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm)
    {h : DescribePremises w permits src env start received} {free : RaceFreeRuns (R.started src start received) env}
    {reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m}
    {ready : Ready m s f} {found : m.strand? s = some strand} {plain : strand.reach.redirect = []}
    {writes : WritesTake R src env start m prior}
    (given : OperandPremises env start received m prior s f
      (cutting (rowWalking (h.runsAt free reach) (h.tries free) ready found plain writes False)) fn rd q written)
    {base : Tree} (is : base.prod = "place") (typed : (q, written (placeExpr base)) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written base) {depth : Nat} {name : String} {bs : List (Act (R.setting src))}
    {at_ : PlaceAt} (made : placeActs rd name depth base = some (bs, at_)) {later : List (Act (R.setting src))}
    {st : State (R.setting src)} {b : ArrivalAt (R.setting src)} {held : SValuation → Prop} {acc : List RowEvent}
    {row : Row SourcePt} (edge : EdgeOf R src m prior s f (bs ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held) (stands : RowAt R src m s f strand False row acc st b)
    {F : Nat} {k : KeyedPlace → Row SourcePt}
    (cut : Cut row (withPlace (R.params src) (R.source src) f.readAct rd.names F base k)) {u : Store}
    {es : List RowEvent} {kp : KeyedPlace}
    (walk : Walks (Q := SourcePt) strand.reach b.store
      (withPlace (R.params src) (R.source src) f.readAct rd.names F base) (.gives u es kp))
    (used : at_.InUse (st.applyAll bs) later) (there : u.placeExists kp.place = true)
    (some_ : ∃ v, held v ∧ CoversUnder (R.setting src) st b v) :
    ∃ b2 out2 v2, ActsTaken (R.setting src) st bs b b2 held out2 ∧ b2.store = u ∧ out2 v2 ∧
      CoversUnder (R.setting src) (st.applyAll bs) b2 v2 ∧ at_.Reads (st.applyAll bs) b2 v2 kp := by
  have walked := (operands_taken places forms entries selections given F).1.places F (Nat.le_refl _) base is
    (.inl typed) origin depth name bs at_ made later st b held acc k edge placed ⟨row, stands, cut⟩
  obtain ⟨wf, formed⟩ := edge.on.formed h.accepts h.reads h.laws
  cases walked with
  | stops why other _ =>
    have other : Walks (Q := SourcePt) strand.reach b.store
      (withPlace (R.params src) (R.source src) f.readAct rd.names F base) (.stops why) := other
    cases Walks.unique walk other
  | gives _ x _ b2 out2 other taken _ value _ _ =>
    have other : Walks (Q := SourcePt) strand.reach b.store
      (withPlace (R.params src) (R.source src) f.readAct rd.names F base) (.gives _ _ x) := other
    obtain ⟨store, _, same⟩ := WalkEnd.gives.inj (Walks.unique walk other)
    subst same
    obtain ⟨_, v2, holds, covers⟩ := acts_covered h.laws taken wf (RootTypes.formed_append formed).1 some_
    exact ⟨b2, out2, v2, taken, store.symm, holds, covers, (value v2 holds covers).1 (by rw [← store]; exact there) used⟩

/-! ## The operand -/

/-- An operand below a range step: the type of its path is the one chapter 7 has at its place,
in a store of the row with the same types of roots and the same tags above the place. -/
theorem ranged_same (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm)
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {writes : WritesTake R src env start m prior}
    (given : OperandPremises env start received m prior s f
      (cutting (rowWalking (h.runsAt free reach) (h.tries free) ready found plain writes False)) fn rd q written)
    {tree : Tree} {top : Nat} (listed : (tree, rd, top, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {rootTy : String → Option (R.setting src).Ty} {pageTy : (R.setting src).Ty → Option (R.setting src).Ty}
    {mv : PartMove} {B : String → Option (R.setting src).Ty} {st : State (R.setting src)}
    (map : MapRead (R.params src) (R.stateParams src) (R.source src) fn rootTy pageTy)
    (types : WalkTypes (R.params src) (R.stateParams src) (R.source src) fn q mv rd rootTy B) (rooted : Rooted rd B st)
    (back : written = mv.written) {o p : Tree} (atom : o.prod = "atom") (mem : (q, written (atomExpr o)) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written o) (refers : referredPlace? o = some p) (single : runBorrow? p = none)
    (measure : ∀ b, o = .node "atom" [.node "borrow_expr" [b, p]] →
      measured? (R.params src) (R.source src) p = none)
    (descriptor : rd.descriptorFor p = none) (key : entriesBorrow? ((R.params src).key (R.source src)) p = none)
    {x : Tok} {r name : String} {above rest : List Tree} {step : Tree}
    (kids : p.kids = .node "pbase" [.leaf x] :: (above ++ step :: rest)) (scope : List.lookup x.text rd.names = some r)
    (quiet : ∀ k ∈ above, hasNode k.kids "range_tail" = false) (range : hasNode step.kids "range_tail" = true)
    {run : RunBorrow} (borrows : runBorrow? (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [step])) = some run)
    {depth fs fuel : Nat} {as tail later : List (Act (R.setting src))} {made : RunSource}
    (formed : runActs rd name depth run (borrowOf (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [step]))) =
      some (as, made)) {z : PlaceAt} {nsteps : String} {j : Nat}
    (gives : stepsActs rd nsteps fs j rest = some (tail, z.path)) (through : z.through = some name)
    {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : EdgeOf R src m prior s f ((as ++ tail) ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (taken : ActsTaken (R.setting src) st (as ++ tail) b c held out) {acc es : List RowEvent} {pl : Place}
    {ks : List Place} (begins : OperandBegins R src m s f strand rd.names fuel o acc es st b c.store (.ref pl ks))
    {v : SValuation} (holds : out v) (covers : CoversUnder (R.setting src) (st.applyAll (as ++ tail)) c v)
    (is_ : z.Is (st.applyAll (as ++ tail)) c v pl) (there : c.store.placeExists pl = true)
    (live : (c.store.root? pl.root).isSome = true) {ty : (R.setting src).Ty}
    (type : PathTyped (st.applyAll (as ++ tail)) z ty) {placeTy : (R.setting src).Ty → Option R.BodyTy}
    (tables : PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf)
    {T : Root → Option (R.setting src).Ty} {last : Store} {want : R.BodyTy}
    (roots : ∀ u, KeepsComplete u b.store →
      WaysKept.RootsMatch placeTy ((w.realized src env start received).run.rootTy strand.frames u) T)
    (rootsLast : WaysKept.RootsMatch placeTy ((w.realized src env start received).run.rootTy strand.frames last) T)
    (tags : ∀ u, KeepsComplete u b.store → TagsAbove u last pl) (left : ∀ u, Emptied u c.store → TagsAbove u last pl)
    (at_ : RowEdit.selectionPlaced (R.cells src) last
      ((w.realized src env start received).run.rootTy strand.frames last) want (.one pl) = true) :
    Same (R.ownType src) placeTy ty want := by
  subst back
  have fn_ := given.fn_
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some fn_
  have law := CountRows.cells_lawful ((h.runsAt free reach).owned).1
  have keys : ∀ s, rd.key s = (R.params src).key (R.source src) s := fun s => congrFun (reading_key listed) s
  have ordinary : ∀ b, o = .node "atom" [.node "borrow_expr" [b, p]] →
      measured? (R.params src) (R.source src) p = none ∧
        descriptorBorrow? ((R.params src).storage (R.source src)) p = none := fun b eq => ⟨measure b eq, by
    unfold ActReads.descriptorFor at descriptor
    rw [reading_measure listed, reading_storage listed, measure b eq] at descriptor
    exact descriptor⟩
  have bound : r ∈ bindingRoots fn := by
    obtain ⟨mv', atoms, same, names⟩ := reading_scope h.reads hf listed
    exact (names _ _ (operand_token h.reads hf types.atoms atom mem refers single kids) scope).2
  -- the source's trees of the run
  obtain ⟨sign, shape⟩ := borrowed_operand atom refers kids range
  have seen := borrow_back h.reads hf types.atoms (o := sign) (p := p) (by rw [← shape]; exact mem)
  have isPlace := seen.1
  obtain ⟨pks, rfl⟩ := node_of isPlace (by decide)
  have originP : RowOrigin R src f fn rd q mv.written (.node "place" pks) := by
    rw [shape] at origin
    exact (origin.kid (u := .node "borrow_expr" [sign, .node "place" pks]) List.mem_cons_self).kid
      (u := .node "place" pks) (List.mem_cons_of_mem _ List.mem_cons_self)
  have typedRun := (walkedOn_steps given isPlace (WalkedOn.of_walked isPlace (.inl (seen.2 single).2) originP) kids).2
    above step rest rfl quiet range
  obtain ⟨lastIs, ends, base_, _⟩ := run_borrow_parts borrows
  have step_ : step = run.step := by
    have last : (Tree.node "place" ((.node "pbase" [.leaf x] :: above) ++ [step])).kids.getLast? = some step :=
      List.getLast?_concat
    exact Option.some.inj (last.symm.trans lastIs)
  subst step_
  have baseKids : run.base.kids = .node "pbase" [.leaf x] :: above := by
    rw [base_]
    exact List.dropLast_concat
  obtain ⟨baseProd, baseTyped, _, _⟩ := run_seen h.reads hf types.atoms (e := borrowOf (.node "place" ((.node "pbase" [.leaf x] :: above) ++ [run.step]))) rfl borrows typedRun
  have baseOrigin := (origin_run (origin_range originP isPlace kids) borrows).1 baseProd
  -- the acts, part by part
  have allEmpty : EmptiesAll rd.names as := (operands_empty rd depth).run name run _ _ formed
  have tailEmpty : EmptiesAll rd.names tail := (operands_empty rd fs).steps _ _ _ _ gives
  cases depth with
  | zero =>
    unfold runActs at formed
    cases formed
  | succ depth =>
  obtain ⟨bs, at1, ls, lo, us, hi, tr, form, parts, whole⟩ := run_cases formed
  subst whole
  have way := base_way parts.base baseKids scope quiet
  have steps : BaseSteps above := by
    rcases way with ⟨_, taken_, _, _⟩ | ⟨t, k, mid, _, _, rfl, word, taken_, _⟩
    · exact .of_taken (steps_shapes taken_)
    · exact .inr ⟨k, mid, rfl, .inl ⟨t, word⟩, steps_shapes taken_⟩
  obtain ⟨wf, goodAll⟩ := edge.on.formed h.accepts h.reads h.laws
  have goodRun := (RootTypes.formed_append goodAll).1
  have good := (RootTypes.formed_append goodRun).1
  have some_ : ∃ v, held v ∧ CoversUnder (R.setting src) st b v := (acts_back taken ⟨v, holds, covers⟩).1
  have rootless : Formed.Rootless ((bs ++ ls ++ us ++ form) ++ tail) := fun act mem =>
    ((allEmpty.append tailEmpty) act mem).1
  -- the run at the end
  obtain ⟨tr', target, idx, rb, elems, rks, expr, refersT, content, sel, reached⟩ :=
    run_end h.laws wf formed goodRun through is_ type
  obtain rfl : tr = tr' := Option.some.inj (parts.type.symm.trans expr)
  suffices each : ∃ el, (R.setting src).element target = some el ∧ ∀ i more y,
      z.path.canonical (st.applyAll ((bs ++ ls ++ us ++ form) ++ tail)).canon = .index i :: more → y ∈ elems →
        selectedPlace (R.setting src) c.store idx el (.ref y []) more = some pl →
          TypedHere (R.setting src) (R.cells src) (R.ownType src) placeTy T last y el by
    obtain ⟨el, elem, each⟩ := each
    exact run_same h.laws h.types tables.within law tables.steps tables.apart rootsLast sel elem reached each
      (left _ (Emptied.refl _)) at_
  -- from what the row reaches the operand from, at the type of the base
  have finish : ∀ {way_ : Bool} {t0 ub : (R.setting src).Ty}, Below above way_ at1.path →
      startTy (B x.text) way_ = some t0 → pathTy (R.setting src) t0 at1.path = some ub → ∀ {g : Held},
        (∀ y ∈ g.typedPlaces ub, y.1.covers pl = true →
          TypedHere (R.setting src) (R.cells src) (R.ownType src) placeTy T last y.1 y.2) → RowReach.Reached g z.path pl →
          ∃ el, (R.setting src).element target = some el ∧ ∀ i more y,
            z.path.canonical (st.applyAll ((bs ++ ls ++ us ++ form) ++ tail)).canon = .index i :: more → y ∈ elems →
              selectedPlace (R.setting src) c.store idx el (.ref y []) more = some pl →
                TypedHere (R.setting src) (R.cells src) (R.ownType src) placeTy T last y el := by
    intro way_ t0 ub below begin_ ends_ g here row
    obtain ⟨target', el, refers', elem, elemU⟩ := run_base_element h.reads h.laws hf map types typedRun borrows expr
      below begin_ ends_
    obtain rfl : target = target' := Option.some.inj (refersT.symm.trans refers')
    refine ⟨el, elem, fun i more y split _ goes => element_same (i := i) h.types tables.within law here ?_ elemU goes⟩
    rw [← split]
    exact row.canonical _
  -- the base as the place its acts name
  have sameActs : ((bs ++ ls ++ us ++ form) ++ tail) ++ later = bs ++ (((ls ++ us) ++ form) ++ (tail ++ later)) := by
    simp only [List.append_assoc]
  have edgeB : EdgeOf R src m prior s f (bs ++ (((ls ++ us) ++ form) ++ (tail ++ later))) st b held := by
    rw [← sameActs]
    exact edge
  have located : ((∃ root, at1.root = some root ∧ made.place = some (root, at1.path)) ∨
      (at1.root = none ∧ made.place = none ∧ made.below = at1.path ∧ at1.path ≠ [] ∧ ∃ parent t,
        at1.through = some parent ∧ made.parent = some parent ∧
          (st.applyAll bs).tyOf ((st.applyAll bs).canon parent) = some t)) →
      (∀ a t, above = [a] → a.kids ≠ [.leaf t]) →
      ∃ b2 out2 v2 kp, ActsTaken (R.setting src) st bs b b2 held out2 ∧ out2 v2 ∧
        CoversUnder (R.setting src) (st.applyAll bs) b2 v2 ∧ at1.Reads (st.applyAll bs) b2 v2 kp ∧
          Emptied b2.store c.store ∧ at1.InUse (st.applyAll bs) (((ls ++ us) ++ form) ++ (tail ++ later)) ∧
            RowReach.Reached (.ref kp.place kp.keys) z.path pl := by
    intro how more
    obtain ⟨F, J, u, es₁, kp, n, es₂, q', walkO, one, two, same⟩ :=
      operand_base atom refers single key ordinary kids baseKids steps more ends scope begins.walk
    obtain ⟨row, k, stands, cut⟩ := begins.row
    rw [walkO k] at cut
    have used := base_used h.laws wf parts (by
      rw [show bs ++ ((ls ++ us) ++ form) = bs ++ ls ++ us ++ form by simp only [List.append_assoc]]
      exact good) (Formed.rootless_append ((Formed.walks_rootless rd depth).atom _ _ _ parts.lower)
        ((Formed.walks_rootless rd depth).atom _ _ _ parts.upper)) how (tail ++ later)
    have emptied := ranged_words (reading_key listed) (reading_measure listed) plain ends parts.lower parts.upper gives two
    have reachK : RowReach.Reached (.ref kp.place kp.keys) z.path pl := by
      rw [same]
      exact range_reach (base := .ref kp.place kp.keys) (fuel := n) keys ends gives two
    obtain ⟨b2, out2, v2, taken2, store, holds2, covers2, reads2⟩ :=
      base_found (h := h) (free := free) (reach := reach) places forms entries selections given baseProd baseTyped
        baseOrigin parts.base edgeB placed stands cut one used
        (exists_above (reached_over reachK) (emptied.exists_before live there)) some_
    exact ⟨b2, out2, v2, kp, taken2, holds2, covers2, reads2, by rw [store]; exact emptied, used, reachK⟩
  have rootlessB : Formed.Rootless bs := (Formed.walks_rootless rd depth).place _ _ _ parts.base
  have goodB : st.actsFormed bs = true := by
    have front := good
    simp only [List.append_assoc] at front
    exact (RootTypes.formed_append front).1
  obtain ⟨_, _, _, _, _, _, _, ways⟩ := source_cases parts.source
  rcases way with ⟨fl, stepsA, own1, direct⟩ | ⟨tok, s0, mid, as1, fl, rfl, word, stepsMid, isBs, own1, through1, ref1⟩
  · -- below a binding of the function's own
    have how : ∃ root, at1.root = some root ∧ made.place = some (root, at1.path) := by
      rcases ways with ⟨_, _, _, ⟨parent, by_, _⟩, _⟩ | ⟨_, ⟨root, own, place, _⟩ | ⟨none_, _⟩ | ⟨none_, _⟩⟩
      · rw [direct] at by_
        cases by_
      · exact ⟨root, own, place⟩
      · rw [own1] at none_
        cases none_
      · rw [own1] at none_
        cases none_
    have shapes := steps_shapes stepsA
    obtain ⟨b2, out2, v2, kp, taken2, holds2, covers2, reads2, emptied, used, row⟩ := located (.inl how) (by
      rintro a t rfl word
      have no := (shapes a List.mem_cons_self).not_referent
      simp [isReferentStep, word] at no)
    have isK : at1.Is (st.applyAll bs) b2 v2 kp.place := by
      rcases reads2 with is | ⟨_, _, _, none_, _⟩
      · exact is
      · rw [own1] at none_
        cases none_
    have edge2 := onEdge_after edgeB.on taken2
    have own2 := (edge2.named h.accepts h.reads h.laws fn_ listed scope).1
    have wellB := applyAll_wf h.laws (wellFormed_iff.1 wf) goodB
    obtain ⟨ver, version⟩ := Option.isSome_iff_exists.1 (used.1 direct r own1)
    obtain ⟨t0, topTy⟩ := Writes.version_typed wellB version
    have typed2 := rootTyOf_some version topTy
    have sel2 := root_selected (ks := []) covers2 own2 typed2 ((placed.after taken2 rootlessB) v2 holds2 covers2 x.text r scope)
      (isK.1 r own1).1
    obtain ⟨ub, reached2⟩ := selected_path_type sel2
    have over := reached_over row
    have typedBase := TypedHere.selected (T := T) (e := last) h.types tables.within law
      (h := .ref (Place.binding f.readAct r) []) (fun y mem _ => by
        obtain rfl := List.mem_singleton.1 mem
        exact binding_here h free reach ready found fn_ edge2 bound typed2 tables rootsLast
          (ov_covers_trans (selected_over sel2) over) at_) sel2 reached2 ((left _ emptied).above over)
    refine finish (way_ := false) ⟨?_, ?_⟩ ((rooted x.text r scope).1 t0
      (rootTyOf_back h.laws (wellFormed_iff.1 wf) goodB rootlessB typed2))
      ((pathTy_canonical _ _ _).symm.trans reached2) (fun y mem _ => ?_) row
    · cases above with
      | nil => rfl
      | cons a more => simp [(shapes a List.mem_cons_self).not_referent]
    · show StepsAs above at1.path
      exact RootTypes.steps_as _ _ _ _ _ stepsA
    · obtain rfl := List.mem_singleton.1 mem
      exact typedBase
  -- below what a binding refers to
  have kids' : (Tree.node "place" pks).kids = .node "pbase" [.leaf x] :: s0 :: (mid ++ run.step :: rest) := kids
  obtain ⟨next, starts⟩ := operand_reads (Q := SourcePt) atom refers single key ordinary kids' word scope begins.walk
  obtain ⟨rowO, k, stands, cut⟩ := begins.row
  rw [starts k] at cut
  obtain ⟨g, stored, reachG⟩ := operand_reached keys atom refers single key ordinary kids' word ends scope plain
    begins.walk stepsMid gives
  have isRef : g.targets.isNone = false := by
    rcases reachG with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl, _⟩ <;> rfl
  have firstFormed : (Act.read (name ++ " reference") r [] : Act (R.setting src)).formedIn st = true := by
    have front := goodB
    rw [isBs] at front
    exact (Bool.and_eq_true_iff.1 front).1
  obtain ⟨tb, _, base, _, _⟩ := value_read h.laws (wellFormed_iff.1 wf) firstFormed
  obtain ⟨target0, refers0⟩ := referent_some h free reach ready found plain fn_ stands cut bound edge.on stored isRef base
  have here : ∀ y ∈ g.typedPlaces target0, y.1.covers pl = true →
      TypedHere (R.setting src) (R.cells src) (R.ownType src) placeTy T last y.1 y.2 := fun _ mem over =>
    stored_typed h free reach ready found plain fn_ stands cut bound edge.on stored base refers0 tables roots tags mem over
  have refStep : isReferentStep s0 = true := by
    unfold isReferentStep
    rw [word]
  have asSteps := RootTypes.steps_as _ _ _ _ _ stepsMid
  have below : Below (s0 :: mid) true at1.path := ⟨by simp [refStep], by
    show StepsAs mid at1.path
    exact asSteps⟩
  have begin_ : startTy (B x.text) true = some target0 := by
    show (B x.text).bind (R.setting src).referent = some target0
    rw [(rooted x.text r scope).1 tb base]
    exact refers0
  cases mid with
  | nil =>
    have empty : at1.path = [] := by
      cases is : at1.path with
      | nil => rfl
      | cons s more =>
        rw [is] at asSteps
        exact (show False from asSteps).elim
    refine finish below begin_ (by rw [empty]; rfl) here ?_
    rw [empty] at reachG
    exact reachG
  | cons s1 mid =>
  have pathNe : at1.path ≠ [] := by
    intro empty
    rw [empty] at asSteps
    exact (show False from asSteps).elim
  have named : ((∃ root, at1.root = some root ∧ made.place = some (root, at1.path)) ∨
      (at1.root = none ∧ made.place = none ∧ made.below = at1.path ∧ at1.path ≠ [] ∧ ∃ parent t,
        at1.through = some parent ∧ made.parent = some parent ∧
          (st.applyAll bs).tyOf ((st.applyAll bs).canon parent) = some t)) →
      ∃ el, (R.setting src).element target = some el ∧ ∀ i more y,
        z.path.canonical (st.applyAll ((bs ++ ls ++ us ++ form) ++ tail)).canon = .index i :: more → y ∈ elems →
          selectedPlace (R.setting src) c.store idx el (.ref y []) more = some pl →
            TypedHere (R.setting src) (R.cells src) (R.ownType src) placeTy T last y el := by
    intro how
    obtain ⟨b2, out2, v2, kp, taken2, holds2, covers2, reads2, emptied, used, row⟩ := located how (by
      intro a t eq
      cases eq)
    have isK : at1.Is (st.applyAll bs) b2 v2 kp.place := by
      rcases reads2 with is | ⟨_, _, _, _, empty, _⟩
      · exact is
      · exact absurd empty pathNe
    have own := (edge.on.named h.accepts h.reads h.laws fn_ listed scope).1
    obtain ⟨v₀, admit, before⟩ := some_
    have here₀ := placed v₀ admit before x.text r scope
    clear located used
    subst isBs
    obtain ⟨g', tb', stored', base', content', saved⟩ := read_kept h.laws wf goodB own
      (fun act mem => rootlessB act (List.mem_cons_of_mem _ mem)) here₀ taken2 holds2 covers2
    obtain rfl : g = g' := Option.some.inj (stored.symm.trans stored')
    obtain rfl : tb = tb' := Option.some.inj (base.symm.trans base')
    obtain ⟨⟨tg, _, goes⟩, _⟩ := isK.2 _ through1
    obtain ⟨g2, t2, target2, content2, typed2, refers2, sel2⟩ := HeldReferences.through_parts goes
    obtain rfl : g2 = g := Option.some.inj (content2.symm.trans content')
    obtain rfl : t2 = tb := Option.some.inj (typed2.symm.trans saved)
    obtain rfl : target2 = target0 := Option.some.inj (refers2.symm.trans refers0)
    obtain ⟨ub, reached2⟩ := selected_path_type sel2
    have over := reached_over row
    have typedBase := TypedHere.selected (T := T) (e := last) h.types tables.within law
      (fun y mem above_ => here y mem (ov_covers_trans above_ over)) sel2 reached2 ((left _ emptied).above over)
    refine finish below begin_ ((pathTy_canonical _ _ _).symm.trans reached2) (fun y mem _ => ?_) row
    obtain rfl := List.mem_singleton.1 mem
    exact typedBase
  rcases ways with ⟨_, empty, _⟩ | ⟨_, ⟨root, own, place, _⟩ | ⟨_, noParent, rp, refersP, noWild, noRun, place⟩ |
    ⟨none_, noPlace, isBelow, parent, by_, from_⟩⟩
  · exact absurd empty pathNe
  · exact named (.inl ⟨root, own, place⟩)
  rotate_left
  · refine named (.inr ⟨none_, noPlace, isBelow, pathNe, parent, tb, by_, from_, ?_⟩)
    obtain rfl : name ++ " reference" = parent := Option.some.inj (through1.symm.trans by_)
    obtain ⟨tb', _, base', same, value⟩ := value_read h.laws (wellFormed_iff.1 wf) firstFormed
    cases same
    obtain rfl : tb = tb' := Option.some.inj (base.symm.trans base')
    have front := goodB
    rw [isBs] at front ⊢
    exact (keeps_acts h.laws (RootTypes.perform_wf h.laws (wellFormed_iff.1 wf) firstFormed)
      (Bool.and_eq_true_iff.1 front).2).value value
  -- the run is formed at the root the reference refers into
  have knownP : rd.place r = some rp := ref1.symm.trans refersP
  have fields : Unindexed rp.path := by
    intro i mem
    obtain rfl := ((LedAlike.evaluation_row h.reads hf listed).parent r rp knownP).1 i mem
    have has_ : rp.path.contains (.index "*") = true := List.contains_iff_mem.2 mem
    rw [noWild] at has_
    cases has_
  have formIs : form = [.formRange name (name ++ " length") rp.root (rp.path ++ at1.path) tr
      (.interval made.mode lo hi none) (.sub (.name hi) (.name lo))] := by
    have forms_ := parts.forms
    cases forms_ with
    | known root' path' place' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (place.symm.trans place'))
      rw [noParent]
    | part _ place' => rw [place] at place'; cases place'
    | below _ _ place' => rw [place] at place'; cases place'
  have formEmpty : EmptiesAll rd.names form := fun act mem => allEmpty act (List.mem_append_right _ mem)
  clear named located finish parts
  obtain ⟨act, actIs⟩ : ∃ act : Act (R.setting src), act = .formRange name (name ++ " length") rp.root
    (rp.path ++ at1.path) tr (.interval made.mode lo hi none) (.sub (.name hi) (.name lo)) := ⟨_, rfl⟩
  rw [← actIs] at formIs
  subst formIs
  have split1 : (bs ++ ls ++ us ++ [act]) ++ tail = (bs ++ ls ++ us) ++ ([act] ++ tail) := by
    simp only [List.append_assoc]
  have end3 : st.applyAll ((bs ++ ls ++ us ++ [act]) ++ tail) = (st.applyAll (bs ++ ls ++ us)).applyAll ([act] ++ tail) := by
    rw [split1, State.applyAll_append]
  have end4 : st.applyAll ((bs ++ ls ++ us ++ [act]) ++ tail) =
      ((st.applyAll (bs ++ ls ++ us)).applyAll [act]).applyAll tail := by
    rw [end3, State.applyAll_append]
  have placedEnd := placed.after taken rootless
  have edgeAll : OnEdge R src m prior s f ((bs ++ ls ++ us) ++ (([act] ++ tail) ++ later)) st b held := by
    have same : ((bs ++ ls ++ us ++ [act]) ++ tail) ++ later = (bs ++ ls ++ us) ++ (([act] ++ tail) ++ later) := by
      simp only [List.append_assoc]
    rw [← same]
    exact edge.on
  rw [split1] at taken
  obtain ⟨b3, mid3, taken3, rest3⟩ := taken_split _ taken
  have edge3 := onEdge_after edgeAll taken3
  obtain ⟨wf3, good3, _, _, _, _, _, _, _, after3⟩ := operands_after given edge3 rest3 (formEmpty.append tailEmpty)
    (by rw [← end3]; exact placedEnd) holds (by rw [← end3]; exact covers)
  obtain ⟨b4, mid4, one4, tail4⟩ := taken_split [act] rest3
  have edge4 : OnEdge R src m prior s f (tail ++ later) ((st.applyAll (bs ++ ls ++ us)).applyAll [act]) b4 mid4 :=
    onEdge_after (xs := [act]) (ys := tail ++ later) (by rw [← List.append_assoc]; exact edge3) one4
  obtain ⟨_, _, _, _, _, v4, holds4, _, _, after4⟩ := operands_after given edge4 tail4 tailEmpty
    (by rw [← end4]; exact placedEnd) holds (by rw [← end4]; exact covers)
  obtain ⟨v5, batch, _, _, _, one, output⟩ := from_one one4 v4 holds4
  have formedA : act.formedIn (st.applyAll (bs ++ ls ++ us)) = true := (Bool.and_eq_true_iff.1 good3).1
  subst actIs
  obtain ⟨ver, topT, ub, el, source, rb', es', ks', version, topTy, leads, elemU, elemT, _, way3, own3, slots⟩ :=
    formRange_elements one
  obtain ⟨has_, canon_, only⟩ := formRange_given h.laws wf3 formedA one output own3
  have contentN := content
  rw [end4, (after4.carried.names name (.inl has_)).trans canon_, after4.carried.content has_] at contentN
  obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj (only _ contentN)
  rw [refersT, Option.bind_some] at elemT
  rw [pathTy_append] at leads
  obtain ⟨t1, leadsF, leadsL⟩ := Option.bind_eq_some_iff.1 leads
  have rootsB := roots_on h.accepts h.reads h.laws fn_ edge.on map.toMapGiven
  have rootsS := roots_on h.accepts h.reads h.laws fn_ edge3 map.toMapGiven
  obtain ⟨start_, startsAt, leadsTo⟩ := place_refers h.reads hf map listed knownP noRun fields bound
  have startIs : start_ = some topT := by
    rcases startsAt with ⟨a, ha, root, eq⟩ | ⟨ha, eq⟩
    · rw [← eq]
      exact (rootsS.referents a ha _ (.inl root) ver version).symm.trans topTy
    · rw [← eq]
      exact (rootsS.bindings _ ha ver version).symm.trans topTy
  have sameT : t1 = target0 := by
    have by_ := leadsTo topT t1 startIs leadsF
    obtain ⟨verB, versionB, topB⟩ := rootTyOf_ver base
    rw [(rootsB.bindings r bound verB versionB).symm.trans topB, Option.bind_some, refers0] at by_
    exact (Option.some.inj by_).symm
  subst sameT
  refine ⟨el, elemT, fun i more y split memY goes => ?_⟩
  obtain ⟨n, slotEq⟩ := slots y memY
  rcases way3 with ⟨empty, _⟩ | ⟨_, sel3⟩
  · exact absurd (List.append_eq_nil_iff.1 empty).2 pathNe
  rw [path_canonical_append] at sel3
  have overB : rb.toPlace.covers pl = true := by
    have over := selected_over goes
    rw [slotEq] at over
    exact ov_covers_trans (below_covers _ _) over
  have typedBase := known_base (T := T) (e := last) h.types tables.within law here (i := i) (tail := more) (by
      rw [← split]
      exact reached_renamed _ _ pathNe reachG) (fun e => pathNe (StateProof.canonical_nil e)) sel3
    (unindexed_canonical fields _) ((pathTy_canonical _ _ _).trans leadsF) ((pathTy_canonical _ _ _).trans leadsL) elemU
    slotEq goes ((left _ after3.store).above overB)
  exact slots_typed h.types tables.within law typedBase elemU ⟨n, slotEq⟩

end Kernel.DescribeProof
