module

public import Whitefoot.DescribeProof.Expressions.ExchangeBorrow
public import Whitefoot.DescribeProof.Expressions.ExchangeKept
public import Whitefoot.DescribeProof.Expressions.ExchangeOperandTypes
public import Whitefoot.DescribeProof.Expressions.RunOperandTypes

/-!
# The two old values of an exchange have one type [OP-11]

Chapter 7 types the two places of the exchange the row stands at alike
(`exchange_places_typed`). Each operand's path has that type in the source too
(`operand_same`), and the source has one type for each of chapter 7's.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend RootTypes SelectedTypes

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

/-- An operand of an exchange: the type of its path is the one chapter 7 has
at its place, in a store of the row with the same types of roots and the same tags above
the place. -/
theorem operand_same (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {writes : WritesTake R src env start m prior}
    (given : OperandPremises env start received m prior s f
      (cutting (rowWalking (h.runsAt free reach) (h.tries free) ready found plain writes False)) fn rd q written)
    {tree : Tree} {top : Nat}
    (listed : (tree, rd, top, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {o p : Tree} (atom : o.prod = "atom") (mem : (q, written (atomExpr o)) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written o)
    (refers : referredPlace? o = some p) (single : runBorrow? p = none)
    (measure : ∀ b, o = .node "atom" [.node "borrow_expr" [b, p]] →
      measured? (R.params src) (R.source src) p = none)
    (descriptor : rd.descriptorFor p = none) {name : String} {depth fuel : Nat}
    {acts more : List (Act (R.setting src))} {z : PlaceAt} (made : placeActs rd name depth p = some (acts, z))
    {st : State (R.setting src)} {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : EdgeOf R src m prior s f (acts ++ more) st b held) (after : OnEdge R src m prior s f more (st.applyAll acts) c out)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (taken : ActsTaken (R.setting src) st acts b c held out) {acc es : List RowEvent} {pl : Place}
    {ks : List Place} (begins : OperandBegins R src m s f strand rd.names fuel o acc es st b c.store (.ref pl ks))
    {v : SValuation} (holds : out v) (covers : CoversUnder (R.setting src) (st.applyAll acts) c v)
    (is_ : z.Is (st.applyAll acts) c v pl)
    (there : c.store.placeExists pl = true) (live : (c.store.root? pl.root).isSome = true) {ty : (R.setting src).Ty} (type : PathTyped (st.applyAll acts) z ty)
    {placeTy : (R.setting src).Ty → Option R.BodyTy}
    (tables : PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf)
    {T : Root → Option (R.setting src).Ty} {last : Store} {want : R.BodyTy}
    (roots : ∀ u, KeepsComplete u b.store →
      WaysKept.RootsMatch placeTy ((w.realized src env start received).run.rootTy strand.frames u) T)
    (rootsLast : WaysKept.RootsMatch placeTy ((w.realized src env start received).run.rootTy strand.frames last) T)
    (tags : ∀ u, KeepsComplete u b.store → TagsAbove u last pl) (left : ∀ u, Emptied u c.store → TagsAbove u last pl)
    (at_ : RowEdit.selectionPlaced (R.cells src) last
      ((w.realized src env start received).run.rootTy strand.frames last) want (.one pl) = true) :
    Same (R.ownType src) placeTy ty want := by
  have fn_ := given.fn_
  have tagsLast := left c.store (Emptied.refl _)
  cases depth with
  | zero => unfold placeActs at made; cases made
  | succ depth =>
  obtain ⟨x, r, steps, kids, scope, form⟩ := place_cases made
  rcases form with ⟨_, _, root, through, _⟩ | ⟨t, first, rest, as, rfl, word, _, rfl, _, through, _⟩ |
    ⟨above, step, rest, run, as, run_, bs, rfl, quiet, range, borrows, formed, gives, rfl, _, through, _⟩
  · exact direct_same h free reach ready found fn_ listed atom mem refers single kids scope through root after
      (placed.after taken (Formed.place_rootless made)) holds covers is_ type tables rootsLast tagsLast at_
  · exact referent_same h free reach ready found plain fn_ listed atom mem refers single measure descriptor made kids
      word scope through (OnEdge.next (later := more) edge.on) placed taken begins holds covers is_ type tables roots
      rootsLast tags tagsLast at_
  · have key : entriesBorrow? ((R.params src).key (R.source src)) p = none := by
      rw [← reading_key listed]
      exact exchange_no_set_borrow made
    obtain ⟨_, _, _, _, map, types, rooted, back⟩ := row_typed_source h.accepts h.reads h.laws fn_ edge.on listed
    exact ranged_same places forms entries selections h free reach ready found plain given listed map types rooted
      back atom mem origin refers single measure descriptor key kids scope (RunStart.of_place made kids quiet) range borrows formed gives
      through edge placed taken begins holds covers is_ there live type tables roots rootsLast tags left at_

namespace ExchangeSite

/-- The first operand's own walk witnesses the value at each consumption. -/
theorem wordsFirst (u : ExchangeSite R src m prior) (h : DescribePremises w permits src env start received) :
    ExchangeWords u.f.readAct u.a.store u.b.store u.as := by
  have four : OnEdge R src m prior u.s u.f (u.as ++ u.bs ++ [u.i, u.j, u.c, u.d]) u.st u.a u.held :=
    OnEdge.next (later := [.lit u.name .unit u.ty]) (by simpa using u.row.1)
  have ordinary := (exchange_writes_on_edge h.accepts h.reads h.laws u.lookup four u.listed u.inside u.kids
    u.args u.arg₁ u.arg₂ u.firstActs u.secondActs u.ri u.rj u.wc u.wd).1
  obtain ⟨_, _, _, _, _, _, _, _, typed⟩ := exchange_source h.accepts h.reads h.laws u.lookup four u.listed
    u.inside u.kids
  rw [u.args] at typed
  exact exchange_operand_words (R := R) (program := src) (reading_key u.listed) (reading_measure u.listed)
    u.plain (typed u.left List.mem_cons_self).1 u.arg₁ ordinary u.firstActs u.firstBegins.walk

/-- The second operand's own walk witnesses the value at each consumption. -/
theorem words (u : ExchangeSite R src m prior) (h : DescribePremises w permits src env start received) :
    ExchangeWords u.f.readAct u.b.store u.endWalk.store u.bs := by
  have four : OnEdge R src m prior u.s u.f (u.as ++ u.bs ++ [u.i, u.j, u.c, u.d]) u.st u.a u.held :=
    OnEdge.next (later := [.lit u.name .unit u.ty]) (by simpa using u.row.1)
  have ordinary := (exchange_writes_on_edge h.accepts h.reads h.laws u.lookup four u.listed u.inside u.kids
    u.args u.arg₁ u.arg₂ u.firstActs u.secondActs u.ri u.rj u.wc u.wd).2.1
  obtain ⟨_, _, _, _, _, _, _, _, typed⟩ := exchange_source h.accepts h.reads h.laws u.lookup four u.listed
    u.inside u.kids
  rw [u.args] at typed
  exact exchange_operand_words (R := R) (program := src) (reading_key u.listed) (reading_measure u.listed)
    u.plain (typed u.right (List.mem_cons_of_mem _ List.mem_cons_self)).1 u.arg₂ ordinary u.secondActs u.secondBegins.walk

/-- The acts of the first operand name its place, where the second's begin. -/
theorem firstIs (u : ExchangeSite R src m prior) (h : DescribePremises w permits src env start received)
    {v : SValuation} (hv : u.mid v) (cv : CoversUnder (R.setting src) (u.st.applyAll u.as) u.b v) :
    u.l.Is (u.st.applyAll u.as) u.b v u.p := by
  obtain ⟨wf, acts⟩ := u.located.edge.on.formed h.accepts h.reads h.laws
  obtain ⟨bs, last⟩ := RootTypes.formed_append acts
  have rootless := Formed.place_rootless u.secondActs
  have there := owned_root (owned_of_get u.px)
  have used := exchange_in_use (later := [u.j, u.c, u.d, .lit u.name .unit u.ty]) h.laws wf bs rootless u.ri
    (Bool.and_eq_true_iff.1 last).1 (u.located.refersFirst v hv cv u.p u.ks rfl).2
  have found := (u.located.refersFirst v hv cv u.p u.ks rfl).1 ((u.words h).emptied.exists_before there u.existsP) used
  have all : (u.st.applyAll u.as).actsFormed ((u.bs ++ [u.i, u.j]) ++ [u.c, u.d, .lit u.name .unit u.ty]) = true := by
    rw [List.append_assoc]
    exact acts
  obtain ⟨front, back⟩ := RootTypes.formed_append all
  exact exchange_storage h.laws wf found u.wc front (Bool.and_eq_true_iff.1 back).1

/-- The acts of the second operand name its place, where the reads begin. -/
theorem secondIs (u : ExchangeSite R src m prior) (h : DescribePremises w permits src env start received)
    {v : SValuation} (hv : u.out v)
    (cv : CoversUnder (R.setting src) ((u.st.applyAll u.as).applyAll u.bs) u.endWalk v) :
    u.r.Is ((u.st.applyAll u.as).applyAll u.bs) u.endWalk v u.q := by
  obtain ⟨wf, acts⟩ := u.located.last.on.formed h.accepts h.reads h.laws
  obtain ⟨front, back⟩ := RootTypes.formed_append (xs := [u.i, u.j, u.c]) (ys := [u.d, .lit u.name .unit u.ty]) acts
  obtain ⟨fi, rest⟩ := Bool.and_eq_true_iff.1 acts
  obtain ⟨second, keys⟩ := u.located.refersSecond v hv cv u.q u.ks' rfl
  have used := exchange_in_use (later := [u.c, u.d, .lit u.name .unit u.ty]) h.laws wf (before := [u.i])
    (Bool.and_eq_true_iff.mpr ⟨fi, rfl⟩) (Formed.rootless_one (Formed.reading_rootless _ _ _ u.ri)) u.rj
    (Bool.and_eq_true_iff.1 rest).1 keys
  exact exchange_storage h.laws wf (second u.existsQ used) u.wd front (Bool.and_eq_true_iff.1 back).1

/-- The two old values of an exchange have one type [OP-11]. Some valuation covers the
arrival where both places are found: no statement about the walk's stop is used. -/
theorem one_type (u : ExchangeSite R src m prior) (steps : PlacesStep) (forms : ReferencesForm)
    (entries : EntriesForm) (selections : SelectionForm) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {writes : WritesTake R src env start m prior}
    (given : OperandPremises env start received m prior u.s u.f
      (cutting (rowWalking (h.runsAt free reach) (h.tries free) u.ready u.found u.plain writes False))
      u.fn u.rd u.pos u.written)
    (some_ : ∃ v, u.out v ∧ CoversUnder (R.setting src) ((u.st.applyAll u.as).applyAll u.bs) u.endWalk v) :
    let read := (((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j
    RootTypes.valueTy read (u.name ++ " operand 0") = RootTypes.valueTy read (u.name ++ " operand 1") := by
  obtain ⟨placeTy, places⟩ := h.places
  have four : OnEdge R src m prior u.s u.f (u.as ++ u.bs ++ [u.i, u.j, u.c, u.d]) u.st u.a u.held :=
    OnEdge.next (later := [.lit u.name .unit u.ty]) (by simpa using u.row.1)
  obtain ⟨singleL, singleR, ⟨t, t', typeL, typeR, pathL, pathR⟩, _⟩ :=
    exchange_writes_on_edge h.accepts h.reads h.laws u.lookup four u.listed u.inside u.kids u.args u.arg₁ u.arg₂
      u.firstActs u.secondActs u.ri u.rj u.wc u.wd
  simp only [State.applyAll_append] at typeL typeR pathL pathR
  obtain ⟨_, _, mv, _, _, _, _, back, typed⟩ := exchange_source h.accepts h.reads h.laws u.lookup four u.listed
    u.inside u.kids
  rw [u.args] at typed
  have typedL := typed u.left List.mem_cons_self
  have typedR := typed u.right (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [← back] at typedL typedR
  obtain ⟨e, _, _, want, keeps, atP, atQ, _, wantP, wantQ⟩ :=
    exchange_places_typed h free reach u.ready u.found u.plain u.located.stands
  have first := u.wordsFirst h
  have second := u.words h
  have both := first.append second
  have rootsLast := WaysKept.rootType_match (placeTy := placeTy)
    (rt := (w.realized src env start received).run.rootTy u.strand.frames e) fun r s at_ =>
      WaysKept.root_typed places (show stackRootTy (R.bodies src) w.nodeOf u.strand.frames e r = some s from at_)
  have rootsL : ∀ g, KeepsComplete g u.a.store → WaysKept.RootsMatch placeTy
      ((w.realized src env start received).run.rootTy u.strand.frames g)
      (WaysKept.rootType placeTy ((w.realized src env start received).run.rootTy u.strand.frames e)) := by
    intro g here
    have same : (w.realized src env start received).run.rootTy u.strand.frames e =
        (w.realized src env start received).run.rootTy u.strand.frames g :=
      types_alike (prog := R.bodies src) (nodeOf := w.nodeOf) here both.emptied both.stays keeps
    rw [← same]
    exact rootsLast
  have rootsR : ∀ g, KeepsComplete g u.b.store → WaysKept.RootsMatch placeTy
      ((w.realized src env start received).run.rootTy u.strand.frames g)
      (WaysKept.rootType placeTy ((w.realized src env start received).run.rootTy u.strand.frames e)) := by
    intro g here
    have same : (w.realized src env start received).run.rootTy u.strand.frames e =
        (w.realized src env start received).run.rootTy u.strand.frames g :=
      types_alike (prog := R.bodies src) (nodeOf := w.nodeOf) here second.emptied second.stays keeps
    rw [← same]
    exact rootsLast
  have alike : ∀ (g : Store) d x y, g.get? d = some (.owned x) → g.get? d = some (.owned y) → x.tag? = y.tag? := by
    intro g d x y one two
    cases one.symm.trans two
    rfl
  obtain ⟨v, hv, cv⟩ := some_
  obtain ⟨v₀, hv₀, cv₀⟩ := (acts_back u.located.second ⟨v, hv, cv⟩).1
  obtain ⟨wf, acts⟩ := u.located.edge.on.formed h.accepts h.reads h.laws
  have rootlessL := Formed.place_rootless u.firstActs
  have placed : NamesPlaced u.rd.names u.f.readAct u.st u.a u.held := given.namesPlaced u.row
  have edge : EdgeOf R src m prior u.s u.f (u.as ++ (u.bs ++ [u.i, u.j, u.c, u.d, .lit u.name .unit u.ty]))
      u.st u.a u.held := by
    rw [← List.append_assoc]
    exact ⟨u.row.1, u.row.2.2⟩
  have origins : ∀ n ∈ (callArgs u.ck).map (·.2), RowOrigin R src u.f u.fn u.rd u.pos u.written n :=
    Arguments.call_origins u.origin u.kids
  rw [u.args] at origins
  have liveL := owned_root (owned_of_get u.px)
  have liveB : (u.b.store.root? u.p.root).isSome = true := by
    rcases second.emptied.roots u.p.root with same | gone
    · rw [← same]
      exact liveL
    · rw [gone] at liveL
      cases liveL
  have left := operand_same steps forms entries selections h free reach u.ready u.found u.plain given u.listed
    typedL.1 typedL.2 (origins u.left List.mem_cons_self) u.arg₁ singleL.1 singleL.2 u.firstSingle u.firstActs edge
    u.located.edge.on placed u.located.first u.firstBegins hv₀ cv₀ (u.firstIs h hv₀ cv₀)
    (second.emptied.exists_before liveL u.existsP) liveB
    (pathL.back h.laws (wellFormed_iff.1 wf) (RootTypes.formed_append acts).1 (Formed.place_rootless u.secondActs)) places
    rootsL rootsLast (fun _ here => tags_left here.tags both.emptied keeps.tags atP u.px)
    (fun u' e => tags_left (alike u') (e.trans second.emptied) keeps.tags atP u.px) wantP
  have right := operand_same steps forms entries selections h free reach u.ready u.found u.plain given u.listed
    typedR.1 typedR.2 (origins u.right (List.mem_cons_of_mem _ List.mem_cons_self)) u.arg₂ singleR.1 singleR.2
    u.secondSingle u.secondActs u.located.edge u.located.last.on (placed.after u.located.first rootlessL)
    u.located.second u.secondBegins hv cv (u.secondIs h hv cv) u.existsQ (owned_root (owned_of_get u.qy)) pathR places rootsR rootsLast (fun _ here => tags_left here.tags second.emptied keeps.tags atQ u.qy)
    (fun u' e => tags_left (alike u') e keeps.tags atQ u.qy) wantQ
  obtain rfl := SelectedTypes.same_type places.one left right
  exact typeL.trans typeR.symm

end ExchangeSite

end Kernel.DescribeProof
