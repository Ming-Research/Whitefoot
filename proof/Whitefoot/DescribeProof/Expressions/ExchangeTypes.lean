module

public import Whitefoot.DescribeProof.Expressions.Exchange
public import Whitefoot.StateTypes

/-!
# The type of a saved operand at the opposite write [OP-11]

A parameter's referent has a root of its own. A read can use that root,
but the write still goes through the reference. Compare both with the
type of the same source path, even after a write has changed the version.
-/

@[expose] public section


namespace Kernel

/-- The type of the place an exchange argument names [OP-11]. A borrow
writes the place itself. A reference binding supplies its referent type
without inventing a dereference expression for the reader to type. -/
def exchangedTy {σ : StateSetting} (sp : SourceStateParams σ) (f : SourceFn) (pos : SPos) (a : Tree) : Option σ.Ty :=
  match borrowedOutright (atomExpr a) with
  | some p => sp.exprTy f pos (placeExpr p)
  | none => (operandTy sp f pos a).bind σ.referent

end Kernel

namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {rd : ActReads σ} {B : String → Option σ.Ty}
  {fuel : Nat} {name : String} {p : Tree} {acts : List (Act σ)} {q : PlaceAt}
  {st S : State σ} {o o' : Option σ.Ty}

/-- The reference read while finding a known referent determines the type
of the path used at a later write. -/
private theorem known_through_type (hl : StateLaws σ)
    (hp : placeActs rd name fuel p = some (acts, q)) (w : WF st) (formed : st.actsFormed acts = true)
    (rooted : Rooted rd B st) (typed : PlaceTyped rd B p o) (after : Keeps (st.applyAll acts) S)
    {root ref : String} (hr : q.root = some root) (ht : q.through = some ref) {u : σ.Ty}
    (dest : ((valueTy S ref).bind σ.referent).bind (pathTy σ · q.path) = some u) : o = some u := by
  cases fuel with
  | zero => cases hp
  | succ fuel =>
    unfold placeActs at hp
    split at hp
    · next x steps hk =>
      obtain ⟨r, scope, hp⟩ := Option.bind_eq_some_iff.1 hp
      dsimp only at hp
      split at hp
      · obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.1 hp
        obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.1 hp
        obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.1 hp
        cases hp
        cases hr
      · cases steps with
        | nil => cases hp; cases ht
        | cons s rest =>
          dsimp only at hp
          split at hp
          · next step =>
            obtain ⟨⟨xs, path⟩, found, hp⟩ := Option.map_eq_some_iff.1 hp
            cases hp
            cases ht
            have started : ((Act.read (name ++ " reference") r [] : Act σ).formedIn st &&
              (st.perform (.read (name ++ " reference") r [])).actsFormed xs) = true := formed
            rw [Bool.and_eq_true] at started
            obtain ⟨t, _, base, same, value⟩ := value_read hl w started.1
            cases same
            have saved : valueTy S (name ++ " reference") = some t :=
              ((keeps_acts hl (perform_wf hl w started.1) started.2).trans after).value value
            change ((valueTy S (name ++ " reference")).bind σ.referent).bind (pathTy σ · path) = some u at dest
            rw [saved, ← (rooted _ _ scope).1 _ base] at dest
            obtain ⟨v, start, last⟩ := Option.bind_eq_some_iff.1 dest
            refine typed.below x (s :: rest) true path v u hk ⟨?_, steps_as _ _ _ _ _ found⟩ start last
            show (isReferentStep s || false) = true
            rw [step]
            rfl
          · obtain ⟨_, _, hp⟩ := Option.map_eq_some_iff.1 hp
            cases hp
            cases ht
    · cases hp

/-- A path that ends in a range cannot reach a single value. A read
formed there would give a type even for this empty choice of type. -/
private theorem range_no_type {run : RunBorrow} (range : runBorrow? p = some run) :
    PlaceTyped rd B p none := by
  obtain ⟨s, o, lo, rest, d, hi, last, kids, found⟩ := run_parts range
  have tail : hasNode s.kids "range_tail" = true := by
    rw [kids]
    exact List.any_eq_true.mpr ⟨.node "range_tail" [d, hi],
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some found)), rfl⟩
  have impossible : ∀ {ss path}, StepsAs ss path → ss.getLast? = some s → False := by
    intro ss path steps end_
    have no := List.any_eq_false.mp (StepsAs.wildPath steps).2.2 s (List.mem_of_getLast? end_)
    exact no tail
  constructor
  · intro x steps held path t u shape below
    exfalso
    rw [shape] at last
    cases steps with
    | nil =>
      have eq : Tree.node "pbase" [.leaf x] = s := Option.some.inj last
      rw [← eq] at kids
      cases kids
    | cons a more =>
      have end_ : (a :: more).getLast? = some s := by simpa using last
      cases held with
      | false => exact impossible below.2 end_
      | true =>
        cases more with
        | nil =>
          have eq : a = s := Option.some.inj end_
          have ref : (isReferentStep a || false) = true := below.1
          rw [eq] at ref
          unfold isReferentStep at ref
          rw [kids] at ref
          cases ref
        | cons b bs =>
          have end' : (b :: bs).getLast? = some s := by simpa using end_
          exact impossible below.2 end'
  · intro x above sub more held path r path' ty t u shape _ _ _ _ _ steps offset
    exfalso
    rw [shape] at last
    cases more with
    | nil =>
      cases path' with
      | nil => cases offset
      | cons _ _ => exact steps
    | cons b bs => exact impossible steps ((last_after _ above sub b bs).symm.trans last)

/-- The type `t` is the one the path of a place reaches in the state: from the type of
its root, or from what the reference it goes through refers to. -/
structure PathTyped (S : State σ) (q : PlaceAt) (t : σ.Ty) : Prop where
  direct : ∀ r, q.through = none → q.root = some r → ∃ b, S.rootTyOf r = some b ∧ pathTy σ b q.path = some t
  through : ∀ ref u, q.through = some ref →
    ((valueTy S ref).bind σ.referent).bind (pathTy σ · q.path) = some u → u = t

/-- Acts that place no root leave that type as it was before them. -/
theorem PathTyped.back (hl : StateLaws σ) (ws : WF S) {later : List (Act σ)} (made : S.actsFormed later = true)
    (quiet : Rootless later) {t : σ.Ty} (h : PathTyped (S.applyAll later) q t) : PathTyped S q t where
  direct r none_ root := by
    obtain ⟨b, base, path⟩ := h.direct r none_ root
    exact ⟨b, rootTyOf_back hl ws made quiet base, path⟩
  through ref u some_ dest := by
    refine h.through ref u some_ ?_
    obtain ⟨c, start, path⟩ := Option.bind_eq_some_iff.1 dest
    obtain ⟨b, base, start⟩ := Option.bind_eq_some_iff.1 start
    rw [(keeps_acts hl ws made).value base, Option.bind_some, start, Option.bind_some]
    exact path

/-- Read the old value after the other place's offsets, if any. Every
subsequent write to this place takes a value of this same type. -/
theorem exchange_operand_type (hl : StateLaws σ)
    (hp : placeActs rd name fuel p = some (acts, q)) (w : WF st) (formed : st.actsFormed acts = true)
    (rooted : Rooted rd B st) (typed : runBorrow? p = none → PlaceTyped rd B p o) (after : Keeps (st.applyAll acts) S)
    (ws : WF S) (rs : Rooted rd B S)
    {read : Act σ} (reads : q.reading name = some read) (fr : read.formedIn S = true) :
    runBorrow? p = none ∧ (¬ PlaceTyped rd B p none) ∧ ∃ t, o = some t ∧ valueTy (S.perform read) name = some t ∧
      PathTyped S q t ∧ ∀ later, S.actsFormed later = true → Rootless later → ∀ x ver (write : Act σ),
        q.writing x ver = some write → valueTy (S.applyAll later) x = some t →
          write.WritesTyped (S.applyAll later) := by
  have reaches : ¬ PlaceTyped rd B p none := by
    intro missing
    obtain ⟨_, _, bad, _⟩ := place_below hl hp w formed rooted ws after rs (more := []) rfl
      (name' := name) (act := read) (by rw [List.append_nil]; exact reads) fr missing
    cases bad
  have plain : runBorrow? p = none := by
    cases h : runBorrow? p with
    | none => rfl
    | some run => exact absurd (range_no_type h) reaches
  have typed := typed plain
  obtain ⟨t, _, src, same, value⟩ := place_below hl hp w formed rooted ws after rs (more := []) rfl
    (name' := name) (act := read) (by rw [List.append_nil]; exact reads) fr typed
  cases same
  have reached : PathTyped S q t := by
    constructor
    · intro r through root
      simp only [PlaceAt.reading, root, Option.some.injEq] at reads
      subst read
      obtain ⟨b, _, base, path, val⟩ := value_read hl ws fr
      cases value.symm.trans val
      exact ⟨b, base, path⟩
    · intro ref u through dest
      cases root : q.root with
      | some r =>
        exact Option.some.inj ((known_through_type hl hp w formed rooted typed after root through dest).symm.trans src)
      | none =>
        simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at reads
        subst read
        obtain ⟨_, path, val⟩ := value_readThrough hl ws fr
        cases value.symm.trans val
        exact Option.some.inj (dest.symm.trans path)
  refine ⟨plain, reaches, t, src, value, reached, ?_⟩
  intro later made quiet x ver write writes saved
  have kept := keeps_acts hl ws made
  cases through : q.through with
  | none =>
    cases root : q.root with
    | none => simp [PlaceAt.writing, through, root] at writes
    | some r =>
      simp only [PlaceAt.writing, through, root, Option.map_some, Option.some.injEq] at writes
      simp only [PlaceAt.reading, root, Option.some.injEq] at reads
      subst write read
      intro u dest
      obtain ⟨_, a, hv, ht, path⟩ := versionType_spec dest
      have base := rootTyOf_back hl ws made quiet (rootTyOf_some hv ht)
      obtain ⟨_, _, base', path', val⟩ := value_read hl ws fr
      cases base.symm.trans base'
      cases path.symm.trans path'
      cases value.symm.trans val
      exact saved
  | some ref =>
    simp only [PlaceAt.writing, through, Option.some.injEq] at writes
    subst write
    intro u dest
    cases root : q.root with
    | some r =>
      have eq := known_through_type hl hp w formed rooted typed (after.trans kept) root through dest
      cases src.symm.trans eq
      exact saved
    | none =>
      simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at reads
      subst read
      obtain ⟨_, path, val⟩ := value_readThrough hl ws fr
      cases value.symm.trans val
      obtain ⟨a, start, path⟩ := Option.bind_eq_some_iff.1 path
      obtain ⟨b, base, start⟩ := Option.bind_eq_some_iff.1 start
      change ((valueTy (S.applyAll later) ref).bind σ.referent).bind (pathTy σ · q.path) = some u at dest
      rw [kept.value base, Option.bind_some, start, Option.bind_some, path] at dest
      cases dest
      exact saved


/-- Each operand is a single place with a type of its own. Both writes use
the old operand names, so they are typed where the two saved values have one
type. That of the first name is carried over the second read and the first
write. -/
theorem exchange_writes_typed (hl : StateLaws σ) {x y v z : String} {l r : Tree}
    {as bs : List (Act σ)} {left right : PlaceAt} {a b c d : Act σ}
    (lp : placeActs rd x fuel l = some (as, left)) (rp : placeActs rd y fuel r = some (bs, right))
    (ra : left.reading x = some a) (rb : right.reading y = some b)
    (wc : left.writing y v = some c) (wd : right.writing x z = some d)
    (w : WF st) (rooted : Rooted rd B st)
    (lt : runBorrow? l = none → PlaceTyped rd B l o) (rt : runBorrow? r = none → PlaceTyped rd B r o')
    (made : st.actsFormed (as ++ bs ++ [a, b, c, d]) = true) :
    let before := ((st.applyAll (as ++ bs)).perform a).perform b
    (runBorrow? l = none ∧ ¬ PlaceTyped rd B l none) ∧
      (runBorrow? r = none ∧ ¬ PlaceTyped rd B r none) ∧
      (∃ t t', valueTy before x = some t ∧ valueTy before y = some t' ∧
        PathTyped (st.applyAll (as ++ bs)) left t ∧ PathTyped (st.applyAll (as ++ bs)) right t') ∧
      (valueTy before x = valueTy before y → c.WritesTyped before ∧ d.WritesTyped (before.perform c)) := by
  obtain ⟨ab, tail⟩ := formed_append made
  obtain ⟨fa, fb⟩ := formed_append ab
  let s := st.applyAll (as ++ bs)
  have ws : WF s := applyAll_wf hl w ab
  have first : a.formedIn s = true ∧ (s.perform a).actsFormed [b, c, d] = true := Bool.and_eq_true_iff.mp tail
  have second : b.formedIn (s.perform a) = true ∧ ((s.perform a).perform b).actsFormed [c, d] = true :=
    Bool.and_eq_true_iff.mp first.2
  have third : c.formedIn ((s.perform a).perform b) = true ∧
      (((s.perform a).perform b).perform c).actsFormed [d] = true := Bool.and_eq_true_iff.mp second.2
  have noA := reading_rootless _ _ _ ra
  have noB := reading_rootless _ _ _ rb
  have noC := writing_rootless _ _ _ _ wc
  have wa := perform_wf hl ws first.1
  have wb := perform_wf hl wa second.1
  have roots : Rooted rd B s := rooted.along hl w ab (rootless_append (place_rootless lp) (place_rootless rp))
  have keep : Keeps (st.applyAll as) s := by
    unfold s
    rw [State.applyAll_append]
    exact keeps_acts hl (applyAll_wf hl w fa) fb
  obtain ⟨singleL, reachL, t, _, ax, pathL, firstWrite⟩ := exchange_operand_type hl lp w fa rooted lt keep ws roots ra first.1
  have next : Keeps ((st.applyAll as).applyAll bs) (s.perform a) := by
    rw [← State.applyAll_append]
    exact keeps_act hl ws first.1
  have one : s.actsFormed [a] = true := Bool.and_eq_true_iff.mpr ⟨first.1, rfl⟩
  obtain ⟨singleR, reachR, t', _, by_, pathR, secondWrite⟩ := exchange_operand_type hl rp (applyAll_wf hl w fa) fb
    (rooted.along hl w fa (place_rootless lp)) rt next wa (roots.along hl ws one (rootless_one noA)) rb second.1
  have bc : (s.perform a).actsFormed [b, c] = true :=
    Bool.and_eq_true_iff.mpr ⟨second.1, Bool.and_eq_true_iff.mpr ⟨third.1, rfl⟩⟩
  refine ⟨⟨singleL, reachL⟩, ⟨singleR, reachR⟩, ⟨t, t', (keeps_act hl wa second.1).value ax, by_, pathL,
    pathR.back hl ws one (rootless_one noA)⟩, fun same => ?_⟩
  cases ((keeps_act hl wa second.1).value ax).symm.trans (same.trans by_)
  exact ⟨firstWrite [a, b] (Bool.and_eq_true_iff.mpr ⟨first.1, Bool.and_eq_true_iff.mpr ⟨second.1, rfl⟩⟩)
      (rootless_cons noA (rootless_one noB)) y v c wc by_,
    secondWrite [b, c] bc (rootless_cons noB (rootless_one noC)) x z d wd
      (((keeps_act hl wa second.1).trans (keeps_act hl wb third.1)).value ax)⟩

end Kernel.DescribeProof.RootTypes

namespace Kernel.DescribeProof

open RootTypes StateProof

/-- What the source types on the walk of a row, and that the roots of a state on the
row's edge have those types. -/
theorem row_typed_source {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {fn : SourceFn}
    {acts : List (Act (R.setting src))} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (found : (R.source src).fn? f.point.fn = some fn) (edge : OnEdge R src m prior s f acts st a held)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) :
    ∃ rootTy pageTy mv B,
      MapRead (R.params src) (R.stateParams src) (R.source src) fn rootTy pageTy ∧
      WalkTypes (R.params src) (R.stateParams src) (R.source src) fn q mv rd rootTy B ∧
      Rooted rd B st ∧ written = mv.written := by
  obtain ⟨st0, _, before, after, _, transfer, rfl, _⟩ := edge
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have named : (SPt.of f.point).fn = fn.name := (eq_of_beq (by have is := List.find?_some found; exact is)).symm
  obtain ⟨wf, wanted⟩ := (coded R src accepts reads laws hf).along _ st0 _ before (acts ++ after) transfer named
    (List.append_assoc _ _ _)
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
  obtain ⟨mv, B, back, walk, rooted⟩ := row_walks reads hf listed (fun _ hm => held_at reads hf map wf wanted hm)
    (roots_typed reads hf map.toMapGiven wf wanted)
  exact ⟨rootTy, pageTy, mv, B, map, walk, rooted, back⟩

/-- Recover the typed source walk at the current state, even when a part move
has replaced one of the source operands by a held name. -/
theorem exchange_source {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {fn : SourceFn}
    {acts : List (Act (R.setting src))} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (found : (R.source src).fn? f.point.fn = some fn) (edge : OnEdge R src m prior s f acts st a held)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {e : Tree}
    (mem : (q, written e) ∈ typedExprs fn) {ck : List Tree}
    (kids : e.kids = [.node "call" ck]) :
    ∃ rootTy pageTy mv B,
      MapRead (R.params src) (R.stateParams src) (R.source src) fn rootTy pageTy ∧
      WalkTypes (R.params src) (R.stateParams src) (R.source src) fn q mv rd rootTy B ∧
      Rooted rd B st ∧ (∀ t, written t = mv.written t) ∧
      ∀ a ∈ (callArgs ck).map Prod.snd, a.prod = "atom" ∧ (q, mv.written (atomExpr a)) ∈ typedExprs fn := by
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  obtain ⟨rootTy, pageTy, mv, B, map, walk, rooted, back⟩ := row_typed_source accepts reads laws found edge listed
  refine ⟨rootTy, pageTy, mv, B, map, walk, rooted, congrFun back, ?_⟩
  rw [back] at mem
  have is : e.prod = "expr" := (written_prod walk.atoms e).symm.trans (typed_prod _ mem)
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have kids : ks = [.node "call" ck] := kids
  subst kids
  have shape : mv.written (.node "expr" [.node "call" ck]) = .node "expr" [.node "call" (ck.map mv.written)] := by
    rw [written_node (by decide) (by decide)]
    show Tree.node "expr" [mv.written (.node "call" ck)] = _
    rw [written_node (by decide) (by decide)]
  rw [shape] at mem
  intro a ha
  have there : mv.written a ∈ (callArgs (ck.map mv.written)).map Prod.snd := by
    obtain ⟨⟨label, arg⟩, present, rfl⟩ := List.mem_map.mp ha
    rw [args_back walk.atoms]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨(label, arg), present, rfl⟩, rfl⟩
  obtain ⟨atom, typed⟩ := operands_typed reads hf mem (mv.written a) there
  exact ⟨(written_prod walk.atoms a).symm.trans atom, by rw [written_expr]; exact typed⟩

end Kernel.DescribeProof

namespace Kernel.DescribeProof.RootTypes

/-- For a reference argument the source types the binding. The exchange
acts add a dereference to that binding, with no further selections. -/
theorem exchange_reference {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
    {rootTy B : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
    (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) (walk : WalkTypes prm sp src f q m rd rootTy B)
    (x : Tok) (mem : (q, atomExpr (m.written (.node "atom" [.node "place" [.node "pbase" [.leaf x]]]))) ∈
      typedExprs f) :
    PlaceTyped rd B (.node "place" [.node "pbase" [.leaf x], .node "psuffix" [wordLeaf "^"]])
      (exchangedTy sp f q (m.written (.node "atom" [.node "place" [.node "pbase" [.leaf x]]]))) := by
  let p := Tree.node "place" [.node "pbase" [.leaf x]]
  have plain : rd.measure p = none := by rw [walk.measure]; rfl
  have base := (atom_typed reads laws hf map walk mem).place p rfl plain
  constructor
  · intro y steps held path t u kids below start last
    have equal : x = y := by
      have first := (List.cons.inj kids).1
      cases first
      rfl
    subst y
    have rest : [.node "psuffix" [wordLeaf "^"]] = steps := (List.cons.inj kids).2
    subst steps
    obtain ⟨first, tail⟩ := below
    have first : true = held := first
    subst held
    cases path with
    | cons _ _ => exact False.elim tail
    | nil =>
      have last : some t = some u := last
      obtain ⟨v, found, target⟩ := Option.bind_eq_some_iff.1 (show (B x.text).bind σ.referent = some t from start)
      have val := base.below x [] false [] v v rfl ⟨rfl, trivial⟩ found rfl
      rw [walk.exprs, written_expr] at val
      have bare : borrowedOutright (atomExpr (m.written (.node "atom" [p]))) = none := by
        unfold p
        rw [written_single, written_one (p := "place") _ (by decide) (by decide)]
        rfl
      change exchangedTy sp f q (m.written (.node "atom" [p])) = some u
      unfold exchangedTy operandTy
      rw [bare]
      exact (congrArg (fun o => Option.bind o σ.referent) val).trans (target.trans last)
  · intro _ above s rest _ _ _ _ _ _ _ kids _ range
    have shape : [.node "psuffix" [wordLeaf "^"]] = above ++ s :: rest := (List.cons.inj kids).2
    cases above with
    | nil =>
      have same : Tree.node "psuffix" [wordLeaf "^"] = s := (List.cons.inj shape).1
      subst s
      cases range
    | cons _ more =>
      have impossible : [] = more ++ s :: rest := (List.cons.inj shape).2
      cases more <;> cases impossible

/-- A direct borrow uses the source type of the place itself. Transport
the source path back through held subscript atoms, including a selection
from a run. The base of a written place is never a held name. -/
theorem exchange_direct {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
    {rootTy B : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
    (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) (walk : WalkTypes prm sp src f q m rd rootTy B)
    {o p : Tree} (mem : (q, m.written (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))) ∈ typedExprs f)
    (plain : runBorrow? p = none) {result : Option σ.Ty}
    (ordinary : measured? prm src p = none →
      result = exchangedTy sp f q (m.written (.node "atom" [.node "borrow_expr" [o, p]]))) :
    PlaceTyped rd B p result := by
  obtain ⟨is, back⟩ := borrow_back reads hf walk.atoms mem
  obtain ⟨none_, typed⟩ := back plain
  have inner : m.written (.node "borrow_expr" [o, p]) = .node "borrow_expr" [m.written o, m.written p] :=
    written_node (by decide) (by decide)
  have direct : borrowedOutright (atomExpr (m.written (.node "atom" [.node "borrow_expr" [o, p]]))) =
      some (m.written p) := by
    rw [written_single, inner]
    change (if (runBorrow? (m.written p)).isSome then none else some (m.written p)) = _
    rw [none_]
    rfl
  unfold exchangedTy at ordinary
  rw [direct] at ordinary
  have place : (q, placeExpr (m.written p)) ∈ typedExprs f := by
    change (q, m.written (atomExpr (.node "atom" [p]))) ∈ typedExprs f at typed
    rw [written_expr, written_single] at typed
    exact typed
  have fit : Each Fit (m.written p) :=
    ((typed_fit reads hf _ place).kid (k := .node "atom" [m.written p]) List.mem_cons_self).kid List.mem_cons_self
  have walks : WalkReads prm sp src f q noMove (scopeReads prm sp src f q) := scope_walks
  have srcTy : PlaceTyped (scopeReads prm sp src f q) (nameTy sp f q noMove rootTy) (m.written p) result := by
    cases measured : measured? prm src p with
    | none =>
      rw [ordinary measured]
      exact written_place reads laws hf map walks.types (written_none rfl) rfl
        ((written_prod walk.atoms p).trans is) place
    | some pair =>
      obtain ⟨b, how⟩ := pair
      obtain ⟨_, hit⟩ := measured_same (m := m) measured
      exact measured_place reads laws hf map place (by rw [hit]; rfl)
        (fun _ => nameTy_scope (m := noMove) rfl) (fun _ => rfl) (fun _ => rfl) result
  constructor
  · intro x steps held path t u hk below start last
    obtain ⟨_, suffixes, shape, word⟩ := place_shape walk.atoms fit hk
    rw [walk.free _ (not_held walk.atoms word)] at start
    refine srcTy.below x (steps.map m.written) held path t u (by rw [shape] <;> rfl)
      (below.written walk.atoms suffixes) ?_ last
    rw [nameTy_scope (m := noMove) (x := x.text) rfl]
    exact start
  · intro x above s rest held path run path' ty t u hk no range reach named forms steps offset borrow refers last
    obtain ⟨_, suffixes, shape, word⟩ := place_shape walk.atoms fit hk
    rw [walk.scope (not_held walk.atoms word)] at named
    have front : ∀ a ∈ above, a.prod = "psuffix" := fun a ha => suffixes a (List.mem_append_left _ ha)
    have sub := suffixes s (List.mem_append_right _ List.mem_cons_self)
    have tail : ∀ a ∈ rest, a.prod = "psuffix" := fun a ha =>
      suffixes a (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
    rw [is] at forms borrow
    obtain ⟨run', forms'⟩ := run_written (q' := "place") walk.atoms sub forms
    have prod := (written_prod walk.atoms p).trans is
    refine srcTy.run x (above.map m.written) (m.written s) (rest.map m.written) held path run' path' ty t u
      (by rw [shape, List.map_append] <;> rfl) ?_ ((range_written walk.atoms sub).trans range)
      (reach.written walk.atoms front) named (by rw [prod]; exact forms') (StepsAs.written walk.atoms tail steps)
      offset ?_ refers last
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
      exact (range_written walk.atoms (front z hz)).trans (no z hz)
    · have formed : m.written (.node "place" (.node "pbase" [.leaf x] :: (above ++ [s]))) =
          .node "place" (.node "pbase" [.leaf x] :: (above.map m.written ++ [m.written s])) := by
        rw [written_node (p := "place") (by decide) (by decide), List.map_cons, written_base, List.map_append] <;> rfl
      rw [walk.exprs, written_borrow, formed] at borrow
      rw [prod]
      exact borrow

/-- A successful operand refers either to a borrowed place or to the
referent of a binding. A range value itself cannot be exchanged. -/
theorem exchange_place_type {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
    {rootTy B : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
    (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) (walk : WalkTypes prm sp src f q m rd rootTy B)
    {a p : Tree} (typed : a.prod = "atom" ∧ (q, m.written (atomExpr a)) ∈ typedExprs f)
    (refers : referredPlace? a = some p) (plain : runBorrow? p = none)
    {fuel : Nat} {name : String} {acts : List (Act σ)} {z : PlaceAt}
    (made : placeActs rd name fuel p = some (acts, z)) :
    PlaceTyped rd B p (exchangedTy sp f q (m.written a)) := by
  obtain ⟨atom, mem⟩ := typed
  obtain ⟨ks, rfl⟩ := node_of atom (by decide)
  unfold referredPlace? at refers
  split at refers
  · next o t hk =>
    have shape : ks = [.node "borrow_expr" [o, t]] := hk
    subst ks
    cases refers
    exact exchange_direct reads laws hf map walk mem plain (fun _ => rfl)
  · next b hk =>
    have shape : ks = [.node "place" [b]] := hk
    subst ks
    cases refers
    cases fuel with
    | zero => unfold placeActs at made; cases made
    | succ fuel =>
      unfold placeActs at made
      split at made
      · next x steps kids =>
        have base : b = .node "pbase" [.leaf x] := (List.cons.inj kids).1
        subst b
        rw [written_expr] at mem
        exact exchange_reference reads laws hf map walk x mem
      · cases made
  · cases refers

end Kernel.DescribeProof.RootTypes

namespace Kernel.DescribeProof

open RootTypes StateProof StateProof.Extend

/-- Formation of an edge gives each operand a single place, and gives the two
writes their types where the two saved values have one type, with the first
write included in the second state. -/
theorem exchange_writes_on_edge {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {fn : SourceFn}
    {as bs : List (Act (R.setting src))} {i j c d : Act (R.setting src)} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (found : (R.source src).fn? f.point.fn = some fn) (edge : OnEdge R src m prior s f (as ++ bs ++ [i, j, c, d]) st a held)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {e : Tree}
    (mem : (q, written e) ∈ typedExprs fn) {ck : List Tree}
    (kids : e.kids = [.node "call" ck])
    {n k : Option String} {l r : Tree} (args : callArgs ck = [(n, l), (k, r)])
    {depth : Nat} {p t : Tree} (left : referredPlace? l = some p) (right : referredPlace? r = some t)
    {x y v z : String} {u w : PlaceAt}
    (first : placeActs rd x depth p = some (as, u)) (second : placeActs rd y depth t = some (bs, w))
    (ri : u.reading x = some i) (rj : w.reading y = some j)
    (wc : u.writing y v = some c) (wd : w.writing x z = some d) :
    let before := ((st.applyAll (as ++ bs)).perform i).perform j
    (runBorrow? p = none ∧ ∀ o, l = .node "atom" [.node "borrow_expr" [o, p]] →
      measured? (R.params src) (R.source src) p = none) ∧
    (runBorrow? t = none ∧ ∀ o, r = .node "atom" [.node "borrow_expr" [o, t]] →
      measured? (R.params src) (R.source src) t = none) ∧
    (∃ t t', valueTy before x = some t ∧ valueTy before y = some t' ∧
      PathTyped (st.applyAll (as ++ bs)) u t ∧ PathTyped (st.applyAll (as ++ bs)) w t') ∧
    (valueTy before x = valueTy before y → c.WritesTyped before ∧ d.WritesTyped (before.perform c)) := by
  obtain ⟨_, _, _, _, map, walk, rooted, _, typed⟩ :=
    exchange_source accepts reads laws found edge listed mem kids
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  rw [args] at typed
  have lt := fun lp => exchange_place_type reads laws hf map walk (typed l List.mem_cons_self) left lp first
  have rt := fun rp => exchange_place_type reads laws hf map walk (typed r (List.mem_cons_of_mem _ List.mem_cons_self))
    right rp second
  obtain ⟨wf, made⟩ := edge.formed accepts reads laws
  obtain ⟨⟨lp, lh⟩, ⟨rp, rh⟩, reached, writes⟩ :=
    exchange_writes_typed laws first second ri rj wc wd (wellFormed_iff.1 wf) rooted lt rt made
  refine ⟨⟨lp, ?_⟩, ⟨rp, ?_⟩, reached, writes⟩
  · intro o eq
    have mem := (typed l List.mem_cons_self).2
    rw [eq] at mem
    apply Classical.byContradiction
    intro bad
    exact lh (exchange_direct reads laws hf map walk mem lp (fun h => (bad h).elim))
  · intro o eq
    have mem := (typed r (List.mem_cons_of_mem _ List.mem_cons_self)).2
    rw [eq] at mem
    apply Classical.byContradiction
    intro bad
    exact rh (exchange_direct reads laws hf map walk mem rp (fun h => (bad h).elim))

theorem exchange_result_type {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {fn : SourceFn}
    {acts : List (Act (R.setting src))} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (found : (R.source src).fn? f.point.fn = some fn) (edge : OnEdge R src m prior s f acts st a held)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {e : Tree}
    (mem : (q, written e) ∈ typedExprs fn) {ck : List Tree}
    (kids : e.kids = [.node "call" ck]) (swap : resolveCall (R.params src) (R.source src) (.node "call" ck) = .exchange)
    {ty : (R.setting src).Ty} (lit : rd.litTy .unit = some ty) :
    rd.exprTy e = some ty ∧ (R.setting src).typed .unit ty = true := by
  obtain ⟨_, _, _, _, map, walk, _, back, _⟩ :=
    exchange_source accepts reads laws found edge listed mem kids
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  rw [back] at mem
  have typed := expr_typed reads laws hf map walk mem
  refine ⟨(typed.exchange ck kids swap).trans lit, reads.types.unit ty ?_⟩
  rw [← walk.lits]
  exact lit

end Kernel.DescribeProof
