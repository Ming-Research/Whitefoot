import Whitefoot.DescribeProof.Expressions.Exchange

/-!
# The type of a saved operand at the opposite write [OP-11]

A parameter's referent has a root of its own. A read can use that root,
but the write still goes through the reference. Compare both with the
type of the same source path, even after a write has changed the version.
-/

namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {rd : ActReads σ} {B : String → Option σ.Ty}
  {fuel : Nat} {name : String} {p : Tree} {acts : List (Act σ)} {q : PlaceAt}
  {st S : State σ} {o : Option σ.Ty}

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

/-- Read the old value after the other place's offsets, if any. Every
subsequent write to this place takes a value of this same type. -/
theorem exchange_operand_type (hl : StateLaws σ)
    (hp : placeActs rd name fuel p = some (acts, q)) (w : WF st) (formed : st.actsFormed acts = true)
    (rooted : Rooted rd B st) (typed : PlaceTyped rd B p o) (after : Keeps (st.applyAll acts) S)
    (ws : WF S) (rs : Rooted rd B S)
    {read : Act σ} (reads : q.reading name = some read) (fr : read.formedIn S = true) :
    ∃ t, o = some t ∧ valueTy (S.perform read) name = some t ∧
      ∀ later, S.actsFormed later = true → Rootless later → ∀ x ver (write : Act σ),
        q.writing x ver = some write → valueTy (S.applyAll later) x = some t →
          write.WritesTyped (S.applyAll later) := by
  obtain ⟨t, _, src, same, value⟩ := place_below hl hp w formed rooted ws after rs (more := []) rfl
    (name' := name) (act := read) (by rw [List.append_nil]; exact reads) fr typed
  cases same
  refine ⟨t, src, value, ?_⟩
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


/-- Both writes use the old operand names. In particular the type of the
first name is carried over the second read and the first write. -/
theorem exchange_writes_typed (hl : StateLaws σ) {x y v z : String} {l r : Tree}
    {as bs : List (Act σ)} {left right : PlaceAt} {a b c d : Act σ}
    (lp : placeActs rd x fuel l = some (as, left)) (rp : placeActs rd y fuel r = some (bs, right))
    (ra : left.reading x = some a) (rb : right.reading y = some b)
    (wc : left.writing y v = some c) (wd : right.writing x z = some d)
    (w : WF st) (rooted : Rooted rd B st)
    (lt : PlaceTyped rd B l o) (rt : PlaceTyped rd B r o)
    (made : st.actsFormed (as ++ bs ++ [a, b, c, d]) = true) :
    let before := ((st.applyAll (as ++ bs)).perform a).perform b
    c.WritesTyped before ∧ d.WritesTyped (before.perform c) := by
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
  obtain ⟨t, leftTy, ax, firstWrite⟩ := exchange_operand_type hl lp w fa rooted lt keep ws roots ra first.1
  have next : Keeps ((st.applyAll as).applyAll bs) (s.perform a) := by
    rw [← State.applyAll_append]
    exact keeps_act hl ws first.1
  have one : s.actsFormed [a] = true := Bool.and_eq_true_iff.mpr ⟨first.1, rfl⟩
  obtain ⟨_, rightTy, by_, secondWrite⟩ := exchange_operand_type hl rp (applyAll_wf hl w fa) fb
    (rooted.along hl w fa (place_rootless lp)) rt next wa (roots.along hl ws one (rootless_one noA)) rb second.1
  cases leftTy.symm.trans rightTy
  have bc : (s.perform a).actsFormed [b, c] = true :=
    Bool.and_eq_true_iff.mpr ⟨second.1, Bool.and_eq_true_iff.mpr ⟨third.1, rfl⟩⟩
  exact ⟨firstWrite [a, b] (Bool.and_eq_true_iff.mpr ⟨first.1, Bool.and_eq_true_iff.mpr ⟨second.1, rfl⟩⟩)
      (rootless_cons noA (rootless_one noB)) y v c wc by_,
    secondWrite [b, c] bc (rootless_cons noB (rootless_one noC)) x z d wd
      (((keeps_act hl wa second.1).trans (keeps_act hl wb third.1)).value ax)⟩

end Kernel.DescribeProof.RootTypes

namespace Kernel.DescribeProof

open RootTypes StateProof

/-- Recover the source equation at the current state, even when a part move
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
    (kids : e.kids = [.node "call" ck]) (swap : resolveCall (R.params src) (R.source src) (.node "call" ck) = .exchange)
    {n k : Option String} {l r : Tree} (args : callArgs ck = [(n, l), (k, r)]) :
    ∃ rootTy pageTy mv B,
      MapRead (R.params src) (R.stateParams src) (R.source src) fn rootTy pageTy ∧
      WalkTypes (R.params src) (R.stateParams src) (R.source src) fn q mv rd rootTy B ∧
      Rooted rd B st ∧ (∀ t, written t = mv.written t) ∧
      exchangedTy (R.stateParams src) fn q (mv.written l) = exchangedTy (R.stateParams src) fn q (mv.written r) := by
  obtain ⟨st0, _, before, after, _, transfer, rfl, _⟩ := edge
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have named : (SPt.of f.point).fn = fn.name := (eq_of_beq (by have is := List.find?_some found; exact is)).symm
  obtain ⟨wf, wanted⟩ := (coded R src accepts reads laws hf).along _ st0 _ before (acts ++ after) transfer named
    (List.append_assoc _ _ _)
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
  obtain ⟨mv, B, back, walk, rooted⟩ := row_typing reads hf listed (fun _ hm => held_at reads hf map wf wanted hm)
    (roots_typed reads hf map.toMapGiven wf wanted)
  refine ⟨rootTy, pageTy, mv, B, map, walk, rooted, back, ?_⟩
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
  have writtenArgs : callArgs (ck.map mv.written) = [(n, mv.written l), (k, mv.written r)] := by
    rw [args_back walk.atoms, args]
    rfl
  exact reads.types.exchange hf mem rfl ((resolve_written walk.atoms ck).trans swap) writtenArgs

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

end Kernel.DescribeProof.RootTypes
