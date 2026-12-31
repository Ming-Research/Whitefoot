module

public import Whitefoot.DescribeProof.ClauseReads.RootsLive
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# A counted loop is entered with its binder at the lower endpoint (part L8, #2020)

The edge that enters a counted loop evaluates both endpoints, captures them and
gives the binder the lower one (`RootTypes.Binds`). So the capture and the
binder have versions of one value in the state of the edge's end
(`Binds.together`), and where that state covers an arrival, the store holds one
content at both (`binder_enters`). No act of the edge is looked at but the
binding of the three.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.Headers

open StateProof StateProof.HeaderBinder _root_.Kernel.DescribeProof.Formed
open RootTypes (Binds leaving applyAll_append formed_append binder_name in_word Word binder_bound headerInfo_counts
  headerPart_shape part_placed chainOf_none)

variable {σ : StateSetting}

/-! ## The state after the binder is given its value -/

/-- What a binding's coming to exist leaves of a state. -/
theorem declare_leaves {st : State σ} {x root v ver : String} (new : st.has ver = false)
    (val : st.isVal (st.canon v) = true) : ∃ ty, (st.declare x root v ver).names = (x, root) :: st.names ∧
      (st.declare x root v ver).aliases = st.aliases ∧
      (st.declare x root v ver).roots = (root, ver) :: st.roots.filter (·.1 != root) ∧
      (st.declare x root v ver).nodes = ⟨ver, .ver (.value (st.canon v)), ty⟩ :: st.nodes := by
  obtain ⟨ty, typed⟩ := tyOf_of_has (has_of_isVal val)
  refine ⟨ty, ?_⟩
  rw [ExitProof.declare_eq st x root v ver typed]
  unfold State.addNode
  rw [new]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A name of a root a filter keeps reads that root still. -/
theorem lookup_kept {y r gone : String} (stays : r ≠ gone) : ∀ {l : List (String × String)}, l.lookup y = some r →
    (l.filter (·.2 != gone)).lookup y = some r
  | [], h => by cases h
  | (k, q) :: l, h => by
    rw [List.lookup_cons] at h
    by_cases key : (y == k) = true
    · rw [key] at h
      cases h
      have keep : (r != gone) = true := bne_iff_ne.2 stays
      rw [List.filter_cons, ite_eq_left keep, List.lookup_cons, key]
    · have key : (y == k) = false := by simpa using key
      rw [key] at h
      have rest := lookup_kept stays h
      rw [List.filter_cons]
      split
      · rw [List.lookup_cons, key]
        exact rest
      · exact rest

/-- What the leaving of other roots keeps: the nodes, and a name of a root that
stays, with the root's version. -/
theorem leaving_keeps : ∀ (gone : List String) (st : State σ),
    (st.applyAll (leaving gone)).nodes = st.nodes ∧
      ∀ r, r ∉ gone → (st.applyAll (leaving gone)).rootVer r = st.rootVer r ∧
        ∀ y, st.names.lookup y = some r → (st.applyAll (leaving gone)).names.lookup y = some r
  | [], _ => ⟨rfl, fun _ _ => ⟨rfl, fun _ h => h⟩⟩
  | g :: gone, st => by
    have step : st.applyAll (leaving (g :: gone)) = (st.leave g).applyAll (leaving gone) := rfl
    rw [step]
    obtain ⟨nodes, stays⟩ := leaving_keeps gone (st.leave g)
    refine ⟨nodes, fun r off => ?_⟩
    have ne : r ≠ g := fun e => off (e ▸ List.mem_cons_self)
    have off : r ∉ gone := fun h => off (List.mem_cons_of_mem _ h)
    obtain ⟨root, names⟩ := stays r off
    exact ⟨root.trans (lookup_filter_ne g r ne st.roots), fun y h => names y (lookup_kept ne h)⟩

/-- Once a counted loop's own edge has made its acts, the capture of the lower
endpoint and the binder have versions of one value, and the capture of the upper
one has its version too. -/
theorem Binds.together {st : State σ} {x : String} {q : SPos} {e : SymEdge σ} (word : Word x)
    (h : Binds x (binderName x (q ++ [0])) q e) (formed : st.actsFormed e.acts = true) :
    ∃ l v1 v3 t1 t3, (st.applyAll e.acts).names.lookup "#lower" = some (hiddenName "lower" q) ∧
      (st.applyAll e.acts).rootVer (hiddenName "lower" q) = some v1 ∧
      (st.applyAll e.acts).names.lookup x = some (binderName x (q ++ [0])) ∧
      (st.applyAll e.acts).rootVer (binderName x (q ++ [0])) = some v3 ∧
      (⟨v1, .ver (.value l), t1⟩ : SNode σ) ∈ (st.applyAll e.acts).nodes ∧
      (⟨v3, .ver (.value l), t3⟩ : SNode σ) ∈ (st.applyAll e.acts).nodes ∧
      (st.applyAll e.acts).names.lookup "#upper" = some (hiddenName "upper" q) ∧
      ((st.applyAll e.acts).rootVer (hiddenName "upper" q)).isSome = true := by
  obtain ⟨_, _, pre, l, u, v1, v2, ver, rest, acts, stays, lower, higher⟩ := h
  rw [acts] at formed ⊢
  rw [applyAll_append, applyAll_append]
  have three := (formed_append (formed_append formed).1).2
  generalize st.applyAll pre = s0 at three ⊢
  -- The three bindings.
  have hash : ∀ {y : String}, y.toList.head? = some '#' → x ≠ y := fun head same => word.1 (same ▸ head)
  have xLower : x ≠ "#lower" := hash (by decide)
  have rootLower : binderName x (q ++ [0]) ≠ hiddenName "lower" q := fun same =>
    hash (y := "#" ++ "lower") (by decide) (binder_name same)
  have xUpper : x ≠ "#upper" := hash (by decide)
  have rootUpper : binderName x (q ++ [0]) ≠ hiddenName "upper" q := fun same =>
    hash (y := "#" ++ "upper") (by decide) (binder_name same)
  have upperLower : hiddenName "upper" q ≠ hiddenName "lower" q := fun same =>
    absurd (binder_name same) (by decide)
  simp only [State.actsFormed, Bool.and_eq_true, Act.formedIn, State.perform] at three
  obtain ⟨⟨⟨f1, _⟩, w1⟩, ⟨⟨f2, _⟩, w2⟩, ⟨⟨f3, _⟩, w3⟩, _⟩ := three
  obtain ⟨t1, names1, aliases1, roots1, nodes1⟩ :=
    declare_leaves (x := "#lower") (root := hiddenName "lower" q) (Extend.fresh_name f1).new w1
  obtain ⟨t2, names2, aliases2, roots2, nodes2⟩ :=
    declare_leaves (x := "#upper") (root := hiddenName "upper" q) (Extend.fresh_name f2).new w2
  obtain ⟨t3, names3, aliases3, roots3, nodes3⟩ :=
    declare_leaves (x := x) (root := binderName x (q ++ [0])) (Extend.fresh_name f3).new w3
  have three : s0.applyAll [.declare "#lower" (hiddenName "lower" q) l v1,
      .declare "#upper" (hiddenName "upper" q) u v2, .declare x (binderName x (q ++ [0])) l ver] =
      ((s0.declare "#lower" (hiddenName "lower" q) l v1).declare "#upper" (hiddenName "upper" q) u v2).declare
        x (binderName x (q ++ [0])) l ver := rfl
  rw [three]
  generalize s0.declare "#lower" (hiddenName "lower" q) l v1 = s1 at *
  generalize s1.declare "#upper" (hiddenName "upper" q) u v2 = s2 at *
  generalize s2.declare x (binderName x (q ++ [0])) l ver = s3 at *
  have canon : s2.canon l = s0.canon l := by
    unfold State.canon
    rw [aliases2, aliases1]
  obtain ⟨nodes, stay⟩ := leaving_keeps rest s3
  obtain ⟨rootL, nameL⟩ := stay _ lower
  obtain ⟨rootX, nameX⟩ := stay _ stays
  obtain ⟨rootU, nameU⟩ := stay _ higher
  refine ⟨s0.canon l, v1, ver, t1, t3, nameL _ ?_, rootL.trans ?_, nameX _ ?_, rootX.trans ?_, ?_, ?_, nameU _ ?_, ?_⟩
  · rw [names3, names2, names1, List.lookup_cons, beq_false_of_ne (Ne.symm xLower), List.lookup_cons,
      show ("#lower" == "#upper") = false by decide, List.lookup_cons, beq_self_eq_true]
  · unfold State.rootVer
    rw [roots3, List.lookup_cons, beq_false_of_ne (Ne.symm rootLower)]
    refine (lookup_filter_ne _ _ (Ne.symm rootLower) s2.roots).trans ?_
    rw [roots2, List.lookup_cons, beq_false_of_ne (Ne.symm upperLower)]
    refine (lookup_filter_ne _ _ (Ne.symm upperLower) s1.roots).trans ?_
    rw [roots1, List.lookup_cons, beq_self_eq_true]
  · rw [names3, List.lookup_cons, beq_self_eq_true]
  · unfold State.rootVer
    rw [roots3, List.lookup_cons, beq_self_eq_true]
  · rw [nodes, nodes3, nodes2, nodes1]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [nodes, nodes3, canon]
    exact List.mem_cons_self
  · rw [names3, names2, List.lookup_cons, beq_false_of_ne (Ne.symm xUpper), List.lookup_cons, beq_self_eq_true]
  · have there : s3.rootVer (hiddenName "upper" q) = some v2 := by
      unfold State.rootVer
      rw [roots3, List.lookup_cons, beq_false_of_ne (Ne.symm rootUpper)]
      refine (lookup_filter_ne _ _ (Ne.symm rootUpper) s2.roots).trans ?_
      rw [roots2, List.lookup_cons, beq_self_eq_true]
    rw [rootU, there]
    rfl

/-! ## The arrival at the header -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The edge that enters a counted loop is its loop statement's own, which binds
the loop's binder. -/
theorem header_binds (reads : R.Reads src) (accepts : R.Accepts src) (laws : StateLaws (R.setting src)) {q p : SPt}
    {acts : List (Act (R.setting src))} {i : HeaderInfo}
    (into : SymCode.into (R.symbolic src) q = .header p acts i) {b : Counted} (counted : i.counted = some b) :
    ∃ x e, Word x ∧ b.root = binderName x (q.pos ++ [0]) ∧ b.lower = "#lower" ∧ p = SPt.of e.src ∧ acts = e.acts ∧
      Binds x (binderName x (q.pos ++ [0])) q.pos e := by
  obtain ⟨g, hg, _, mem⟩ := RootsLive.in_function reads into fun eq => by cases eq
  obtain ⟨settled, sig, entry, counts, _, table, _⟩ := part_placed R src accepts reads laws hg
  rw [table] at mem
  obtain ⟨q', part, _, found, rfl, rfl, rfl, rfl⟩ := header_part entry mem
  obtain ⟨e0, _, _, _, info, shape0, _, _, own⟩ := headerPart_whole found
  obtain ⟨e, he, enters, headed, _, o, opened, shape, _⟩ := headerPart_shape _ _ _ _ _ found
  have same := (List.cons.inj (shape0.symm.trans shape : (_ :: _ : List _) = _ :: _)).1
  simp only [Prod.mk.injEq, Into.header.injEq] at same
  obtain ⟨_, at_, made, is⟩ := same
  rw [own] at counted ⊢
  dsimp only at counted ⊢
  rw [at_, made]
  rw [is] at counted
  obtain ⟨s0, x, hs, kind, one, root, lower, _⟩ := headerInfo_counts counts opened b counted
  unfold entersOwn at enters
  rw [Bool.and_eq_true] at enters
  have here : e.src.pos = q' := eq_of_beq enters.1
  have zero : e.src.phase = 0 := eq_of_beq enters.2
  subst here
  have binds := binder_bound reads hg hs kind one zero (edge_at _ _ _ g (live_edge he).1).1
    (fun none_ => by rw [none_] at headed; cases headed)
  have word : Word x := by
    refine in_word (k := 0) reads hg hs x ?_
    have bare := RootTypes.stmt_same (RootTypes.stmt_bare_at reads hg hs)
    have binds0 : bindsIn s0 0 = bindsIn s0.stmt 0 := by
      unfold bindsIn
      rw [bare]
    rw [binds0, one]
    exact List.mem_cons_self
  have last : (chainOf g ((R.stateParams src).localInvariant g) e).2.2.1 = (SPt.of e.src, e.acts) := by
    rw [chainOf_none g _ e binds.1, binds.2.1]
    rfl
  exact ⟨x, e, word, root, lower, by rw [last], by rw [last], binds⟩

/-- On entering a counted loop its binder holds what its lower endpoint does. -/
theorem binder_enters (covered : StepStaysCovered) {w : Witness R} {permits : HostPermits}
    (h : StaticPremises w permits src env start received) {q p : SPt} {acts : List (Act (R.setting src))} {i : HeaderInfo}
    {st : State (R.setting src)} {a a' : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (into : SymCode.into (R.symbolic src) q = .header p acts i) (state : R.stateAt src p = some st)
    (run : R.Run src p a inputs) (taken : ActsTaken (R.setting src) st acts a a' inputs out) :
    BinderHolds (R.setting src) i (st.applyAll acts) a' false := by
  intro b hb
  have hb : i.counted = some b := hb
  obtain ⟨x, e, word, root, lower, rfl, rfl, binds⟩ := header_binds h.reads h.accepts h.laws into hb
  have formed : st.actsFormed e.acts = true := by
    have mem := RootsLive.into_listed h.reads into fun eq => by cases eq
    have formed := (acceptedCodeFormed R src h.accepts h.reads).2 q (RootsLive.listed_order h.accepts h.reads mem)
    unfold SymCode.formedAt at formed
    dsimp only at formed
    rw [into, Bool.and_eq_true] at formed
    have here := formed.2
    have state' : stateAt (R.symbolic src) (R.derives src) (SPt.of e.src) = some st := state
    simp only [Into.formedIn, state', Option.map_some, Option.getD_some, Bool.and_eq_true] at here
    exact here.1.1.1
  obtain ⟨l, v1, v3, t1, t3, nameL, rootL, nameX, rootX, nodeL, nodeX, _⟩ := Binds.together word binds formed
  have listed : (SPt.of e.src, some st, e.acts ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    have listed := listed_transfer (R.symbolic src) (R.derives src) (p := SPt.of e.src) (acts := e.acts)
      (.inl ⟨_, RootsLive.into_listed h.reads into (fun eq => by cases eq), List.mem_singleton.2 rfl⟩)
    rw [show (statesOf (R.symbolic src) (R.derives src)).lookup (SPt.of e.src) = some st from state] at listed
    rw [List.append_nil]
    exact listed
  obtain ⟨wf, _, v, _, covers⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound listed state run taken
  obtain ⟨pl, placeL, storeL, _⟩ := plain_agrees covers (formal?_of_name nameL) rootL
  obtain ⟨px, placeX, storeX, _⟩ := plain_agrees covers (formal?_of_name nameX) rootX
  refine ⟨px, pl, by rw [root]; exact placeX, ?_, ?_⟩
  · show ((st.applyAll e.acts).names.lookup b.lower).bind a'.place = some pl
    rw [lower, nameL]
    exact placeL
  · exact storeX.trans ((Growing.node_content wf v nodeX).trans
      ((Growing.node_content wf v nodeL).symm.trans storeL.symm))

end DescribeProof.Headers
end Kernel
