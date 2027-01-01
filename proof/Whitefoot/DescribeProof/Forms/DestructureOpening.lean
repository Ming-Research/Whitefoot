module

public import Whitefoot.DescribeProof.Forms.Destructured
public import Whitefoot.DescribeProof.Forms.PlaceNamed
public import Whitefoot.DescribeProof.Forms.ScrutineeRead
public import Whitefoot.DescribeProof.Forms.Plain

/-!
# The row of a statement that takes a place apart (part L8, #2122)

`Here.opening_destructure` gives `destructure_takes` what the grammar and the
reading say of a `let` that binds the fields of a place: it writes one list of
fields (`one_list`), names its type the same with any fuel (`named_path`), and the
place has the type its fields are read of. A place it moves is a binding in scope,
which is no parameter's referent (`direct_root`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes DeliveryProof

/-! ## The statement's trees -/

theorem path_production : ∀ p ∈ grammar, p.name = "type_path" → refsE p.rhs = [] := by decide +kernel

/-- The written path of a type is of words alone, so it reads the same with any
fuel that reaches them. -/
theorem path_fuel {tl : List Tree} (h : RootTypes.Derived (.node "type_path" tl)) (a b : Nat) :
    calleePath (a + 2) (.node "type_path" tl) = calleePath (b + 2) (.node "type_path" tl) := by
  obtain ⟨pr, hp, shape⟩ := h
  have hm := production_mem hp
  have each : ∀ k ∈ tl, calleePath (a + 1) k = calleePath (b + 1) k := fun k mem => by
    cases k with
    | leaf t => rfl
    | node q ks =>
      have named := kid_ref shape mem
      rw [path_production pr hm.1 hm.2] at named
      cases named
  have step : ∀ n, calleePath (n + 2) (.node "type_path" tl) = (tl.map (calleePath (n + 1))).flatten := fun n => by
    rw [calleePath, ite_eq_right (show ¬("type_path" == "targs") = true by decide)] <;> rfl
  rw [step, step, List.map_congr_left each]

/-- A destructuring's row names the type the reading resolves. -/
theorem named_path {s p : Tree} (R : RootTypes.Root s) (is : s.prod = "let_stmt") (mem : p ∈ s.kids) (place : p.prod = "place")
    {fuel : Nat} (enough : 2 ≤ fuel) : namedType fuel s.kids = destructuredPath s := by
  obtain ⟨k, first, rest, rfl, ⟨t, rfl, _⟩ | ⟨tl, rfl⟩⟩ := let_apart R is mem place
  · rfl
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' enough
    exact path_fuel (R.derived.kid (k := .node "type_path" tl) (by simp [Tree.kids])).self n
      ((Tree.node "type_path" tl).tokens.length * 4 + 6)

/-- A `let` writes at most one list of fields, whose nodes are the fields. -/
theorem one_list {s : Tree} (R : RootTypes.Root s) (is : s.prod = "let_stmt") : OneList s.kids := by
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have few := few_kids (S := binderLists) (by decide) let_lists R.derived.self
  have same : among binderLists ks = ks.filter (·.prod == "fieldbind_list") := by
    unfold among
    refine List.filter_congr fun n _ => ?_
    rw [Bool.eq_iff_iff]
    simp [binderLists]
  rw [same] at few
  show OneList ks
  rcases h : ks.filter (·.prod == "fieldbind_list") with _ | ⟨fl, _ | ⟨x, l⟩⟩
  · exact .inl ⟨List.find?_eq_none.2 fun k hk => List.filter_eq_nil_iff.1 h k hk, h⟩
  · have mem : fl ∈ ks.filter (·.prod == "fieldbind_list") := by rw [h]; exact List.mem_cons_self
    obtain ⟨hk, kind⟩ := List.mem_filter.1 mem
    refine .inr ⟨fl, ?_, h, fun fb hb => ?_⟩
    · cases found : ks.find? (·.prod == "fieldbind_list") with
      | none => exact absurd kind (List.find?_eq_none.1 found fl hk)
      | some x =>
        have there : x ∈ ks.filter (·.prod == "fieldbind_list") :=
          List.mem_filter.2 ⟨List.mem_of_find?_eq_some found, by have is := List.find?_some found; exact is⟩
        rw [h] at there
        rw [List.mem_singleton.1 there]
    · cases fb with
      | leaf t => exact .inr ⟨t, rfl⟩
      | node q ls =>
        obtain ⟨l, rfl⟩ := node_of (eq_of_beq kind) (by decide)
        obtain ⟨pr, hp, shape⟩ := (R.derived.kid (k := .node "fieldbind_list" l) hk).self
        have hm := production_mem hp
        exact .inl (binds_production pr hm.1 hm.2 q (kid_ref shape hb))
  · rw [h] at few
    simp at few

/-- A `let` that takes a place tests nothing. -/
theorem apart_untested {s p : Tree} (R : RootTypes.Root s) (is : s.prod = "let_stmt") (mem : p ∈ s.kids)
    (place : p.prod = "place") : testKind? s = none := by
  have none_ : valueForm? s = none := by
    cases v : valueForm? s with
    | none => rfl
    | some t =>
      obtain ⟨_, ht, right⟩ := value_right v
      have no := let_alone R.derived.self is mem (by rw [place]; decide) (right_part _ right) fun e => by
        rw [e, place] at right
        exact absurd right (by decide)
      exact absurd (beq_self_eq_true t.prod) (List.find?_eq_none.1 no t ht)
  unfold testKind?
  rw [none_, Option.getD_none, is] <;> rfl

/-- A place that is reached through no reference starts at a binding in scope. -/
theorem direct_root {σ : StateSetting} {rd : ActReads σ} {tag root : String} {near : Nat} {p : Tree}
    {acts : List (Act σ)} {q : PlaceAt} (place : placeActs rd tag near p = some (acts, q)) (direct : q.through = none)
    (at_ : q.root = some root) : ∃ x, rd.names.lookup x = some root := by
  cases near with
  | zero => simp [placeActs] at place
  | succ near =>
    unfold placeActs at place
    split at place
    · next x steps _ =>
      obtain ⟨r, look, h⟩ := Option.bind_eq_some_iff.1 place
      dsimp only at h
      split at h
      · obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        cases direct
      · cases steps with
        | nil =>
          cases h
          cases at_
          exact ⟨_, look⟩
        | cons s ss =>
          dsimp only at h
          split at h
          · obtain ⟨⟨_, _⟩, _, h⟩ := Option.map_eq_some_iff.1 h
            cases h
            cases direct
          · obtain ⟨⟨_, _⟩, _, h⟩ := Option.map_eq_some_iff.1 h
            cases h
            cases at_
            exact ⟨_, look⟩
    · cases place

/-! ## The row -/

section Opening

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- **The row of a statement that takes a place apart goes on by its edge.** It is
the statement's own row, and stands at the start of the machine's step. -/
theorem Here.opening_destructure (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) {pt : SourcePt} {pi : PosInfo} {fuel : Nat}
    (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel id) (first : pt.phase = 0)
    (stmt : pi.stmt = s0.stmt) (enough : 2 ≤ fuel) (kind : s0.stmt.prod = "let_stmt") {p : Tree}
    (mem : p ∈ s0.stmt.kids) (place : p.prod = "place")
    (reads : PlaceReads R src m prior s f st0 inputs strand fn
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel id)
    (begun : Begun R src m prior s f st0 inputs strand fn pt pi [] (R.reading src m prior s f) inputs) :
    Takes R src m prior s f st0 inputs strand fn pt pi
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel
      (R.reading src m prior s f).store [] := by
  obtain ⟨name, pos, phase, caller⟩ := pt
  obtain rfl : phase = 0 := first
  obtain rfl : pos = f.point.pos := row.pos
  have here := (h.listed premises.accepts premises.reads).2.2
  have top := RootTypes.root_of (RootTypes.stmt_derived premises.reads h.mem h.stands)
  have whole : beforeGuard s0 = s0.stmt :=
    Listed.no_guard (by rw [kind]; decide) (no_when top.derived (by rw [kind]; decide))
  have live : Listed.erased true s0.stmt.prod = false := by rw [kind]; decide
  have inside : (f.point.pos, placeExpr p) ∈ typedExprs fn := kid_place here h.stands whole mem live place
  have found := place_found top kind mem place
  refine destructure_takes row reads (by rw [stmt]; exact kind) (by rw [stmt]; exact apart_untested top kind mem place)
    (k := "let_stmt") (by rw [stmt]; exact let_place top kind mem place) (p := p) (by rw [stmt]; exact found)
    (.inl inside) place (by rw [stmt]; exact one_list top kind) (fun tag fields callee some_ => ?_)
    (fun _ acts q root gives edge direct at_ => ?_) begun
  · rw [stmt] at callee some_ ⊢
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨fb, hfb, binds⟩ := List.mem_filterMap.1 hb
    obtain ⟨fld, y, bt, hk⟩ : ∃ fld y bt, fb.kids = [.leaf fld, y, .leaf bt] := by
      unfold bindOf at binds
      split at binds
      · next fld y bt hk => exact ⟨fld, y, bt, hk⟩
      · cases binds
    obtain ⟨_, _, map⟩ := RootTypes.map_read premises.reads h.mem
    obtain ⟨t, _, typed, _⟩ := part_typed premises.reads h.mem map here h.stands kind mem place hfb hk
    obtain ⟨fl, hl, _⟩ := List.mem_flatMap.1 hfb
    have has : hasNode s0.stmt.kids "fieldbind_list" = true :=
      List.any_eq_true.2 ⟨fl, (List.mem_filter.1 hl).1, (List.mem_filter.1 hl).2⟩
    rw [named_path top kind mem place enough] at callee
    obtain ⟨struct, names⟩ := premises.reads.places.destructured fn h.mem (f.point.pos, s0)
      (List.mem_filterMap.2 ⟨_, here, by rw [h.stands]; rfl⟩) has kind p tag fields t found callee typed
    exact ⟨names, t, place_named premises.accepts premises.reads premises.laws h.fn_ place here inside typed, struct⟩
  · obtain ⟨wf, formed, _⟩ := edge_rooted premises.accepts premises.reads premises.laws h.fn_ edge
    obtain ⟨_, look⟩ := direct_root gives direct at_
    exact ((states_referents premises.laws (acceptedCodeFormed R src premises.accepts premises.reads)
      (Formed.accepted_wellFormed R src premises.accepts premises.reads premises.laws) _ _ h.state).acts
        premises.laws wf formed).own ((reads_own premises.reads h.mem row.reads).2 _ _ look)

end Opening

end Kernel.FormsProof
