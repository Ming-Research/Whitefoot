module

public import Whitefoot.DescribeProof.KnownReferents.Captures
public import Whitefoot.DescribeProof.KnownReferents.Evaluation
public import Whitefoot.DescribeProof.RootTypes.Slots

/-!
# Declaring a fixed reference (part L8, #2193)

The place of a copy has a synthetic final referent step. It is the binding
itself that the acts read. A borrow instead forms the reference to the root,
possibly after reading the binding it goes through. In both cases the act
immediately before the declaration produces the value the declaration binds.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (FromLet FromArm scopeReads)
variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {s p e rhs : Tree}
  {r R T v name : String} {fuel : Nat} {acts : List (Act σ)}

theorem Takes.unique (a : Takes f q p R) (b : Takes f q p T) : R = T := by
  obtain ⟨x, u, hu, ⟨kx, rfl⟩ | ⟨step, kx, _, hr⟩⟩ := a <;>
    obtain ⟨y, w, hw, ⟨ky, rfl⟩ | ⟨other, ky, _, ht⟩⟩ := b <;>
    cases kx.symm.trans ky
  · exact Option.some.inj (hu.symm.trans hw)
  · cases hu.symm.trans hw
    exact Option.some.inj (hr.symm.trans ht)

theorem FromLet.same {p' : Tree} (a : FromLet s q r p) (b : FromLet s q r p') : p = p' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, right, expr, atom, place⟩ := a
  obtain ⟨_, _, _, _, _, _, _, _, _, right', expr', atom', place'⟩ := b
  cases right.symm.trans right'
  cases expr.symm.trans expr'
  cases atom.symm.trans atom'
  exact Option.some.inj (place.symm.trans place')

theorem takes_no_run (h : Takes f q p R) : runBorrow? p = none := by
  obtain ⟨y, _, _, ⟨hk, _⟩ | ⟨step, hk, is, _⟩⟩ := h
  · exact RootTypes.no_run (l := .node "pbase" [.leaf y]) (t := y) (by rw [hk]; rfl) rfl
  · unfold isReferentStep at is
    split at is
    · next t one => exact RootTypes.no_run (l := step) (by rw [hk]; rfl) one
    · cases is

theorem takes_no_entries (h : Takes f q p R) (key : Tree → Option KeyOffset) : entriesBorrow? key p = none := by
  obtain ⟨y, _, _, ⟨hk, _⟩ | ⟨step, hk, is, _⟩⟩ := h
  · exact RootTypes.no_entries (l := .node "pbase" [.leaf y]) (t := y) (by rw [hk]; rfl) rfl
  · unfold isReferentStep at is
    split at is
    · next t one => exact RootTypes.no_entries (l := step) (by rw [hk]; rfl) one
    · cases is

theorem takes_no_descriptor (h : Takes f q p R) (cells : Tree → Option SelectorCells) :
    descriptorBorrow? cells p = none := by
  obtain ⟨y, _, _, ⟨hk, _⟩ | ⟨step, hk, is, _⟩⟩ := h
  · rw [descriptorBorrow?, hk]; rfl
  · unfold isReferentStep at is
    split at is
    · next t one => simp [descriptorBorrow?, hk, one]
    · cases is

theorem takes_place (h : Takes f q p R) {at_ : PlaceAt}
    (made : placeActs (scopeReads prm sp src f q) name fuel p = some (acts, at_)) :
    Walks (sourceFixes prm src sp f) acts ∧ at_.root = some R ∧ at_.path = [] := by
  cases fuel with
  | zero => cases made
  | succ fuel =>
    obtain ⟨y, b, hb, ⟨hk, rfl⟩ | ⟨step, hk, is, hr⟩⟩ := h
    · rw [placeActs, hk] at made
      simp only [scopeReads, hb, Option.bind_some] at made
      cases made
      exact ⟨.nil, rfl, rfl⟩
    · have single : hasNode step.kids "range_tail" = false := by
        unfold isReferentStep at is
        split at is
        · next _ one => rw [one]; rfl
        · cases is
      have above : [step].takeWhile (fun s => !hasNode s.kids "range_tail") = [step] := by
        simp [single]
      rw [placeActs, hk] at made
      simp only [scopeReads, hb, Option.bind_some, above, List.length_cons, List.length_nil, List.drop_succ_cons,
        List.drop_zero, is, ite_true] at made
      cases fuel with
      | zero => cases made
      | succ n =>
        cases made
        exact ⟨walks_one trivial, hr, rfl⟩

theorem copy_walks {base : Tree} {x ver : String}
    (h : Takes f q (.node "place" [base, .node "psuffix" [wordLeaf "^"]]) R)
    (same : ∀ T, Points f r T → T = R) (version : Version f r ver) (apart : ¬ (sourceFixes prm src sp f).part r ∧ ¬ (sourceFixes prm src sp f).run r)
    (made : atomActs (scopeReads prm sp src f q) name fuel (.node "atom" [.node "place" [base]]) = some (acts, v)) :
    Walks (sourceFixes prm src sp f) (acts ++ [.declare x r v ver]) := by
  obtain ⟨y, b, hb, ⟨hk, _⟩ | ⟨step, hk, _, hr⟩⟩ := h
  · cases hk
  have eq : base = .node "pbase" [.leaf y] := (List.cons.inj hk).1
  subst base
  let p := Tree.node "place" [.node "pbase" [.leaf y]]
  cases fuel with
  | zero => cases made
  | succ fuel =>
    change (do
      let (as, at_) ← placeActs (scopeReads prm sp src f q) name fuel p
      return (as ++ [← at_.reading name], name)) = some (acts, v) at made
    cases fuel with
    | zero => cases made
    | succ n =>
      have hk : p.kids = [.node "pbase" [.leaf y]] := rfl
      rw [placeActs, hk] at made
      simp only [scopeReads, hb, Option.bind_some] at made
      cases made
      exact .pair trivial ⟨x, r, _, ver, rfl, fun _ _ => version, apart,
        .inr ⟨b, rfl, ⟨R, q, hr⟩, fun T point => by rw [same T point]; exact ⟨q, hr⟩⟩⟩ .nil

theorem form_walks {amp : Tree} {x ver : String} (h : Takes f q p R)
    (clear : ¬ (sourceFixes prm src sp f).Whole R) (plain : (sourceFixes prm src sp f).capture R = .plain)
    (same : ∀ T, Points f r T → T = R) (version : Version f r ver) (apart : ¬ (sourceFixes prm src sp f).part r ∧ ¬ (sourceFixes prm src sp f).run r)
    (made : atomActs (scopeReads prm sp src f q) name fuel (.node "atom" [.node "borrow_expr" [amp, p]]) =
      some (acts, v)) : Walks (sourceFixes prm src sp f) (acts ++ [.declare x r v ver]) := by
  cases fuel with
  | zero => cases made
  | succ fuel =>
    rw [atomActs] at made
    simp only [Tree.kids, takes_no_run h, takes_no_entries h, show (scopeReads prm sp src f q).descriptorFor p = none by
      unfold ActReads.descriptorFor; split <;> first | rfl | exact takes_no_descriptor h _] at made
    obtain ⟨⟨before, at_⟩, got, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨walk, root, path⟩ := takes_place h got
    obtain ⟨ty, _, made⟩ := Option.bind_eq_some_iff.1 made
    have direct : ∀ how, at_.formationRoot how = some R := by
      intro how
      unfold PlaceAt.formationRoot
      split <;> simp [root, path]
    unfold PlaceAt.forming at made
    rw [direct, path] at made
    cases made
    rw [List.append_assoc]
    exact walk.append (.pair clear ⟨x, r, _, ver, rfl, fun _ _ => version, apart,
      .inl ⟨R, ty, rfl, plain, same⟩⟩ .nil)

/-- The last act that evaluates the initializer of a reference to a fixed part gives
the value it binds: the formation of a reference to a place, or the read of a binding
of the same kind. -/
theorem part_acts {F : Fixes} {ak steps : List Tree} {y : Tok} {b : String}
    (refers : referredPlace? (.node "atom" ak) = some p) (kids : p.kids = .node "pbase" [.leaf y] :: steps)
    (hb : (scopeAt f q).lookup y.text = some b) (plain : PlainPlace (prm.storage src) p)
    (copied : ∀ step, steps = [step] → isReferentStep step = true → F.part b)
    (made : atomActs (scopeReads prm sp src f q) name fuel (.node "atom" ak) = some (acts, v)) :
    ∃ as a, acts = as ++ [a] ∧ MakesPart F a v := by
  unfold referredPlace? at refers
  split at refers
  · next amp _ hak =>
    cases refers
    have hak : ak = [.node "borrow_expr" [amp, p]] := hak
    subst ak
    cases fuel with
    | zero => cases made
    | succ fuel =>
      rw [atomActs] at made
      simp only [Tree.kids, plain.run, plain.entries, show (scopeReads prm sp src f q).descriptorFor p = none by
        unfold ActReads.descriptorFor; split <;> first | rfl | exact plain.descriptor] at made
      obtain ⟨⟨before, at_⟩, _, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨ty, _, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨form, formed, made⟩ := Option.bind_eq_some_iff.1 made
      cases made
      refine ⟨before, form, rfl, ?_⟩
      unfold PlaceAt.forming at formed
      split at formed
      · cases formed
        exact .inl ⟨_, _, _, rfl⟩
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 formed
        exact .inr (.inl ⟨_, _, _, rfl⟩)
  · next base hak =>
    cases refers
    have hak : ak = [.node "place" [base]] := hak
    subst ak
    obtain ⟨eq, rest⟩ := List.cons.inj (show [base, .node "psuffix" [wordLeaf "^"]] = _ from kids)
    subst base
    have part : F.part b := copied _ rest.symm (by first | rfl | decide)
    let p := Tree.node "place" [.node "pbase" [.leaf y]]
    cases fuel with
    | zero => cases made
    | succ fuel =>
      change (do
        let (as, at_) ← placeActs (scopeReads prm sp src f q) name fuel p
        return (as ++ [← at_.reading name], name)) = some (acts, v) at made
      cases fuel with
      | zero => cases made
      | succ n =>
        have hk : p.kids = [.node "pbase" [.leaf y]] := rfl
        rw [placeActs, hk] at made
        simp only [scopeReads, hb, Option.bind_some] at made
        cases made
        exact ⟨[], _, rfl, .inr (.inr ⟨b, rfl, part⟩)⟩
  · cases refers

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
include reads hf

theorem fixed_declaration {sig : EntrySig σ} (entry : sp.entry f = some sig) (formed : sig.formed = true)
    (hs : stmtAt f.body q = some s) (is : s.stmt.prod = "let_stmt") (site : AtStmt f r q)
    (right : s.stmt.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) (point : Points f r R)
    (made : exprActs prm sp src (scopeReads prm sp src f q) σ.truth fuel name e = some (acts, v)) (x : String) :
    Walks (sourceFixes prm src sp f) (acts ++ [.declare x r v s!"{q}.{0} {"version"}"]) := by
  rcases Points.localOrigin reads hf point site hs with ⟨bad, _⟩ | ⟨p, local_, takes⟩
  · rw [is] at bad
    exact absurd bad (by decide)
  have same : ∀ T, Points f r T → T = R := by
    intro T h
    rcases Points.localOrigin reads hf h site hs with ⟨bad, _⟩ | ⟨other, init, from_⟩
    · rw [is] at bad
      exact absurd bad (by decide)
    rw [FromLet.same init local_] at from_
    exact from_.unique takes
  have version : Version f r s!"{q}.{0} {"version"}" :=
    .inr ⟨q, s, site, hs, .inl ⟨.inr ⟨p, local_⟩, by rw [is]; rfl⟩⟩
  have whole : ¬ (sourceFixes prm src sp f).part r ∧ ¬ (sourceFixes prm src sp f).run r :=
    ⟨fun part => part_apart reads hf part R point, fun run => RunOf.no_points reads hf run R point⟩
  obtain ⟨_, w, b, rest, _, _, ak, kids, _, right', expr', atom, refers⟩ := local_
  cases right.symm.trans right'
  cases expr.symm.trans expr'
  rw [exprActs, atom] at made
  change atomActs (scopeReads prm sp src f q) name fuel (.node "atom" ak) = some (acts, v) at made
  unfold referredPlace? at refers
  split at refers
  · next amp _ hak =>
    cases refers
    have hak : ak = [.node "borrow_expr" [amp, p]] := hak
    subst ak
    obtain ⟨_, _, map⟩ := RootTypes.map_read reads hf
    obtain ⟨_, _, own, isExpr, _⟩ :=
      RootTypes.let_typed reads hf map.toMapGiven (mem_bodyPositions hs) hs is kids right expr
    have use := copied reads hf (RootTypes.own_expr reads hf (mem_bodyPositions hs) hs
      (by rw [is]; decide) (by rw [is]; decide) own isExpr)
    unfold copiesReferences at use
    rw [atom] at use
    have allow : (!borrowsRun f q p) = true := (Bool.and_eq_true_iff.1 use).2
    rw [Bool.not_eq_true'] at allow
    obtain ⟨_, got⟩ := point
    exact form_walks takes (referent_clear reads hf got)
      (borrow_plain reads hf entry formed (mem_bodyPositions hs) takes allow) same version whole made
  · next base hak =>
    cases refers
    have hak : ak = [.node "place" [base]] := hak
    subst ak
    exact copy_walks takes same version whole made
  · cases refers

end Kernel.DescribeProof.KnownReferents
