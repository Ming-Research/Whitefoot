module

public import Whitefoot.DescribeProof.SavedPlaces.Written
public import Whitefoot.DescribeProof.HeldReferences.Constant
public import Whitefoot.DescribeProof.HeldReferences.Opened

/-!
# Saved places as roots come and go [REF-1, ATOM-1]

A new root's place is apart from every root the state had, and a root
that leaves ends the references into it. In both cases a reference that
stays leads to another root, whose version and store content are as they
were.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend HeldReferences

variable {σ : StateSetting} {S T : State σ} {a b : ArrivalAt σ} {v w : SValuation} {root ver : String}

/-- A root whose places lie outside the store root that changes has the
content it had. A parameter's referent is found from its capture. -/
theorem root_off (wf : S.WellFormed = true) (wt : T.WellFormed = true) (sub : ∀ n ∈ S.nodes, n ∈ T.nodes)
    (keeps : KeepsInputs S v w) (cover : CoversUnder σ S a v) (caps : Captured S v a) (capsT : Captured T w b)
    {r k j : String} (old : (r, k) ∈ S.roots) (now : (r, j) ∈ T.roots) (formal : T.formal? r = S.formal? r)
    (place : b.place r = a.place r) {z : Root} (away : Away S a z) (agree : AgreeOff z a.store b.store) :
    rootContent T b r = rootContent S a r := by
  unfold rootContent
  rw [formal]
  cases hf : S.formal? r with
  | none =>
    obtain ⟨p, hp, _⟩ := cover.2.2.2.1 (r, k) old
    change a.place r = some p at hp
    dsimp only
    rw [place, hp]
    exact agree p (away (r, k) old p hp)
  | some d =>
    have same : b.capture d = a.capture d := by
      rw [← capsT r j d now (formal.trans hf), ← caps r k d old hf]
      exact content_kept wf wt sub keeps (has_of_isVal (wf_known wf (r, d) (known_of_formal hf)).2)
    dsimp only
    rw [same]
    cases cap : a.capture d with
    | none => rfl
    | some g =>
      have eq := captureContents_agree g (s := a.store) (t := b.store) fun q hq =>
        (agree q (Others.cover_roots (Z := (· ≠ z)) cover away q
          (cover_mem.2 ⟨r, k, old, .inr ⟨d, g, hf, (caps r k d old hf).trans cap, hq⟩⟩))).symm
      rw [Option.bind_some, Option.bind_some, eq]

/-- What the state knows of the roots other than one that comes or leaves. -/
theorem formal_beside (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (known : T.known = S.known ∨ T.known = S.known.filter (·.1 != root)) {r : String} (ne : r ≠ root) :
    T.formal? r = S.formal? r := by
  rcases known with eq | eq
  · exact JoinCovered.formal_same wf wt eq r
  · rw [Iterations.formal?_known wt, Iterations.formal?_known wf, eq]
    exact lookup_filter_ne root r ne _

/-- A reference the state had leads to a root it had, so a new root is
beside it. -/
theorem NamedTarget.opened {t : RefTarget} {x : String} {g : Held} (wf : S.WellFormed = true)
    (wt : T.WellFormed = true) (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w)
    (cover : CoversUnder σ S a v) (after : CoversUnder σ T b w) (caps : Captured S v a) (capsT : Captured T w b)
    (op : Opening S a T b root ver) (fresh : S.rootVer root = none)
    (known : T.known = S.known ∨ T.known = S.known.filter (·.1 != root)) (hx : S.has x = true)
    (n : NamedTarget S v a x t g) : NamedTarget T w b x t g := by
  obtain ⟨ev, is, _⟩ := id n.1
  have ne : t.root ≠ root := fun eq => by
    rw [eq, fresh] at is
    cases is
  have formal := formal_beside wf wt known ne
  have now : T.rootVer t.root = some ev := by
    unfold State.rootVer at is ⊢
    rw [op.roots, List.lookup_cons, show (t.root == root) = false from beq_eq_false_iff_ne.2 ne]
    exact (lookup_filter_ne root t.root ne _).trans is
  obtain ⟨z, away, agree⟩ := op.off
  refine n.carried wf wt sub keeps hx ?_ formal ?_ fun ev' is' => ?_
  · rw [after.2.1, cover.2.1]
    exact op.places t.root ne
  · exact root_off wf wt sub keeps cover caps capsT (mem_of_lookup _ is) (mem_of_lookup _ now) formal
      (op.places t.root ne) away agree
  · obtain rfl := Option.some.inj (is.symm.trans is')
    exact ⟨ev, now, rfl, rfl⟩

/-- The bindings the state had, once a root has come. -/
theorem opened_roots (wf : S.WellFormed = true) (wt : T.WellFormed = true) (op : Opening S a T b root ver)
    (known : T.known = S.known ∨ T.known = S.known.filter (·.1 != root)) {r x : String}
    (mem : (r, x) ∈ S.roots.filter (·.1 != root)) :
    (r, x) ∈ S.roots ∧ T.formal? r = S.formal? r ∧ b.place r = a.place r ∧
      ∀ p g, S.formal? r = none → a.place r = some p → a.store.get? p = some g → g.targets.isSome = true →
        σ.refValid b.history p.root = true → σ.refValid a.history p.root = true ∧ True := by
  obtain ⟨old, other⟩ := List.mem_filter.1 mem
  have ne : r ≠ root := by simpa using other
  exact ⟨old, formal_beside wf wt known ne, op.places r ne, fun p g _ at_ held refers still =>
    ⟨op.valid (r, x) old p g at_ held refers still, trivial⟩⟩

theorem declare_names (laws : StateLaws σ) (x root y ver : String) :
    NamesAct S (.declare x root y ver) := by
  intro made wf formed coded kept a b v w cover lasts was taken output after capsT typed
  obtain ⟨A, al, follows⟩ := lasts
  obtain ⟨adds, wellT⟩ := perform_addsWF laws (wellFormed_iff.1 wf) _ formed
  have wt := wellT.wellFormed
  obtain ⟨op, ty, ht, node⟩ := (aliveWith_declare (opening_numbers laws) laws wf formed cover al taken output after
    (fun t typed refers => (follows _ (kept.binds y rfl (by rw [typed]; exact refers))).2)
    (fun t typed refers => (follows _ (kept.binds y rfl (by rw [typed]; exact refers))).1.2 t typed refers) coded).2
  obtain ⟨_, _, _, _, _, _, known, _⟩ := declare_state formed
  obtain ⟨_, _, _, _, took', _⟩ := taken
  have took : w.took = v.took := after.1.trans (took'.trans cover.1.symm)
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨_, placed⟩, reads⟩ := formed
  have fresh := (placementFresh_parts placed).1
  have step : ∀ x' t g el, S.has x' = true → True → targetAt σ S v a.store t g el = true →
      ReferentThere σ b.store el g → NamedTarget S v a x' t g →
      NamedTarget (S.perform (.declare x root y ver)) w b x' t g := fun _ _ _ _ hx _ _ _ n =>
    n.opened wf wt adds.nodes output.1 cover after was.captured capsT op fresh (.inl known) hx
  have temporaries : ∀ z ∈ made, NamedValue (S.perform (.declare x root y ver)) w b z := fun z hz =>
    NamedValue.carry (fun _ => True) wf wt adds.nodes output.1 took step (follows z hz).1.1 (follows z hz).2
      (typed.2 z hz) (fun _ _ _ _ => trivial) (was.named.2 z hz)
  refine ⟨PlacesNamed.moved (fun _ => True) wf wt adds.nodes output.1 cover after took al typed.1 step ?_
    was.named.1, temporaries⟩
  intro r name mem
  rw [op.roots] at mem
  rcases List.mem_cons.1 mem with eq | old
  · right
    intro _ ref
    obtain ⟨eqr, eqn⟩ := Prod.mk.inj eq
    subst eqn
    have refX : ((S.tyOf (S.canon y)).bind σ.referent).isSome = true := by
      rw [Extend.tyOf_of_node? node] at ref
      rw [ht]
      exact ref
    refine ⟨?_, NamedValue.bound wt (node?_mem node).1 ?_ ?_ (temporaries _ (kept.binds y rfl refX))⟩
    · rw [eqr, JoinCovered.formal_same wf wt known root]
      cases e : S.formal? root with
      | none => rfl
      | some d => exact absurd rfl (known_ne_of_placed (wellFormed_iff.1 wf) placed _ (known_of_formal e))
    · exact has_of_sub adds.nodes (has_of_tyOf ht)
    · exact (tyOf_cases wf wt adds.nodes (.inl (has_of_tyOf ht))).trans ht
  · exact .inl (opened_roots wf wt op (.inl known) old)

theorem atomic_names (laws : StateLaws σ) (root ver : String) (ty : σ.Ty) (site : String) :
    NamesAct S (.atomic root ver ty site) := by
  intro made wf formed _ _ a b v w cover lasts was taken output after capsT typed
  obtain ⟨A, al, _⟩ := lasts
  obtain ⟨adds, wellT⟩ := perform_addsWF laws (wellFormed_iff.1 wf) _ formed
  have wt := wellT.wellFormed
  obtain ⟨op, unknown⟩ := (aliveWith_atomic (opening_numbers laws) laws wf formed cover al taken output after).2
  have known := (RootsMade.atomic_from S root ver ty site).1
  obtain ⟨_, _, _, _, took', _⟩ := taken
  have took : w.took = v.took := after.1.trans (took'.trans cover.1.symm)
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have fresh := (placementFresh_parts formed.1.1.1.2).1
  refine ⟨PlacesNamed.moved (fun _ => True) wf wt adds.nodes output.1 cover after took al typed.1
    (fun _ _ _ _ hx _ _ _ n =>
      n.opened wf wt adds.nodes output.1 cover after was.captured capsT op fresh (.inr known) hx) ?_
    was.named.1, fun _ h => nomatch h⟩
  intro r name mem
  rw [op.roots] at mem
  rcases List.mem_cons.1 mem with eq | old
  · refine .inr fun now _ => ?_
    rw [(Prod.mk.inj eq).2, unknown] at now
    cases now
  · exact .inl (opened_roots wf wt op (.inr known) old)

/-- The read of a constant moves no root, so each target keeps its place and its version. -/
theorem constant_names (laws : StateLaws σ) (name k : String) : NamesAct S (.constant name k) := by
  intro made wf formed _ _ a b v w cover lasts was taken output after _ typed
  obtain ⟨A, al, follows⟩ := lasts
  obtain ⟨same, c⟩ := constant_roots laws wf formed taken
  subst same
  obtain ⟨adds, wellT⟩ := perform_addsWF laws (wellFormed_iff.1 wf) _ formed
  have wt := wellT.wellFormed
  have took : w.took = v.took := after.1.trans cover.1.symm
  have place : w.place = v.place := after.2.1.trans cover.2.1.symm
  have step : ∀ x t g el, S.has x = true → True → targetAt σ S v b.store t g el = true →
      ReferentThere σ b.store el g → NamedTarget S v b x t g →
      NamedTarget (S.perform (.constant name k)) w b x t g := by
    intro _ t _ _ hx _ _ _ n
    refine n.carried wf wt adds.nodes output.1 hx (congrFun place t.root) (c.formals t.root) ?_
      fun ev is => ⟨ev, c.stay _ _ is, rfl, rfl⟩
    unfold rootContent
    rw [c.formals]
  refine ⟨PlacesNamed.moved (fun _ => True) wf wt adds.nodes output.1 cover after took al typed.1 step ?_
    was.named.1, fun z hz => NamedValue.carry (fun _ => True) wf wt adds.nodes output.1 took step
      (follows z hz).1.1 (follows z hz).2 (typed.2 z hz) (fun _ _ _ _ => trivial) (was.named.2 z hz)⟩
  intro r x mem
  rcases c.roots _ mem with old | new
  · exact .inl ⟨old, c.formals r, rfl, fun _ _ _ _ _ _ still => ⟨still, trivial⟩⟩
  · refine .inr fun known _ => ?_
    rw [(Prod.mk.inj new).2, c.unknown wt] at known
    cases known

/-- The scope's end asks that a reference that stays leads outside the
root that leaves, so its root is another. -/
theorem leave_names (laws : StateLaws σ) (root : String) : NamesAct S (.leave root) := by
  intro made wf formed coded _ a b v w cover lasts was taken output after _ typed
  obtain ⟨A, al, _⟩ := lasts
  obtain ⟨adds, wellT⟩ := perform_addsWF laws (wellFormed_iff.1 wf) _ formed
  have wt := wellT.wellFormed
  obtain ⟨same, _, hist⟩ := taken
  have store : b.store = a.store := by rw [same]
  have places : b.place = a.place := by rw [same]
  have entry : b.entry = a.entry := by rw [same]
  have place : w.place = v.place := by rw [after.2.1, cover.2.1, places]
  have took : w.took = v.took := by rw [after.1, cover.1, same]
  have known : (S.perform (.leave root)).known = S.known.filter (·.1 != root) := rfl
  have rootsT : (S.perform (.leave root)).roots = S.roots.filter (·.1 != root) := rfl
  obtain ⟨ver, here⟩ := Option.isSome_iff_exists.1 (show (S.rootVer root).isSome = true from
    (Bool.and_eq_true_iff.1 formed).1)
  have memS := mem_of_lookup _ here
  obtain ⟨p, at_, _⟩ := cover.2.2.2.1 (root, ver) memS
  have at_ : a.place root = some p := at_
  obtain ⟨ty, type⟩ := Writes.version_typed (wellFormed_iff.1 wf) here
  have empty := (al.root root ver p ty memS coded at_ type).1
  have leaving : a.leaving root = [p.root] := by
    unfold ArrivalAt.leaving
    rw [at_]
    obtain ⟨r, path⟩ := p
    dsimp only at empty
    rw [empty]
  unfold historyLeft at hist
  rw [leaving] at hist
  refine ⟨PlacesNamed.moved (fun g => g.endedBy (.scopeEnd [p.root]) = false) wf wt adds.nodes output.1 cover after
    took al typed.1 ?_ ?_ was.named.1, fun _ h => nomatch h⟩
  · intro _ t g _ hx kept target _ n
    have spared := scope_off kept List.mem_cons_self
    have ne : t.root ≠ root := by
      intro eq
      obtain ⟨q, k, pos, _, inside⟩ := target_root cover target
      rw [eq, at_] at pos
      obtain rfl := Option.some.inj pos
      cases g with
      | owned z =>
        rw [target_refers] at target
        cases target
      | ref q ks => exact spared q (.inl List.mem_cons_self) (inside q (.inl List.mem_cons_self))
      | range q es ks =>
        exact spared q.toPlace (.inl List.mem_cons_self) (inside q.toPlace (.inl List.mem_cons_self))
    have formal := formal_beside wf wt (.inr known) ne
    refine n.carried wf wt adds.nodes output.1 hx (congrFun place t.root) formal ?_ fun ev is => ⟨ev, ?_, rfl, rfl⟩
    · unfold rootContent ArrivalAt.capture
      rw [formal, store, places, entry]
    · unfold State.rootVer at is ⊢
      rw [rootsT]
      exact (lookup_filter_ne root t.root ne _).trans is
  · intro r name mem
    rw [rootsT] at mem
    obtain ⟨old, other⟩ := List.mem_filter.1 mem
    have ne : r ≠ root := by simpa using other
    exact .inl ⟨old, formal_beside wf wt (.inr known) ne, by rw [places], fun _ _ _ pos held refers still =>
      valid_kept hist old pos (by simpa using other) held refers still⟩

end Kernel.DescribeProof.SavedPlaces
