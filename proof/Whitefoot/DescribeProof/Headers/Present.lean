module

public import Whitefoot.DescribeProof.Headers.Effects
public import Whitefoot.DescribeProof.RootKeys.GuardKeys
public import Whitefoot.StateProof.Header.Inside
public import Whitefoot.StateProof.Header.Lists

/-!
# A listed version has parts where the loop's first one does (part L8, #2265)

A header that takes a root in part lists no place that is all of the root. So
each version of the root that the check knows to differ at listed places alone
was made by writes below the root, and such a write needs a value there and
leaves one. `Good` says so of the version a root has at an arrival: under each
valuation the run admits, it has a value just where the version `old` has one.
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

open StateProof StateProof.Growing StateProof.HeaderPlaces FormsProof
open _root_.Kernel.DescribeProof.Formed (writesEffect)
open StateProof.Extend hiding Plain
open RootKeys (version_has apart_fresh)

/-! ## Contents alike to their presence -/

/-- Two contents both have parts, or neither does. Where the root is an
ordinary one (`plain`), contents without parts are one content. -/
def Stay (plain : Prop) (c c' : Option Held) : Prop :=
  (ownedOf c).isSome = (ownedOf c').isSome ∧ (plain → ownedOf c = none → c = c')

variable {plain : Prop} {c c' c'' : Option Held}

theorem Stay.refl (c : Option Held) : Stay plain c c := ⟨rfl, fun _ _ => rfl⟩

theorem Stay.of_eq (h : c = c') : Stay plain c c' := h ▸ .refl c

theorem Stay.none_ (h : Stay plain c c') (n : ownedOf c = none) : ownedOf c' = none := by
  cases some_ : ownedOf c' with
  | none => rfl
  | some _ =>
    have e := h.1
    rw [n, some_] at e
    cases e

theorem Stay.trans (h : Stay plain c c') (h' : Stay plain c' c'') : Stay plain c c'' :=
  ⟨h.1.trans h'.1, fun p n => (h.2 p n).trans (h'.2 p (h.none_ n))⟩

theorem Stay.symm (h : Stay plain c c') : Stay plain c' c := by
  refine ⟨h.1.symm, fun p n => (h.2 p ?_).symm⟩
  cases some_ : ownedOf c with
  | none => rfl
  | some _ =>
    have e := h.1
    rw [n, some_] at e
    cases e

theorem Stay.owned {w w' : Owned} (h : c = some (.owned w)) (h' : c' = some (.owned w')) : Stay plain c c' := by
  subst h h'
  exact ⟨rfl, fun _ n => absurd (show some w = none from n) (Option.some_ne_none w)⟩

theorem Stay.below {q : Path} {h : Option Held} (W : Writes.Written q h c c') (ne : q ≠ []) : Stay plain c c' := by
  rcases W with ⟨e, _⟩ | ⟨w, w', _, e, e', _⟩
  · exact absurd e ne
  · exact .owned e e'

/-! ## One root along a run -/

variable {σ : StateSetting}

/-- Under each valuation the run admits at an arrival, where the root's version
there is a listed one it has parts just where `old` has. The nodes the listing
reads are any that keep the state's. -/
def Good (r : String) (pj : Option String) (cs : List ChangedPlace) (old : String) (plain : Prop) (st : State σ)
    (a : ArrivalAt σ) (prior : SValuation → Prop) : Prop :=
  ∀ v, prior v → v.took = a.took → v.place = a.place → ∀ F : State σ, NodesKept st F → ∀ o, st.rootVer r = some o →
    Lists F r pj cs old o .listed → Stay plain (contentIn (evalAll σ v st) old) (contentIn (evalAll σ v st) o)

variable {st : State σ} {r : String} {pj : Option String} {cs : List ChangedPlace} {old : String}
  {a b : ArrivalAt σ} {prior out : SValuation → Prop}

theorem plain_not_listed {x : String} {known : String → Option Differing} :
    (Ver.value x).differing σ r pj cs known ≠ some .listed := by
  simp [Ver.differing]

theorem base_not_listed {known : String → Option Differing} :
    Ver.base.differing σ r pj cs known ≠ some .listed := by
  simp [Ver.differing]

/-- The path of the root's version at which a write lands is below the root. -/
theorem lands_below {memo : List (String × Option Held)} {p0 p : Place} {q : Path} (lands : Writes.Lands st memo p0 r p q)
    (inside : st.projectionOf r = none → p ≠ p0) : q ≠ [] := by
  unfold Writes.Lands at lands
  cases found : st.projectionOf r with
  | none =>
    rw [found] at lands
    intro nil
    have lands : p = ⟨p0.root, p0.path ++ q⟩ := lands
    refine inside found (lands.trans ?_)
    rw [nil, List.append_nil]
  | some _ =>
    rw [found] at lands
    obtain ⟨_, _, _, _, _, _, _, _, e, _⟩ := lands
    rw [e]
    exact List.cons_ne_nil _ _

/-- The version a write of a place gives the root. -/
theorem write_node {ver : String} {ty : σ.Ty} {old1 : String} (at_ : st.rootVer r = some old1)
    (typed : st.tyOf old1 = some ty) (new : st.has ver = false) (path : SPath) (wk : WriteKind) :
    (st.write r path wk ver).rootVer r = some ver ∧ ∃ k, (st.write r path wk ver).node? ver = some ⟨ver, .ver k, ty⟩ ∧
      (k = st.writeVersion r old1 path wk ∨ ∃ x, k = .value x) := by
  have made : ∀ k, st.write r path wk ver = (st.addNode ver (.ver k) ty).setRoot r ver →
      (st.write r path wk ver).rootVer r = some ver ∧
        (st.write r path wk ver).node? ver = some ⟨ver, .ver k, ty⟩ := by
    intro k e
    rw [e]
    exact ⟨setRoot_rootVer_self _ _ _, addNode_node?_self st ver _ ty new⟩
  cases path with
  | nil =>
    cases wk with
    | value x =>
      obtain ⟨h1, h2⟩ := made (.value x) (by unfold State.write; rw [at_]; dsimp only; rw [typed])
      exact ⟨h1, _, h2, .inr ⟨x, rfl⟩⟩
    | _ =>
      obtain ⟨h1, h2⟩ := made (st.writeVersion r old1 [] _) (by unfold State.write; rw [at_]; dsimp only; rw [typed])
      exact ⟨h1, _, h2, .inl rfl⟩
  | cons s path =>
    obtain ⟨h1, h2⟩ := made (st.writeVersion r old1 (s :: path) wk)
      (by unfold State.write; rw [at_]; dsimp only; rw [typed])
    exact ⟨h1, _, h2, .inl rfl⟩

theorem write_other {root ver : String} (ne : r ≠ root) (path : SPath) (wk : WriteKind) :
    (st.write root path wk ver).rootVer r = st.rootVer r := by
  unfold State.write
  split
  · split
    · exact (setRoot_rootVer_ne _ _ ne).trans (addNode_rootVer _ _ _ _ _)
    · rfl
  · rfl

/-- An atomic statement's root has a version with no case of its own. -/
theorem atomic_roots {root ver site : String} {ty : σ.Ty} (new : st.has ver = false) (r : String) :
    (r ≠ root → (st.atomicEntry root ver ty site).rootVer r = st.rootVer r) ∧
      (st.atomicEntry root ver ty site).rootVer root = some ver ∧
      (⟨ver, .ver .base, ty⟩ : SNode σ) ∈ (st.atomicEntry root ver ty site).nodes := by
  have grown : JoinStages.Grows
      { (st.addNode ver (.ver .base) ty).setRoot root ver with
        known := ((st.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) }
      (st.atomicEntry root ver ty site) := by
    unfold State.atomicEntry
    dsimp only
    refine (JoinStages.readInto_grows _ _ _ _).trans (JoinStages.foldl_grows (fun s a => ?_) _ _)
    obtain ⟨c, i⟩ := a
    dsimp only
    split
    · exact JoinStages.addRead_grows _ _ _ _ _ _
    · exact JoinStages.Grows.refl _
  refine ⟨fun ne => (HeaderSummary.rootVer_of_roots grown.roots r).trans
    ((setRoot_rootVer_ne _ _ ne).trans (addNode_rootVer _ _ _ _ _)),
    (HeaderSummary.rootVer_of_roots grown.roots root).trans (setRoot_rootVer_self (st.addNode ver (.ver .base) ty) root ver),
    grown.nodes.subset ?_⟩
  exact List.mem_of_find?_eq_some (addNode_node?_self st ver _ ty new)

open StateProof.ValueActs (constantFormed_spec constRoot_spec) in
/-- The read of a constant gives a root at most the constant's own version. -/
theorem constant_roots (laws : StateLaws σ) (wf : WF st) {name k : String}
    (formed : (Act.constant name k : Act σ).formedIn st = true) {r o : String}
    (at_ : (st.perform (.constant name k)).rootVer r = some o) :
    st.rootVer r = some o ∨ ∃ ty, (⟨o, .ver .base, ty⟩ : SNode σ) ∈ (st.perform (.constant name k)).nodes := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨ty, folded, found, _, _, root, node⟩ := constantFormed_spec formed.2
  have S := constRoot_spec laws wf.wellFormed found root node
  have grown : JoinStages.Grows (st.constRoot k) (st.perform (.constant name k)) := by
    show JoinStages.Grows (st.constRoot k) (st.constRead name k)
    unfold State.constRead
    dsimp only
    split
    · exact (JoinStages.readInto_grows _ _ _ _).trans
        ((JoinStages.addFact_grows _ _ _ _ _ _).trans (JoinStages.addFact_grows _ _ _ _ _ _))
    · exact JoinStages.readInto_grows _ _ _ _
  rw [HeaderSummary.rootVer_of_roots grown.roots r] at at_
  by_cases same : r = State.constRootName k
  · subst same
    rw [S.root] at at_
    cases at_
    exact .inr ⟨ty, grown.nodes.subset S.node⟩
  · refine .inl ?_
    rw [← at_]
    unfold State.constRoot
    dsimp only
    split
    · exact ((setRoot_rootVer_ne _ _ same).trans (addNode_rootVer _ _ _ _ _)).symm
    · rfl

/-- A step's act. -/
theorem act_good (laws : StateLaws σ) (wf : WF st) {act : Act σ} (formed : act.formedIn st = true)
    (hold : st.has old = true) (values : writesEffect act = false) (parts : PartsOnly cs)
    (good : Good r pj cs old plain st a prior) :
    Good r pj cs old plain (st.perform act) b (FromAct st act a b prior) := by
  intro w from_ took place F kept o at_ L
  obtain ⟨v, batch, holds, covers, fresh, taken, keeps, _⟩ := from_
  obtain ⟨adds, wt⟩ := perform_addsWF laws wf act formed
  have he := evalAll_supply v st batch fresh
  have covers' := coversUnder_supply batch fresh covers
  have stays : ∀ x, st.has x = true →
      contentIn (evalAll σ w (st.perform act)) x = contentIn (evalAll σ v st) x := fun x hx => by
    rw [FormsProof.content_carried wf.wellFormed wt.wellFormed adds.nodes keeps hx, he]
  have before : ∀ o0, st.rootVer r = some o0 → Lists F r pj cs old o0 .listed →
      Stay plain (contentIn (evalAll σ w (st.perform act)) old) (contentIn (evalAll σ w (st.perform act)) o0) := by
    intro o0 at0 L0
    rw [stays _ hold, stays _ (version_has wf at0)]
    exact good v holds covers.1 covers.2.1 F (fun x n h => kept x n (adds.kept x n h)) o0 at0 L0
  have same : (st.perform act).rootVer r = st.rootVer r →
      Stay plain (contentIn (evalAll σ w (st.perform act)) old) (contentIn (evalAll σ w (st.perform act)) o) :=
    fun e => before o (e.symm.trans at_) L
  -- A version with no older one is not a listed one, unless it is `old`.
  have alone : ∀ {k : Ver} {ty : σ.Ty}, (⟨o, .ver k, ty⟩ : SNode σ) ∈ (st.perform act).nodes →
      (∀ known, k.differing σ r pj cs known ≠ some .listed) →
      Stay plain (contentIn (evalAll σ w (st.perform act)) old) (contentIn (evalAll σ w (st.perform act)) o) := by
    intro k ty mem no
    by_cases ne : o = old
    · rw [ne]
      exact .refl _
    · obtain ⟨known, _, ok⟩ := L.out (kept _ _ (node?_of_mem wt.nodup mem)) ne
      exact absurd ok (no known)
  cases q : act.quiet with
  | true => exact same ((perform_quiet laws wf act formed q).1.rootVer r)
  | false =>
    cases act with
    | constant name k =>
      rcases constant_roots laws wf formed at_ with was | ⟨ty, mem⟩
      · exact before o was L
      · exact alone mem fun _ => base_not_listed
    | declare x root y ver =>
      obtain ⟨ty, _, nodes, roots, _⟩ := declare_state formed
      by_cases ne : r = root
      · subst ne
        have at_ : (st.perform (.declare x r y ver)).roots.lookup r = some o := at_
        rw [roots, List.lookup_cons, beq_self_eq_true] at at_
        cases at_
        exact alone (by rw [nodes]; exact List.mem_cons_self) fun _ => plain_not_listed
      · refine same ?_
        unfold State.rootVer
        rw [roots, List.lookup_cons, beq_eq_false_iff_ne.2 ne, lookup_filter_ne root r ne]
    | atomic root ver ty site =>
      have fresh_ := formed
      simp only [Act.formedIn, Bool.and_eq_true] at fresh_
      obtain ⟨other, self, mem⟩ := atomic_roots (site := site) (ty := ty) (root := root)
        (fresh_name fresh_.1.1.1.1).new r
      by_cases ne : r = root
      · subst ne
        have at_ : (st.atomicEntry r ver ty site).rootVer r = some o := at_
        rw [self] at at_
        cases at_
        exact alone mem fun _ => base_not_listed
      · exact same (other ne)
    | leave root =>
      have mem : (r, o) ∈ st.roots.filter (·.1 != root) := mem_of_lookup _ at_
      have ne : r ≠ root := bne_iff_ne.1 (List.mem_filter.1 mem).2
      exact same (lookup_filter_ne root r ne st.roots)
    | write root path wk ver =>
      by_cases ne : r = root
      · subst ne
        obtain ⟨p, c, _, hp, gives, put, less, _⟩ := taken
        have e := FollowsProof.evalAll_kept wf keeps
        have hpl : w.place = (v.supply batch).place := place.trans (less.2.1.trans covers'.2.1.symm)
        have hcu := FollowsProof.coversUnder_same e (took.trans (less.2.2.1.trans covers'.1.symm)) hpl covers'
        have known_ : wk ≠ .effect := of_decide_eq_false values
        obtain ⟨old1, ty, p0, q0, W⟩ :=
          Writes.write_wrote laws wf.wellFormed hcu formed e hpl hp gives (fun e => absurd e known_) put
        have fresh_ := formed
        simp only [Act.formedIn, Bool.and_eq_true] at fresh_
        have new := (fresh_name fresh_.1.1.1.1.1).new
        obtain ⟨self, k, node, kind⟩ := write_node W.rootVer W.oldTy new (path.canonical st.canon) (st.canonWrite wk)
        have at1 : (st.write r (path.canonical st.canon) (st.canonWrite wk) ver).rootVer r = some o := at_
        have eq : o = ver := Option.some.inj (at1.symm.trans self)
        rw [eq] at L at_ ⊢
        have ne : ver ≠ old := by
          intro eq
          rw [eq, hold] at new
          cases new
        obtain ⟨known, prev, ok⟩ := L.out (kept _ _ node) ne
        rcases kind with rfl | ⟨x, rfl⟩
        · obtain ⟨was, listed⟩ := direct_out ok
          have below : q0 ≠ [] := by
            refine lands_below W.lands fun no => ?_
            refine direct_inside ((congrFun covers'.2.1 r).trans W.place) no (fun nil => ?_) hp
            refine parts.no_root (listed no) ?_
            rw [nil]
            exact List.mem_cons_self
          have made := (W.mine (r, ver) (mem_of_lookup _ at_) rfl).2
          refine (before old1 W.rootVer (prev _ _ was)).trans ?_
          rw [W.same.content _ (version_has wf W.rootVer)]
          exact .below made below
        · exact absurd ok plain_not_listed
      · exact same (write_other ne _ _)
    | through ref path wk ver =>
      obtain ⟨t, p, c, mem, selected, one, _, hp, gives, put, less, _⟩ := taken
      have e := FollowsProof.evalAll_kept wf keeps
      have hpl : w.place = (v.supply batch).place := place.trans (less.2.1.trans covers'.2.1.symm)
      have htook : w.took = (v.supply batch).took := took.trans (less.2.2.1.trans covers'.1.symm)
      have hholds : w.holds = (v.supply batch).holds := by
        funext c
        unfold SValuation.holds
        rw [htook]
      have hcu := FollowsProof.coversUnder_same e htook hpl covers'
      have known_ : wk ≠ .effect := of_decide_eq_false values
      obtain ⟨pre, post, split_, others⟩ := Writes.selected_split one
      obtain ⟨old1, ty, p0, q0, W⟩ := Writes.through_wrote wf.wellFormed hcu formed split_ selected others e hpl hholds hp
        gives (fun e => absurd e known_) put
      have shape := Writes.through_formed wf formed
      obtain ⟨n0, d0, at0, L0, listed0, _, targets⟩ := through_lists wf shape hold kept at_ L
      obtain rfl := listed0 rfl
      have step := before n0 at0 L0
      by_cases ne : t.root = r
      · obtain ⟨o1, known, d1, _, ok, _⟩ := targets t mem ne
        have valRef : st.has (st.canon ref) = true := shape.ref (List.ne_nil_of_mem mem)
        have below : q0 ≠ [] := by
          refine lands_below W.lands fun no => ?_
          exact through_inside laws wf.wellFormed ((congrFun covers'.2.1 t.root).trans W.place) no valRef hp parts ok
        have made := (W.mine (r, o) (mem_of_lookup _ at_) ne.symm).2
        have was := W.rootVer
        rw [ne, at0] at was
        cases was
        refine step.trans ?_
        rw [W.same.content _ (version_has wf at0)]
        exact .below made below
      · have sel : ∀ x : RefTarget, x.selected w (evalAll σ w st) =
            x.selected (v.supply batch) (evalAll σ (v.supply batch) st) := by
          intro x
          unfold RefTarget.selected
          rw [e, hholds]
        obtain ⟨_, _, _, _, _, _, rest⟩ := Writes.writeThrough_contents wf shape split_ ((sel t).trans selected)
          (fun x hx => (sel x).trans (others x hx)) W.rootVer W.oldTy rfl
        obtain ⟨o1, at1, same_, _⟩ := rest r o (fun h => ne h.symm) at_
        rw [at0] at at1
        cases at1
        exact step.trans (.of_eq same_.symm)
    | _ => simp [Act.quiet] at q

/-- The acts of an edge, one after another. -/
theorem acts_good (laws : StateLaws σ) (parts : PartsOnly cs) {acts : List (Act σ)}
    (taken : ActsTaken σ st acts a b prior out) (wf : WF st) (formed : st.actsFormed acts = true)
    (hold : st.has old = true) (values : ∀ act ∈ acts, writesEffect act = false)
    (good : Good r pj cs old plain st a prior) : Good r pj cs old plain (st.applyAll acts) b out := by
  induction taken with
  | nil => exact good
  | cons st act acts a a' a'' prior out here rest ih =>
    obtain ⟨one, more⟩ := RootTypes.formed_cons formed
    obtain ⟨adds, wt⟩ := perform_addsWF laws wf act one
    exact ih wt more (adds.kept.has hold) (fun x mem => values x (List.mem_cons_of_mem _ mem))
      (act_good laws wf one hold (values act List.mem_cons_self) parts good)
  | known st act acts a a' a'' prior x h out _ _ _ ih =>
    obtain ⟨one, more⟩ := RootTypes.formed_cons formed
    obtain ⟨adds, wt⟩ := perform_addsWF laws wf act one
    exact ih wt more (adds.kept.has hold) (fun y mem => values y (List.mem_cons_of_mem _ mem))
      (fun v from_ => act_good laws wf one hold (values act List.mem_cons_self) parts good v from_.1)

end Kernel.DescribeProof.Headers
