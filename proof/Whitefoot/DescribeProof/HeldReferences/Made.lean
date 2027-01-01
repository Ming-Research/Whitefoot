module

public import Whitefoot.DescribeProof.HeldReferences.Parts
public import Whitefoot.DescribeProof.HeldReferences.Opened

/-!
# The arrival after an act that changes nothing of the store

Such an act leaves each reference its target, and the places steps lead to from those the
activation reads through can be taken with them (`alive_quiet`). A reference value it makes
of a list of targets is settled where the one target that is selected is, with what that
target gives (`made_tracked`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect ClauseReads

variable {σ : StateSetting}

/-! ## The places steps lead to, with those they lead from -/

theorem tracked_reached {st : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop} {x : String}
    (was : Tracked σ st v s A x) : Tracked σ st v s (Reached σ s A) x := by
  intro h t ty content typed ref known
  obtain ⟨tg, one, settled⟩ := was h t ty content typed ref known
  exact ⟨tg, one, settled_more (fun _ _ => reached_mem) (fun _ _ at_ => at_) settled⟩

theorem aliveWith_reached (laws : StateLaws σ) {st : State σ} {v : SValuation} {a : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    {tr out : String → Prop} (al : AliveWith σ st v a A tr) (move : ∀ x, tr x → out x) :
    AliveWith σ st v a (Reached σ a.store A) out := by
  refine ⟨aligned_reached laws al.aligned, ?_, ?_, ?_, fun r ver p mem at_ valid => move _ (al.held r ver p mem at_ valid),
    al.refers, al.clean, al.plain, al.own, al.apart, al.filled, reached_constants al.constants⟩
  · rintro x tx ⟨u, tu, one, way⟩
    obtain ⟨y, mem, over⟩ := al.inside u tu one
    exact ⟨y, mem, covers_through over (ledFrom_covers way)⟩
  · intro r ver p ty mem formal at_ typed
    obtain ⟨empty, spot⟩ := al.root r ver p ty mem formal at_ typed
    exact ⟨empty, spot.imp reached_mem id⟩
  · intro r ver d p h ty mem formal entered at_ valid captured typed x hx
    obtain ⟨spot, word⟩ := al.passed r ver d p h ty mem formal entered at_ valid captured typed x hx
    exact ⟨placed_same spot, fun w => word ((placed_led spot (ledFrom_self a.store x.1 x.2)).2 w)⟩

theorem alive_reached (laws : StateLaws σ) {st : State σ} {v : SValuation} {a : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    (al : Alive σ st v a A) : Alive σ st v a (Reached σ a.store A) := by
  exact aliveWith_reached laws al (fun _ => tracked_reached)

/-! ## The act -/

/-- An act that changes no root of the state leaves the arrival as it was. -/
theorem quiet_same {S : State σ} {u : SValuation} {a b : ArrivalAt σ} {act : Act σ} (quiet : act.quiet = true)
    (taken : ActTaken σ S u a b act) : b = a := by
  cases act with
  | constant | declare | write | through | atomic | leave => simp [Act.quiet] at quiet
  | branch =>
    obtain ⟨_, _, same⟩ := taken
    exact same
  | _ =>
    obtain ⟨same, _⟩ := taken
    exact same

theorem alive_quiet (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {act : Act σ}
    (formed : act.formedIn S = true) (quiet : act.quiet = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : Alive σ S u a A) (taken : ActTaken σ S u a b act)
    (output : ActOutput S act u w) (coverT : CoversUnder σ (S.perform act) b w) :
    After σ S u a A act w b (Reached σ a.store A) := by
  have same := quiet_same quiet taken
  subst same
  obtain ⟨q, wT⟩ := perform_quiet laws (wellFormed_iff.1 wS) act formed quiet
  have took : w.took = u.took := by rw [coverT.1, cover.1]
  have place : w.place = u.place := by rw [coverT.2.1, cover.2.1]
  refine ⟨alive_same wS wT.wellFormed q.adds.nodes q.roots q.formal? output.1 took place cover (alive_reached laws al),
    fun x has _ was => ?_⟩
  exact (carried_same wS wT.wellFormed q.adds.nodes q.roots q.formal? output.1 took place _ _).tracked x has
    (fun _ _ => trivial) (tracked_reached was)

/-! ## A reference value made of targets -/

/-- A reference value of a state that grew from another, made of targets of names of that
one, selects the target the older state selects among them, and is settled as that one
is. -/
theorem given_of_node {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes)
    {u w : SValuation} {name : String}
    {ts : List RefTarget} {t : σ.Ty} (node : (⟨name, .val (.ref ts), t⟩ : SNode σ) ∈ T.nodes)
    (alike : contentIn (evalAll σ w T) name = contentIn (evalAll σ u T) name) (ok : ∀ x ∈ ts, TargetOk S x)
    {tg : RefTarget} (one : ts.filter (RefTarget.selected u (evalAll σ u S)) = [tg]) {h : Held}
    (content : contentIn (evalAll σ w T) name = some h) :
    tg.given σ u (evalAll σ u S) S.tyOf name = some h := by
  have mem : tg ∈ ts := (List.mem_filter.1 (by rw [one]; exact List.mem_cons_self : tg ∈ ts.filter _)).1
  have okt := ok tg mem
  have has : ∀ y ∈ tg.ver :: (tg.path.subscripts ++ tg.operands), S.has y = true := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact okt.ver
    · rcases List.mem_append.1 hy with hy | hy
      · exact okt.path y hy
      · exact okt.operands y hy
  have given : tg.given σ u (evalAll σ u S) S.tyOf name = some h := by
    have v := val_content wT node rfl (alike.symm.trans content)
    unfold nodeContent at v
    dsimp only at v
    have head : ts.find? (RefTarget.selected u (evalAll σ u T)) = some tg := by
      rw [← List.head?_filter, List.filter_congr fun x hx =>
        selected_alike wS wS wT (fun _ h => h) sub (fun _ _ => rfl) rfl (ok x hx), one]
      rfl
    rw [head] at v
    exact (given_congr tg rfl rfl (fun y hy =>
      (content_shared wS wS wT (fun _ h => h) sub (fun _ _ => rfl) (has y hy)).symm)
      (fun y hy => (tyOf_cases wS wT sub (.inl (has y hy))).symm)).trans v
  exact given

theorem made_tracked {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (roots : T.roots = S.roots) (formals : ∀ r, T.formal? r = S.formal? r)
    {u w : SValuation} (keeps : KeepsInputs S u w) (took : w.took = u.took) (place : w.place = u.place) {name : String}
    {ts : List RefTarget} {t : σ.Ty} (node : (⟨name, .val (.ref ts), t⟩ : SNode σ) ∈ T.nodes)
    (alike : contentIn (evalAll σ w T) name = contentIn (evalAll σ u T) name) (ok : ∀ x ∈ ts, TargetOk S x)
    {tg : RefTarget} (one : ts.filter (RefTarget.selected u (evalAll σ u S)) = [tg]) {s : Store}
    {B : Place → σ.Ty → Prop} (settled : ∀ h ty, tg.given σ u (evalAll σ u S) S.tyOf name = some h →
      σ.referent t = some ty → Settled σ S u s B tg h ty) : Tracked σ T w s B name := by
  intro h t' ty content typed ref _
  have self : T.tyOf name = some t := tyOf_of_mem (wf_parts wT).1 node
  obtain rfl := Option.some.inj (self.symm.trans typed)
  have okt := ok tg (List.mem_filter.1 (by rw [one]; exact List.mem_cons_self : tg ∈ ts.filter _)).1
  have given := given_of_node wS wT sub node alike ok one content
  have done := settled h ty given ref
  refine ⟨tg, ?_, settled_move (target_alike wS wS wT (fun _ h => h) sub (fun _ => rfl) formals keeps okt
    (fun _ => by rw [place]) (fun k b hk hb => ⟨k, ?_, ?_⟩) done.at_) done⟩
  · have targets : T.targetsOf T.nodes.length name = ts := ReadKey.targetsOf_node wT node
    rw [targets]
    exact (List.filter_congr fun x hx => selected_alike wS wS wT (fun _ h => h) sub keeps took (ok x hx)).trans one
  · unfold State.rootVer at hk ⊢
    rw [roots]
    exact hk
  · rw [tyOf_cases wS wT sub (.inl (has_of_isVer (wf_rootVer wS _ (mem_of_lookup _ hk))))]
    exact hb

/-- A name of the state that has a content where it is a reference with known places, and
that reference selects one target. -/
def Follows (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) (A : Place → σ.Ty → Prop) (x : String) :
    Prop :=
  (st.has x = true ∧ Present σ st v x) ∧ Tracked σ st v s A x

/-- `made_tracked` for an act that changes no root. -/
theorem made_quiet (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {act : Act σ}
    (formed : act.formedIn S = true) (quiet : act.quiet = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b act) (nodes : NewNodesTaken σ S u act)
    (output : ActOutput S act u w) (coverT : CoversUnder σ (S.perform act) b w) {name : String}
    (new : S.has name = false) {ts : List RefTarget} {t : σ.Ty}
    (node : (⟨name, .val (.ref ts), t⟩ : SNode σ) ∈ (S.perform act).nodes) (ok : ∀ x ∈ ts, TargetOk S x)
    {tg : RefTarget} (one : ts.filter (RefTarget.selected u (evalAll σ u S)) = [tg]) {s : Store}
    {B : Place → σ.Ty → Prop} (settled : ∀ h ty, tg.given σ u (evalAll σ u S) S.tyOf name = some h →
      σ.referent t = some ty → Settled σ S u s B tg h ty) : Follows σ (S.perform act) w s B ((S.perform act).canon name) := by
  have same := quiet_same quiet taken
  subst same
  obtain ⟨q, wT⟩ := perform_quiet laws (wellFormed_iff.1 wS) act formed quiet
  have isVal : (S.perform act).isVal name = true :=
    isVal_iff.2 ⟨_, _, node?_of_mem (wf_parts wT.wellFormed).1 node, rfl⟩
  rw [canon_of_has wT.wellFormed (has_of_mem node)]
  refine ⟨⟨has_of_mem node, fun _ _ _ _ => ?_⟩, ?_⟩
  · rw [← output.2 name isVal]
    exact (nodes _ node new).1
  exact made_tracked wS wT.wellFormed q.adds.nodes q.roots q.formal? output.1 (by rw [coverT.1, cover.1])
    (by rw [coverT.2.1, cover.2.1]) node (output.2 name isVal).symm ok one settled

/-- The assertion of `TypesReferents` at one arrival, also used at the
origin of the transfer after an operation. -/
def TypedAt (S : State σ) (v : SValuation) (a : ArrivalAt σ) : Prop :=
  ∀ r ver p h t ty, (r, ver) ∈ S.roots → a.place r = some p → σ.refValid a.history p.root = true →
    contentIn (evalAll σ v S) ver = some h → S.tyOf ver = some t → σ.referent t = some ty →
    S.placesKnown ver = true → ReferentThere σ a.store ty h

/-- A temporary can become a binding, or supply a parent for a slice,
before the next act that can end a reference. -/
def TypedName (S : State σ) (v : SValuation) (s : Store) (x : String) : Prop :=
  ∀ h t ty, contentIn (evalAll σ v S) x = some h → S.tyOf x = some t → σ.referent t = some ty →
    S.placesKnown x = true → ReferentThere σ s ty h

/-- Selection and typing use the same target and the same content.
The parent typing premise is needed only for the second conclusion. -/
theorem made_with (P : Prop) (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {act : Act σ}
    (formed : act.formedIn S = true) (quiet : act.quiet = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b act) (nodes : NewNodesTaken σ S u act)
    (output : ActOutput S act u w) (coverT : CoversUnder σ (S.perform act) b w) {name : String}
    (new : S.has name = false) {ts : List RefTarget} {t : σ.Ty}
    (node : (⟨name, .val (.ref ts), t⟩ : SNode σ) ∈ (S.perform act).nodes) (ok : ∀ x ∈ ts, TargetOk S x)
    {tg : RefTarget} (one : ts.filter (RefTarget.selected u (evalAll σ u S)) = [tg]) {s : Store}
    {B : Place → σ.Ty → Prop}
    (both : ∀ h ty, tg.given σ u (evalAll σ u S) S.tyOf name = some h →
      σ.referent t = some ty → Settled σ S u s B tg h ty ∧ (P → ReferentThere σ s ty h)) :
    Follows σ (S.perform act) w s B ((S.perform act).canon name) ∧
      (P → TypedName (S.perform act) w s ((S.perform act).canon name)) := by
  refine ⟨made_quiet laws wS formed quiet cover taken nodes output coverT new node ok one
    (fun h ty given ref => (both h ty given ref).1), ?_⟩
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.1 wS) act formed quiet
  have isVal : (S.perform act).isVal name = true :=
    isVal_iff.2 ⟨_, _, node?_of_mem (wf_parts well.wellFormed).1 node, rfl⟩
  rw [canon_of_has well.wellFormed (has_of_mem node)]
  intro parent h t' ty content typed ref _
  obtain rfl := Option.some.inj ((tyOf_of_mem (wf_parts well.wellFormed).1 node).symm.trans typed)
  have given := given_of_node wS well.wellFormed q.adds.nodes node (output.2 name isVal).symm ok one content
  exact (both h ty given ref).2 parent

end HeldReferences
end DescribeProof
end Kernel
