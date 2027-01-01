module

public import Whitefoot.DescribeProof.Returns.SelectionBase
public import Whitefoot.StateProof.Follows
public import Whitefoot.DescribeProof.PassedLive

/-! # A selected argument across consumption of an ordinary binding [REF-2, STATE-3] -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Growing StateProof.Extend SavedPlaces HeldReferences

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {r ver x : String} {t : RefTarget} {g : Held}

/-- A choice whose map belongs to an ordinary root of this activation. -/
def OrdinarySelection (S : State σ) (v : SValuation) (a : ArrivalAt σ) (x : String) (g : Held) : Prop :=
  ∃ t, (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) = [t] ∧
    LocatedSelection S v a x t g ∧ S.formal? t.root = none

theorem OrdinarySelection.selected (n : OrdinarySelection S v a x g) : SelectedOperand S v a x g := by
  obtain ⟨target, chosen, loc, _⟩ := n
  exact ⟨target, chosen, loc⟩

theorem OrdinarySelection.quiet {T : State σ} (n : OrdinarySelection S v a x g)
    (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (q : Extend.Quiet S T) (keeps : KeepsInputs S v w)
    (took : w.took = v.took) (place : w.place = v.place) :
    OrdinarySelection T w a x g := by
  obtain ⟨target, chosen, loc, plain⟩ := n
  refine ⟨target, ?_, loc.quiet wf wt q keeps place, (q.formal? target.root).trans plain⟩
  rw [ClauseReads.targets_in wf wt q.adds.nodes (Iterations.has_of_content loc.1)]
  exact (List.filter_congr fun y hy => ClauseReads.selected_alike wf wf wt (fun _ h => h)
    q.adds.nodes keeps took (targetsOf_ok (wellFormed_iff.1 wf) _ _ y hy)).trans chosen

/-- Even an empty selection has a base in the support of the reference. -/
private theorem selection_off {p : Place} (loc : LocatedSelection S v a x t g)
    (plain : S.formal? t.root = none) (base : v.place t.root = some p)
    (safe : g.endedBy (.consume p) = false) : False := by
  obtain ⟨_, map, keys, selectors, _, _, rfl, _, _, _, proj, _, _, _, _, _, q, _, _, path, _⟩ := loc
  have noProj : t.projection = none := by rw [← proj, State.projectionOf, plain]; rfl
  have lands : LandsFrom t.projection (v.place t.root)
      (t.projection.bind (contentIn (evalAll σ v S))) map q := versionPath_lands path
  rw [noProj] at lands
  obtain ⟨z, atRoot, eq⟩ := lands
  have same : z = p := Option.some.inj (atRoot.symm.trans base)
  subst z
  have over : p.covers map = true := by
    rw [eq]
    exact covers_iff.2 ⟨rfl, q, rfl⟩
  have mem : map ∈ ((Sel.entries map keys).capture selectors).support.places :=
    List.mem_append_left _ List.mem_cons_self
  exact List.any_eq_false.mp (Bool.or_eq_false_iff.mp safe).2 map mem over

/-- The earlier operand still resolves to its chosen target after a
later argument consumes a binding. PlaceApart protects the other roots. -/
private theorem move_target (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : (Act.write r [] .consumed ver).formedIn S = true)
    (cover : CoversUnder σ S a v)
    (taken : ActTaken σ S v a b (.write r [] .consumed ver))
    (output : ActOutput S (.write r [] .consumed ver) v w)
    (after : CoversUnder σ (S.perform (.write r [] .consumed ver)) b w)
    (chosen : (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    (loc : LocatedSelection S v a x t g) (source : S.formal? t.root = none ∨
      (Captured S v a ∧ ∀ p, a.place r = some p → p.path = []))
    (safe : ∀ p, placeUnder σ S v r [] = some p → g.endedBy (.consume p) = false) :
    let T := S.perform (.write r [] .consumed ver)
    (T.targetsOf T.nodes.length x).filter (RefTarget.selected w (evalAll σ w T)) = [t] ∧
      LocatedSelection T w b x t g ∧ T.formal? t.root = S.formal? t.root ∧
      (Captured S v a → Captured T w b) := by
  obtain ⟨p, y, _, under, gives, put, same, _, apart, _⟩ := taken
  obtain rfl : y = none := gives
  have place : w.place = v.place := after.2.1.trans (same.2.1.trans cover.2.1.symm)
  have took : w.took = v.took := after.1.trans (same.2.2.1.trans cover.1.symm)
  have he := FollowsProof.evalAll_kept (wellFormed_iff.1 wf) output.1
  have coverW := FollowsProof.coversUnder_same he took place cover
  obtain ⟨_, _, _, _, W⟩ :=
    Writes.write_wrote laws wf coverW formed he place under (c := none) rfl (fun e => nomatch e) put
  have wt := W.wf.wellFormed
  have sub := W.rooted.adds.nodes
  have formal := formal?_of_eq W.rooted.known W.rooted.names t.root
  let T := S.perform (.write r [] .consumed ver)
  have kept : t.root ≠ r ∧ rootContent T b t.root = rootContent S a t.root := by
    rcases Or.comm.mp source with ⟨caps, whole⟩ | plain
    · have ends : (Act.write r [] .consumed ver : Act σ).ends S v a =
          some (.consume p) := congrArg (Option.map (WriteKind.consumed.event ·)) under
      obtain ⟨q, found, eq⟩ := PassedLive.move_ends formed ends
      have equal : q = p := by cases eq; rfl
      subst q
      have pos : a.place r = some p := by rw [← cover.2.1]; exact found
      obtain ⟨off, store⟩ := selection_move_store cover caps loc (whole p pos) (safe p under)
        put same formal
      exact ⟨fun e => off (by rw [e]; exact pos), store⟩
    have ne : t.root ≠ r := by
      intro eq
      subst r
      refine selection_off loc plain ?_ (safe p under)
      have proj : S.projectionOf t.root = none := by rw [State.projectionOf, plain]; rfl
      change placeAtPath σ S v t.root [] = some p at under
      cases h : v.place t.root <;> simp [placeAtPath, h, W.rootVer, proj] at under ⊢
      exact under
    refine ⟨ne, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ev, ver', _⟩ := loc
    have mem := mem_of_lookup S.roots ver'
    have off := List.all_eq_true.1 (show S.roots.all _ = true from apart) (t.root, ev) mem
    dsimp only [T]
    unfold rootContent
    rw [formal, plain, same.2.1]
    cases h : a.place t.root with
    | none => rfl
    | some z =>
      have sep : z.overlaps p = false := by simpa [ne, plain, h] using off
      exact get?_put_apart put ((overlaps_comm p z).trans sep)
  obtain ⟨ne, store⟩ := kept
  refine ⟨?_, loc.carried wf wt sub output.1 (congrFun place _) formal store ?_, formal, ?_⟩
  · rw [ClauseReads.targets_in wf wt sub (Iterations.has_of_content loc.1)]
    exact (List.filter_congr fun y hy => ClauseReads.selected_alike wf wf wt (fun _ h => h)
      sub output.1 took (targetsOf_ok (wellFormed_iff.1 wf) _ _ y hy)).trans chosen
  · intro old ver'
    obtain ⟨z, now⟩ := Option.isSome_iff_exists.1 (W.keeps t.root (by rw [ver']; rfl))
    obtain ⟨o, was, content, type⟩ := W.current t.root z ne now
    obtain rfl : old = o := Option.some.inj (ver'.symm.trans was)
    exact ⟨z, now, type, content⟩
  · intro caps root version d mem hf
    have before : S.formal? root = some d :=
      (formal?_of_eq W.rooted.known W.rooted.names root).symm.trans hf
    have prior : ∃ old, (root, old) ∈ S.roots := by
      by_cases eq : root = r
      · subst root
        exact ⟨_, mem_of_lookup _ W.rootVer⟩
      · obtain ⟨old, was, _⟩ := W.others (root, version) mem eq
        exact ⟨old, was⟩
    obtain ⟨old, was⟩ := prior
    have has := has_of_isVal (wf_known wf (root, d) (known_of_formal before)).2
    have cap : b.capture d = a.capture d := by unfold ArrivalAt.capture; rw [same.1, same.2.1]
    exact (content_kept wf wt sub output.1 has).trans ((caps root old d was before).trans cap.symm)

theorem selected_move (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : (Act.write r [] .consumed ver).formedIn S = true)
    (cover : CoversUnder σ S a v)
    (taken : ActTaken σ S v a b (.write r [] .consumed ver))
    (output : ActOutput S (.write r [] .consumed ver) v w)
    (after : CoversUnder σ (S.perform (.write r [] .consumed ver)) b w)
    (chosen : (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    (loc : LocatedSelection S v a x t g) (plain : S.formal? t.root = none)
    (safe : ∀ p, placeUnder σ S v r [] = some p → g.endedBy (.consume p) = false) :
    OrdinarySelection (S.perform (.write r [] .consumed ver)) w b x g := by
  obtain ⟨one, carried, formal, _⟩ := move_target laws wf formed cover taken output after chosen loc (.inl plain) safe
  exact ⟨t, one, carried, formal.trans plain⟩

/-- Follow an earlier argument through all later evaluations, including
new selections and whole binding moves. The same range must survive
the events on the execution that supplied the final valuation. -/
theorem OrdinarySelection.after_arguments (laws : StateLaws σ) {acts : List (Act σ)}
    {prior out : SValuation → Prop} (taken : ActsTaken σ S acts a b prior out)
    (wf : S.WellFormed = true) (formed : S.actsFormed acts = true)
    (args : Formed.ArgumentActs acts)
    (here : ∀ u, prior u → CoversUnder σ S a u →
      OrdinarySelection S u a x g ∧ PassedLive.Spared g a acts) :
    ∀ u, out u → CoversUnder σ (S.applyAll acts) b u → SelectedOperand (S.applyAll acts) u b x g := by
  induction acts generalizing S a prior with
  | nil =>
    cases taken
    exact fun u hu cov => (here u hu cov).1.selected
  | cons z zs ih =>
    obtain ⟨c, _, origin, rest⟩ := FormsProof.taken_cons taken
    obtain ⟨first, later⟩ := Bool.and_eq_true_iff.mp (show (z.formedIn S &&
      (S.perform z).actsFormed zs) = true from formed)
    have arg := args z List.mem_cons_self
    have wt := (perform_addsWF laws (wellFormed_iff.1 wf) z first).2.wellFormed
    refine ih rest wt later (fun y h => args y (List.mem_cons_of_mem _ h)) ?_
    intro u hu after
    obtain ⟨v, batch, hv, cover, fresh, act, output⟩ := origin u hu
    obtain ⟨n, safe⟩ := here v hv cover
    have supplied := coversUnder_supply batch fresh cover
    have keeps : KeepsInputs S v (v.supply batch) := fun _ _ => by rw [evalAll_supply v S batch fresh]
    have old := n.quiet wf wf (.refl S) keeps rfl rfl
    refine ⟨?_, safe.later (PassedLive.operand_act_place arg first act supplied.2.1)⟩
    rcases PassedLive.argument_act_cases arg with ⟨root, name, rfl⟩ | ⟨still, _⟩
    · obtain ⟨target, chosen, loc, plain⟩ := old
      refine selected_move laws wf first supplied act output after chosen loc plain ?_
      intro p under
      have ends : (Act.write root [] .consumed name : Act σ).ends S (v.supply batch) a =
          some (.consume p) := congrArg (Option.map (WriteKind.consumed.event ·)) under
      obtain ⟨q, found, eq⟩ := PassedLive.move_ends first ends
      rw [eq]
      exact safe root name q List.mem_cons_self (by rw [← supplied.2.1]; exact found)
    · have same := quiet_same still act
      subst c
      exact old.quiet wf wt (perform_quiet laws (wellFormed_iff.1 wf) z first still).1 output.1
        (after.1.trans supplied.1.symm) (after.2.1.trans supplied.2.1.symm)


/-- A captured argument can pass through a whole move even when the map
was reached through a formal range. -/
theorem SelectedOperand.move (n : SelectedOperand S v a x g)
    (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : (Act.write r [] .consumed ver).formedIn S = true)
    (cover : CoversUnder σ S a v)
    (taken : ActTaken σ S v a b (.write r [] .consumed ver))
    (output : ActOutput S (.write r [] .consumed ver) v w)
    (after : CoversUnder σ (S.perform (.write r [] .consumed ver)) b w)
    (caps : Captured S v a) (whole : ∀ p, a.place r = some p → p.path = [])
    (safe : ∀ p, a.place r = some p → g.endedBy (.consume p) = false) :
    let T := S.perform (.write r [] .consumed ver)
    SelectedOperand T w b x g ∧ Captured T w b := by
  obtain ⟨target, chosen, loc⟩ := n
  have spared : ∀ p, placeUnder σ S v r [] = some p → g.endedBy (.consume p) = false := by
    intro p under
    have ends : (Act.write r [] .consumed ver : Act σ).ends S v a =
        some (.consume p) := congrArg (Option.map (WriteKind.consumed.event ·)) under
    obtain ⟨q, found, eq⟩ := PassedLive.move_ends formed ends
    rw [eq]
    exact safe q (by rw [← cover.2.1]; exact found)
  obtain ⟨one, carried, _, captures⟩ :=
    move_target laws wf formed cover taken output after chosen loc (.inr ⟨caps, whole⟩) spared
  exact ⟨⟨target, one, carried⟩, captures caps⟩

end Kernel.DescribeProof.Returns
