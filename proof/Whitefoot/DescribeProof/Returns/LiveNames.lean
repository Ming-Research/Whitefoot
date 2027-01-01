module

public import Whitefoot.DescribeProof.PassedLive
public import Whitefoot.DescribeProof.SavedPlaces.Steps

/-! # Names of references during argument evaluation [REF-2]

A move clears the list used to authorize a new binding or division.
An already evaluated argument can still reach the call. Carry its name
and type separately through the acts that spare its held value.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend HeldReferences

variable {σ : StateSetting} {S : State σ} {a b : ArrivalAt σ} {v w : SValuation}
  {x : String} {made : List String} {act : Act σ}

/-- Among the nodes added by a reference-producing argument act, only
its result can have known places. In particular a run adds an extent. -/
private theorem fresh_argument (arg : Formed.argumentAct act = true)
    (gives : act.givesReference = true) (wt : (S.perform act).WellFormed = true)
    (old : S.has x = false) (new : (S.perform act).has x = true)
    (known : (S.perform act).placesKnown x = true) : x ∈ madeNext S made act := by
  obtain ⟨n, mem, rfl⟩ := node_of_has new
  have earlier : n ∉ S.nodes := fun hn => absurd (has_of_mem hn) (by rw [old]; decide)
  have silent : HeldReferences.Silent n.kind → False := fun k =>
    absurd known (by rw [unknown_of_silent wt mem k]; decide)
  have own : ∀ name, act.makesReference? = some name → n.name = name → n.name ∈ madeNext S made act := by
    intro name given eq
    have no : act.mayEnd = false := by
      cases act with
      | atomic => cases arg
      | write | through | leave => cases gives
      | _ => rfl
    rw [← eq] at given
    rw [madeNext, no, given, Option.map_some, canon_of_has wt new]
    exact List.mem_cons_self
  have run : ∀ {name len : String} {ts : List RefTarget} {t : σ.Ty}, act.makesReference? = some name →
      n ∈ ((S.addValue name (.ref ts) t).addValue len (.extent name) (σ.int 64 false)).nodes →
      n.name ∈ madeNext S made act := by
    intro name len ts t given hn
    rcases HeldReferences.addValue_mem hn with hn | eq
    · rcases HeldReferences.addValue_mem hn with hn | eq
      · exact absurd hn earlier
      · exact own name given (by rw [eq])
    · exact False.elim (silent (by rw [eq]; exact trivial))
  cases act with
  | read name root path =>
    rcases readPlace_mem mem with h | ⟨eq, _⟩
    · exact absurd h earlier
    · exact own name rfl eq
  | refPart name ref path t =>
    rcases HeldReferences.addValue_mem mem with h | eq
    · exact absurd h earlier
    · exact own name rfl (by rw [eq])
  | form name root path t extent =>
    cases extent with
    | some => cases arg
    | none =>
      rcases formRef_mem mem with h | eq | k | ⟨_, _, _, _, _, impossible, _⟩
      · exact absurd h earlier
      · exact own name rfl eq
      · exact False.elim (silent k)
      · cases impossible
  | slice name len ref mode lo hi t e =>
    have hn : n ∈ (S.slice name len ref mode lo hi t (S.canonTerm e)).nodes := mem
    unfold State.slice at hn
    dsimp only at hn
    rw [addFact_nodes] at hn
    exact run rfl hn
  | entries name len map set t e =>
    have hn : n ∈ (S.selectEntries name len map set t (S.canonTerm e)).nodes := mem
    unfold State.selectEntries at hn
    dsimp only at hn
    rw [addFact_nodes] at hn
    exact run rfl hn
  | formRange name len root path t sel e =>
    have hn : n ∈ (S.formRange name len root path t sel (S.canonTerm e)).nodes := mem
    unfold State.formRange at hn
    split at hn
    · exact absurd hn earlier
    · dsimp only at hn
      rw [addFact_nodes] at hn
      exact run rfl hn
  | atomic => cases arg
  | _ => cases gives

/-- A consumed binding is a whole root. Sparing a reference therefore
leaves every place it holds disjoint from the move in both directions. -/
private theorem move_argument (laws : StateLaws σ) (entry : HasEntry S)
    {root ver : String} (formed : (Act.write root [] .consumed ver).formedIn S = true)
    (coded : NumberCode S (.write root [] .consumed ver))
    (cover : CoversUnder σ S a v) (lasts : NumberLasts S v a made) (was : SavedWith S v a made)
    (taken : ActTaken σ S v a b (.write root [] .consumed ver))
    (output : ActOutput S (.write root [] .consumed ver) v w)
    (after : CoversUnder σ (S.perform (.write root [] .consumed ver)) b w)
    (caps : Captured (S.perform (.write root [] .consumed ver)) w b)
    (has : S.has x = true) (typed : TypedName S v a.store x) (named : NamedValue S v a x)
    (spare : ∀ g, contentIn (evalAll σ v S) x = some g → ∀ ev,
      (Act.write root [] .consumed ver : Act σ).ends S v a = some ev → g.endedBy ev = false) :
    TypedName (S.perform (.write root [] .consumed ver)) w b.store x ∧
      NamedValue (S.perform (.write root [] .consumed ver)) w b x := by
  have wf := entry.1
  obtain ⟨A, al, _⟩ := lasts
  obtain ⟨adds, well⟩ := perform_addsWF laws (wellFormed_iff.1 wf) _ formed
  have wt := well.wellFormed
  obtain ⟨p, y, valid, under, gives, put, same, attr, _, _, _, alike, _⟩ := taken
  obtain rfl : y = none := gives
  obtain ⟨_, _, _, whole, _⟩ := write_place laws wf (entry.params laws cover) formed cover al
    was.typed.1 valid under attr alike
  have empty := whole rfl (coded.2 rfl).2
  have spared : ∀ g, contentIn (evalAll σ v S) x = some g → Spares p none (some g) := by
    intro g content
    have ends : (Act.write root [] .consumed ver : Act σ).ends S v a = some (WriteKind.consumed.event p) := by
      simp only [Act.ends, under, Option.map_some]
    exact spares_of_event (w := .consumed) (fun _ => rfl) (spare g content _ ends)
  have here : TypedName S v b.store x := by
    intro g tr ty content type refer known
    refine referent_move (typed g tr ty content type refer known) ?_
    intro z hz u old ok
    have off := (spared g content).out rfl g rfl z.1 (.inr (places_held hz))
    have other : z.1.covers p = false := Bool.eq_false_iff.2 fun over => by
      rw [root_covered empty over, covers_self] at off
      cases off
    exact ⟨u, (ownedAt_put put (by simp [Place.overlaps, off, other])).trans old, ok⟩
  refine ⟨typed_name_move wf wt adds.nodes output.1 has here, ?_⟩
  have place : w.place = v.place := after.2.1.trans (same.2.1.trans cover.2.1.symm)
  have took : w.took = v.took := after.1.trans (same.2.2.1.trans cover.1.symm)
  have he := FollowsProof.evalAll_kept (wellFormed_iff.1 wf) output.1
  have coverW := FollowsProof.coversUnder_same he took place cover
  obtain ⟨_, _, _, _, W⟩ :=
    Writes.write_wrote laws wf coverW formed he place under (c := none) rfl (fun e => absurd e coded.1) put
  intro known ref t one g content
  rw [known_in wf wt adds.nodes has] at known
  rw [tyOf_cases wf wt adds.nodes (.inl has)] at ref
  rw [content_kept wf wt adds.nodes output.1 has] at content
  rw [selected_shared wf wt adds.nodes output.1 took has] at one
  obtain ⟨ty, ht⟩ := Option.isSome_iff_exists.1 ref
  obtain ⟨tr, type, refer⟩ := Option.bind_eq_some_iff.1 ht
  have n := named known ref t one g content
  exact n.map (tyOf_cases wf wt adds.nodes (.inl has)) fun n => (n.quiet wf wf (.refl S) output.1 place has).wrote wf W coverW after
    (was.captured.quiet wf wf (.refl S) output.1) caps put has (spared g content)
    (here g tr ty content type refer known)

private theorem entry_after (laws : StateLaws σ) (entry : HasEntry S)
    {acts : List (Act σ)} (ok : HeldReferences.NumberList S made acts) : HasEntry (S.applyAll acts) := by
  apply entry.acts laws
  clear entry
  induction acts generalizing S made with
  | nil => rfl
  | cons op ops ih => exact Bool.and_eq_true_iff.2 ⟨ok.1, ih ok.2.2.2⟩

private theorem saved_arguments (laws : StateLaws σ) (entry : HasEntry S)
    {acts : List (Act σ)} {prior out : SValuation → Prop}
    (ok : HeldReferences.NumberList S made acts) (plain : ∀ act ∈ acts, act.selectsEntries = false)
    (taken : ActsTaken σ S acts a b prior out)
    (start : ∀ u, prior u → CoversUnder σ S a u → NumberLasts S u a made ∧ SavedWith S u a made) :
    ∀ u, out u → CoversUnder σ (S.applyAll acts) b u →
      NumberLasts (S.applyAll acts) u b (madeAfter S made acts) ∧
      SavedWith (S.applyAll acts) u b (madeAfter S made acts) := by
  refine number_acts laws SavedWith taken entry.1 ok ?_ start
  intro pre op post eq
  subst acts
  have e := entry_after laws entry (actsKept_append (xs := pre) ok).1
  exact saved_step laws e (WithNumbers.typed_step laws (fun cover => e.params laws cover) op)
    (act_names laws e op (plain op (List.mem_append_right _ List.mem_cons_self)))

/-- Keep one additional argument independently of the temporary list.
Use the predecessor that produced this valuation, including supplied inputs. -/
theorem spared_argument (laws : StateLaws σ) {h : Held} {acts : List (Act σ)}
    {prior out : SValuation → Prop} (taken : TakenSparing h S acts a b prior out)
    (entry : HasEntry S) (ok : HeldReferences.NumberList S made acts) (args : Formed.ArgumentActs acts)
    (plain : ∀ act ∈ acts, act.selectsEntries = false) (has : S.has x = true)
    (start : ∀ u, prior u → CoversUnder σ S a u → contentIn (evalAll σ u S) x = some h →
      NumberLasts S u a made ∧ SavedWith S u a made ∧ TypedName S u a.store x ∧ NamedValue S u a x) :
    ∀ w, out w → CoversUnder σ (S.applyAll acts) b w →
      contentIn (evalAll σ w (S.applyAll acts)) x = some h → NamedValue (S.applyAll acts) w b x := by
  induction taken generalizing made with
  | nil => exact fun w hw cov content => (start w hw cov content).2.2.2
  | cons S op ops a c b prior mid out spare head _ ih =>
    obtain ⟨formed, coded, kept, rest⟩ := ok
    have single : HeldReferences.NumberList S made [op] := ⟨formed, coded, kept, trivial⟩
    have wf := entry.1
    obtain ⟨adds, well⟩ := perform_addsWF laws (wellFormed_iff.1 wf) op formed
    refine ih (entry_after laws entry single) rest (fun y hy => args y (List.mem_cons_of_mem _ hy))
      (fun y hy => plain y (List.mem_cons_of_mem _ hy)) (adds.kept.has has) ?_
    intro w hw after content
    obtain ⟨u, batch, hu, cover, fresh, took, gives⟩ := FormsProof.from_one head w hw
    have one : FromAct S op a c (fun z => z = u) w := ⟨u, batch, rfl, cover, fresh, took, gives⟩
    obtain ⟨z, eq, _, contents, follow⟩ := number_follows laws (number_act laws op) wf formed coded kept one after
    change z = u at eq
    subst z
    have old := (contents x has).symm.trans content
    obtain ⟨lasts, saved, typed, named⟩ := start u hu cover old
    have step := saved_step laws entry (WithNumbers.typed_step laws (fun cv => entry.params laws cv) op)
      (act_names laws entry op (plain op List.mem_cons_self))
    have now := step made wf formed coded kept a c u w cover lasts saved one after
    obtain ⟨A, al, follows⟩ := lasts
    obtain ⟨B, alive, stay, makes, _⟩ := follow A al follows
    refine ⟨⟨B, alive, number_next follows stay makes⟩, now, ?_⟩
    have supply : KeepsInputs S u (u.supply batch) := fun _ _ => by rw [evalAll_supply u S batch fresh]
    rcases PassedLive.argument_act_cases (args op List.mem_cons_self) with ⟨root, ver, rfl⟩ | ⟨quiet, _⟩
    · obtain ⟨al', types⟩ := WithNumbers.typed_supply wf cover ⟨A, al, follows⟩ saved.typed fresh
      have before : SavedWith S (u.supply batch) a made :=
        ⟨saved.captured.quiet wf wf (.refl S) supply, types, saved.named.supply wf fresh ⟨A, al, follows⟩⟩
      refine move_argument laws entry formed coded (coversUnder_supply batch fresh cover) al' before took gives
        after now.captured has (typed_name_move wf wf (fun _ h => h) supply has typed)
        (named.quiet wf wf (.refl S) supply rfl rfl has) ?_
      intro g hg ev ends
      rw [evalAll_supply u S batch fresh] at hg
      rw [ends_supply fresh] at ends
      obtain rfl := Option.some.inj (hg.symm.trans old)
      exact spare u hu cover ev ends
    · have same := quiet_same quiet took
      subst c
      have keeps : KeepsInputs S u w := fun n hn => (supply n hn).trans (gives.1 n hn)
      obtain ⟨q, _⟩ := perform_quiet laws (wellFormed_iff.1 wf) op formed quiet
      exact ⟨typed_name_move wf well.wellFormed adds.nodes keeps has typed,
        named.quiet wf well.wellFormed q keeps (after.1.trans cover.1.symm) (after.2.1.trans cover.2.1.symm) has⟩

/-- The actual canonical argument keeps its own names even if a later
argument consumes a different binding. -/
theorem live_argument (laws : StateLaws σ) (entry : HasEntry S)
    {acts : List (Act σ)} {prior out : SValuation → Prop}
    (ok : HeldReferences.NumberList S made acts) (args : Formed.ArgumentActs acts)
    (plain : ∀ act ∈ acts, act.selectsEntries = false)
    (start : ∀ u, prior u → CoversUnder σ S a u → NumberLasts S u a made ∧ SavedWith S u a made)
    (taken : ActsTaken σ S acts a b prior out) (given : out v) (cover : CoversUnder σ (S.applyAll acts) b v)
    (live : LiveReference S a prior acts b out v x) :
    NamedValue (S.applyAll acts) v b ((S.applyAll acts).canon x) := by
  cases live with
  | held acts b out v ref valid held =>
    obtain ⟨⟨_, al, _⟩, saved⟩ := saved_arguments laws entry ok plain taken start v given cover
    exact saved.named.1.held laws (kept_wf laws entry.1 ok) al valid held
  | made before since op b c d there after out v ref h first one gives old new _ content sparing =>
    obtain ⟨pre, formed, coded, kept, rest⟩ := actsKept_append ok
    have e := entry_after laws entry pre
    have single : HeldReferences.NumberList (S.applyAll before) (madeAfter S made before) [op] := ⟨formed, coded, kept, trivial⟩
    have e' := entry_after laws e single
    have split : S.applyAll (before ++ op :: since) = ((S.applyAll before).perform op).applyAll since :=
      List.foldl_append
    rw [split] at cover content old new ⊢
    refine spared_argument laws sparing e' rest
      (fun y hy => args y (List.mem_append_right _ (List.mem_cons_of_mem _ hy)))
      (fun y hy => plain y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))) new ?_ v given cover content
    intro u hu cv _
    have quiet : ∀ y ∈ [op], y.selectsEntries = false := fun y hy =>
      List.mem_singleton.mp hy ▸ plain op (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨lasts, saved⟩ := saved_arguments laws e single quiet one
      (saved_arguments laws entry pre (fun y hy => plain y (List.mem_append_left _ hy)) first start) u hu cv
    have member := fresh_argument (made := madeAfter S made before)
      (args op (List.mem_append_right _ List.mem_cons_self)) gives e'.1 old new
    exact ⟨lasts, saved, fun g tr ty here type r known => saved.typed.2 _ (member known) g tr ty here type r known,
      fun known => saved.named.2 _ (member known) known⟩

end Kernel.DescribeProof.SavedPlaces
