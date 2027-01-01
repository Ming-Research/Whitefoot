module

public import Whitefoot.DescribeProof.HeldReferences.NumberStanding
public import Whitefoot.DescribeProof.HeldReferences.Edges
public import Whitefoot.DescribeProof.SavedPlaces.Entering

/-!
# The places of an activation while other strands run [STATE-1]

For a formal root the store comparison is at the places held by
its entry capture. The current binding may have been rebound.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof HeldReferences

variable {σ : StateSetting} {S : State σ} {a b : ArrivalAt σ} {v : SValuation}

/-- Each root contributes the same content before and after a change
that leaves the places covered by the state untouched. -/
theorem root_untouched (rooted : S.formalsRooted = true) (cover : CoversUnder σ S a v)
    (entry : b.entry = a.entry) (place : b.place = a.place) (kept : Untouched σ S v a b)
    {r ver : String} (mem : (r, ver) ∈ S.roots) : rootContent S b r = rootContent S a r := by
  have get : ∀ q ∈ coverPlaces σ S v a, a.store.get? q = b.store.get? q :=
    fun q hq => sameHeld_eq (List.all_eq_true.1 kept.1 q hq)
  unfold rootContent
  cases hf : S.formal? r with
  | none =>
    obtain ⟨p, hp, _⟩ := cover.2.2.2.1 (r, ver) mem
    change a.place r = some p at hp
    rw [place, hp]
    exact (get p (cover_mem.2 ⟨r, ver, mem, .inl ⟨hf, hp⟩⟩)).symm
  | some d =>
    have same : b.capture d = a.capture d := by
      unfold ArrivalAt.capture
      rw [place, entry]
    dsimp only
    rw [same]
    cases cap : a.capture d with
    | none => rfl
    | some g =>
      have content := (capture_held cover rooted mem hf).trans cap
      have eq := captureContents_agree g (s := a.store) (t := b.store) fun q hq =>
        get q (cover_mem.2 ⟨r, ver, mem, .inr ⟨d, g, hf, content, hq⟩⟩)
      rw [Option.bind_some, Option.bind_some, eq]

theorem PlacesNamed.settled (rooted : S.formalsRooted = true) (cover : CoversUnder σ S a v)
    (entry : b.entry = a.entry) (place : b.place = a.place) (kept : Untouched σ S v a b)
    (valid : ∀ r ver p, (r, ver) ∈ S.roots → referentBinding r = none → a.place r = some p →
      σ.refValid b.history p.root = true → σ.refValid a.history p.root = true)
    {A : Place → σ.Ty → Prop} (alive : AliveNumbers S v a A) (n : PlacesNamed S v a) :
    PlacesNamed S v b := by
  intro r x hx known ref p at_ live t one g held
  have mem : (r, x) ∈ S.roots := hx
  have clean : (S.formal? r).isSome = true ∨ (referentBinding r).isSome = true → False := by
    intro special
    cases ht : S.tyOf x with
    | none => rw [ht] at ref; cases ref
    | some ty =>
      rw [ht, Option.bind_some] at ref
      rw [alive.clean r x ty mem special ht ref] at known
      cases known
  have plain : S.formal? r = none := by
    cases h : S.formal? r with
    | none => rfl
    | some _ => exact (clean (.inl (by rw [h]; rfl))).elim
  have own : referentBinding r = none := by
    cases h : referentBinding r with
    | none => rfl
    | some _ => exact (clean (.inr (by rw [h]; rfl))).elim
  rw [place] at at_
  have inside : p ∈ coverPlaces σ S v a := cover_mem.2 ⟨r, x, mem, .inl ⟨plain, at_⟩⟩
  have get := (sameHeld_eq (List.all_eq_true.1 kept.1 p inside)).trans held
  have move : ∀ {y : String} {k : Held} {ls : List HeaderLoc},
      NamedReference S v a y t.root k ls → NamedReference S v b y t.root k ls := by
    rintro y k ls ⟨ev, ver, names⟩
    refine ⟨ev, ver, ?_⟩
    rw [root_untouched rooted cover entry place kept (mem_of_lookup _ ver)]
    exact names
  refine (n r x hx known ref p at_ (valid r x p mem own at_ live) t one g get).map rfl ?_
  rintro ⟨own, level, source⟩
  refine ⟨move own, level, fun y below cap => ?_⟩
  obtain ⟨k, has, value, some_, under, names⟩ := source y below cap
  exact ⟨k, has, value, some_, under, move names⟩

/-- The settlement obligation of the run induction. The invariant of
the reference selection proof excludes synthetic roots as holders. -/
theorem settled_holds {R : Reader} {src : SourceProgram} (know : FormalsApart.RunsKnown R src)
    {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {p : SPt}
    {a b : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (trace : R.Traced src s act ms p a inputs)
    (settled : Settles (R.symbolic src) (R.derives src) p inputs a b) (valid : R.ValidFrom src act p a b)
    (took : b.took = a.took) (read : ∃ m prior f, f.readAct = act ∧ b = R.reading src m prior s f)
    (lasts : HoldsInState R src (fun st v a => NumberLasts st v a []) p a inputs)
    (was : HoldsInState R src PlacesNamed p a inputs) : HoldsInState R src PlacesNamed p b inputs := by
  intro st state v holds cover
  obtain ⟨entry, place, kept⟩ := settled
  obtain ⟨_, v0, state', holds0, cover0⟩ := know.covered p a inputs (traced_run trace)
  rw [state] at state'
  cases state'
  have rooted := rooted_at know.formed state
  have before := (covers_before (know.states p st state) rooted entry place took cover0
    (kept st state v0 holds0 cover0) cover).1
  obtain ⟨_, alive, _⟩ := lasts st state v holds before
  refine PlacesNamed.settled rooted before entry place (kept st state v holds before) ?_ alive
    (was st state v holds before)
  intro r ver q mem own at_ still
  obtain ⟨m, prior, f, rfl, rfl⟩ := read
  have here : (R.reading src m prior s f).place r = some (Place.binding f.readAct r) := by
    show placesAt _ _ _ _ r = _
    unfold placesAt
    rw [own]
  rw [place, at_] at here
  obtain rfl := Option.some.inj here
  exact valid st state (r, ver) mem still

end Kernel.DescribeProof.SavedPlaces
