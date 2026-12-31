module

public import Whitefoot.SafetyProof.FirstControl
public import Whitefoot.SafetyProof.LaunchCopies
public import Whitefoot.CallProof.Standing
public import Whitefoot.SourceNames
public import Whitefoot.PremiseFormsProof

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

/-- Only an external activation needs a liveness argument. An actual
source launch redirects a whole binding to another whole binding. -/
def ExternalLive (t : Store) (child : Strand SourcePt) (dest : Place) : Prop :=
  ∀ a name, child.reached dest = Place.binding a name → a ≠ (child.id, 0) → a ∈ t.acts

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Launch.Entries SourcePt}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

private theorem starterActive (L : MemberLaunch code env ms p j st g es cs q y k) :
    g.act ∈ (ms j).store.acts := by
  obtain ⟨_, _, _, ready⟩ := L.running
  have here : g.act ∈ framed st :=
    mem_framed.mpr ⟨g, by rw [ready.frames]; exact List.mem_cons_self, rfl⟩
  exact (FrameReach.struct_reaches L.begins.begins.running.1).alive st
    (List.mem_of_find?_eq_some ready.lookup) _ (List.mem_append_left _ here)

private theorem installedActive
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    {a : ActId} (old : a ∈ (ms j).store.acts) : a ∈ (ms (j+1)).store.acts := by
  have apart : ∀ i, i < es.length → ∀ name : String,
      (Place.binding a "").root ≠ .binding (g.origin ++ [((ms j).counts g.origin).started + i], 0) name := by
    intro i hi name eq
    change Root.binding a "" = _ at eq
    have fresh := (batch.batch.installed.entry i _ (List.getElem?_eq_getElem hi)).2.1
    exact fresh ((Root.binding.inj eq).1 ▸ old)
  have same := (batch.batch.installed.agrees _ apart).1
  have now := same.symm.trans (FirstAccess.binding_there old "")
  simpa [Store.placeExists, Store.rootExists, Place.binding] using now

/-- Before the child's own redirects, a name is local or came through
the starter's visible names. A captured reference stays local. -/
private theorem originalHome {own : ActId} {pt : SourcePt} {dest : Place}
    (names : LaunchNames g pt)
    (target : ∃ x, dest = Place.binding own x ∨ ∃ w : MemberAt,
      pt.caller = some (.member w) ∧ dest = Place.binding (w.home own x) x) :
    ∃ a x, dest = Place.binding a x ∧
      (a = own ∨ a = g.act ∨ ∃ w, g.point.inside = some w ∧ ∃ n, a = w.home g.act n) := by
  rcases target with ⟨x, rfl | ⟨w, caller, rfl⟩⟩
  · exact ⟨_, _, rfl, .inl rfl⟩
  refine ⟨_, _, rfl, ?_⟩
  unfold MemberAt.home
  split
  · exact .inl rfl
  cases found : w.seen.lookup x with
  | none => exact .inl rfl
  | some a =>
    obtain ⟨ns, table⟩ := names w caller
    obtain ⟨pair, mem, eq⟩ := SourceNames.lookup_mem found
    rw [table] at mem
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp mem
    change homeIn g.point.inside g.act n = a at eq
    subst a
    unfold homeIn
    cases outer : g.point.inside with
    | none => exact .inr (.inl rfl)
    | some z => exact .inr (.inr ⟨z, rfl, n, rfl⟩)

/-- The only older activations needed are those named by the starter's
enclosing member and its inherited redirect table. Both checks concern
the machine before launch, independently of the child's execution. -/
theorem launchDestination (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (formed : SitesFormed code.code)
    (lookup : (ms (j+1)).strand? y = some child) (frames : child.frames = [f])
    {row : Row SourcePt} {t : Store} {events : List RowEvent} {dest : Place}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row t events)
    (target : ∃ x, dest = Place.binding f.act x ∨ ∃ w : MemberAt,
      f.point.caller = some (.member w) ∧ dest = Place.binding (w.home f.act x) x)
    (outer : ∀ w, g.point.inside = some w → ∀ n, w.home g.act n ∈ (ms j).store.acts)
    (prior : ∀ e ∈ st.redirect, ∀ a n, e.2.root = .binding a n → a ∈ (ms j).store.acts) :
    ExternalLive t child dest := by
  have found := (batch.batch.children k.index _ (List.getElem?_eq_getElem L.index)).2
  rw [← L.id] at found
  have same := Option.some.inj (lookup.symm.trans found)
  have id := strand?_id lookup
  rw [same] at frames
  have frame := (List.cons.inj frames).1
  have point : (es[k.index]'L.index).1 = f.point := congrArg Frame.point frame
  have act : f.act = (y, 0) := by rw [L.id, ← frame]; rfl
  have names := launchNames formed batch _ (List.getElem_mem L.index)
  rw [point] at names
  intro a n eq other
  rw [id] at other
  suffices old : a ∈ (ms j).store.acts by
    exact path.keeps (Q := fun z => a ∈ z.acts) (installedActive batch old) fun move h => by
      rw [RowFormedStep.advance_acts move]
      exact h
  unfold Strand.reached Place.redirectBy at eq
  rw [Strand.reach_redirect] at eq
  cases hit : child.redirect.find? (fun (c, _) => c.covers dest) with
  | none =>
    rw [hit] at eq
    obtain ⟨b, x, place, from_⟩ := originalHome names target
    have roots : Root.binding b x = Root.binding a n := congrArg Place.root (place.symm.trans eq)
    have equal := (Root.binding.inj roots).1
    subst b
    rcases from_ with local_ | rfl | ⟨w, inside, z, rfl⟩
    · exact (other (local_.trans act)).elim
    · exact starterActive L
    · exact outer w inside z
  | some pair =>
    obtain ⟨cell, dst⟩ := pair
    rw [hit] at eq
    have root : dst.root = .binding a n := congrArg Place.root eq
    have mem := List.mem_of_find?_eq_some hit
    rw [same] at mem
    change (cell, dst) ∈ JoinProtection.layer
      (g.origin ++ [((ms j).counts g.origin).started + k.index]) cs ++ st.reach.redirect at mem
    rw [← L.id, Strand.reach_redirect] at mem
    rcases List.mem_append.mp mem with fresh | inherited
    · obtain ⟨i, _, entry⟩ := JoinProtection.inLayer.mp fresh
      rw [(Prod.mk.inj entry).2] at root
      have roots : Root.binding (y, 0) (copyName i) = .binding a n := root
      exact (other (Root.binding.inj roots).1.symm).elim
    · exact prior _ inherited a n root

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.launchDestination
