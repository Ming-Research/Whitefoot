module

public import Whitefoot.DescribeProof.Expressions.InstanceGiven
public import Whitefoot.SafetyProof.HostRelocation
public import Whitefoot.SafetyProof.HostDestinations

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

section
variable {σ : StateSetting} {sig : EntrySig σ} {hs : List Held}

/-- The parameter at this ordinal supplies the selected address for a
write in the actual declaration. Empty ranges contribute no address. -/
def HostWriteAt (σ : StateSetting) (sig : EntrySig σ) (hs : List Held)
    (i : Nat) (p : Place) : Prop :=
  ∃ (x : String) (ty : σ.Ty) (h : Held) (es : List Place), sig.params[i]? = some (x, ty, true) ∧
    x ∈ (σ.rowWrites sig.fn).map Prod.fst ∧ hs[i]? = some h ∧
    h.targets = some es ∧ p ∈ es

private theorem writeAt {args ps params targets}
    (passed : HostPassed σ sig args ps params targets) (actual : params.map (·.held) = hs)
    {p : Place} (mem : p ∈ ps) : ∃ i, HostWriteAt σ sig hs i p := by
  obtain ⟨types, _, _, selected, rfl⟩ := passed
  obtain ⟨⟨q, ty⟩, here, eq⟩ := List.mem_map.mp mem
  change q = p at eq
  subst p
  obtain ⟨_, atIndex⟩ := List.mem_iff_getElem?.mp here
  obtain ⟨_, x, i, e, es, _, _, row, arg, found, held, elem, _, _⟩ :=
    hostTargetAt selected atIndex
  have name : e.name = x := by simpa using List.find?_some found
  refine ⟨i, x, e.ty, e.held, es, ?_, List.mem_iff_getElem?.mpr ⟨_, row⟩, ?_, held,
    List.mem_iff_getElem?.mpr ⟨_, elem⟩⟩
  · simp [← types, arg, name, held]
  · rw [← actual, List.getElem?_map, arg]
    rfl

private theorem sameArgument {i : Nat} {p q : Place}
    (a : HostWriteAt σ sig hs i p) (b : HostWriteAt σ sig hs i q)
    (slots : ∀ base es keys, hs[i]? = some (.range base es keys) → SlotsOf base es)
    (cover : p.covers q = true) : p = q := by
  obtain ⟨_, _, h, es, _, _, atA, sel, hp⟩ := a
  obtain ⟨_, _, g, fs, _, _, atB, other, hq⟩ := b
  have same := Option.some.inj (atB.symm.trans atA)
  subst g
  have equal := Option.some.inj (other.symm.trans sel)
  subst fs
  cases h with
  | owned => cases sel
  | ref =>
    cases sel
    exact (List.mem_singleton.mp hp).trans (List.mem_singleton.mp hq).symm
  | range base xs keys =>
    cases sel
    exact sameRangeCover (slots base _ keys atA) hp hq cover

theorem hostWriteOrder {args ps params targets}
    (passed : HostPassed σ sig args ps params targets) (actual : params.map (·.held) = hs)
    (slots : ∀ (i : Nat) base es keys, hs[i]? = some (.range base es keys) → SlotsOf base es)
    (apart : ∀ i j p q, i ≠ j → HostWriteAt σ sig hs i p → HostWriteAt σ sig hs j q →
      p.overlaps q = false) :
    ps.Pairwise fun p q => p.covers q = true → p = q := by
  refine List.pairwise_iff_getElem.mpr fun _ _ hp hq _ cover => ?_
  obtain ⟨i, a⟩ := writeAt passed actual (List.getElem_mem hp)
  obtain ⟨j, b⟩ := writeAt passed actual (List.getElem_mem hq)
  by_cases eq : i = j
  · subst j
    exact sameArgument a b (slots i) cover
  · rw [(StorePut.not_covers_of_overlaps (apart i j _ _ eq a b)).1] at cover
    cases cover
end

/-- A member changes the home of a binding uniformly below a range
base. Slot numbers survive even when two homes coincide. -/
theorem relocatedSlots (w : MemberAt) (act : ActId) {hs : List Held}
    (shape : ∀ h ∈ hs, ∀ r : Root, rangeHeldOk (r, h) = true)
    (i : Nat) (base : RunBase) (es keys : List Place)
    (atIndex : (hs.map (w.held act))[i]? = some (.range base es keys)) :
    SlotsOf base es := by
  obtain ⟨h, mem, eq⟩ := List.mem_map.mp (List.mem_iff_getElem?.mpr ⟨i, atIndex⟩)
  cases h with
  | owned | ref => cases eq
  | range b xs ks =>
    cases eq
    have slots := (ov_range_ok (shape _ mem b.root)).1
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨n, rfl⟩ := slots q hq
    refine ⟨n, ?_⟩
    change w.place act (b.toPlace.below [Layout.slots, n]) =
      (w.place act b.toPlace).below [Layout.slots, n]
    generalize b.toPlace = u
    obtain ⟨root, path⟩ := u
    cases root <;> simp only [MemberAt.place, Place.below] <;> split <;> rfl

/-- The nonwaiting case of the member control after inversion of enterTarget.
The storage obligations concern the captured operands at the cut. They
do not depend on equality of any consumed value with a later reading. -/
theorem Edge.hostFromInstance
    {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m u b : Machine SourcePt} {s y : StrandId} {k : MemberKey}
    {child : Strand SourcePt} {f : Frame SourcePt}
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    {caller e target ts fn writes hs xs}
    (inst : instanceOf? (R.params src) (R.source src) caller none e = some (target, ts))
    (kind : target.kind = .host fn writes false)
    (pass : passArgs target.params hs = .ok xs)
    (w : MemberAt) {dest : Place} {q : SourcePt} {args ps t events}
    (values : (hs.filterMap fun | .owned v => some v | _ => none) = args)
    (mapped : (writes.flatMap fun x =>
      (((boundArgs (referencesOf target.params) xs).lookup x).bind (·.targets)).getD []).map
        (w.place f.act) = ps)
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act) b.store
      (.finish (.host fn args false (w.place f.act dest) ps q)) t events)
    (last : ∀ sig ty written, R.declaration src target.name = some (sig, ty, written) →
      ∀ v, typedHeld (R.setting src) (.owned v) ty = true →
        Writable t child.writes (child.reached (w.place f.act dest)) (.owned v))
    (initial : ∀ sig ty written d, R.declaration src target.name = some (sig, ty, written) →
      (R.stateParams src).declared target.name = some d →
      DeclarationAgrees R src target sig ty written d →
      ∀ (params : List (RootEntry (R.setting src).toRelSetting)) targets,
      params.map (·.held) = hs.map (w.held f.act) →
      HostPassed (R.setting src) sig args ps params targets →
      ∀ x ∈ targets, ∀ v, typedHeld (R.setting src) (.owned v) x.2 = true →
        Writable t child.writes (child.reached x.1) (.owned v))
    (keep : ∀ p ∈ ps, p.covers (w.place f.act dest) = true → p = w.place f.act dest)
    (shape : ∀ h ∈ hs, ∀ r : Root, rangeHeldOk (r, h) = true)
    (apart : ∀ sig ty written, R.declaration src target.name = some (sig, ty, written) →
      ∀ i j p r, i ≠ j → HostWriteAt (R.setting src) sig (hs.map (w.held f.act)) i p →
        HostWriteAt (R.setting src) sig (hs.map (w.held f.act)) j r → p.overlaps r = false) :
    CutOperands R src child f t (.finish (.host fn args false (w.place f.act dest) ps q)) := by
  obtain ⟨offset, found⟩ := DescribeProof.CallTaken.instance_target inst
  apply edge.hostOperands lookup frames path decls agree found kind
  intro sig ty written d declared state ag
  obtain ⟨params, targets, passed, actual⟩ := hostPassedOfBindings ag kind f.act pass
  obtain ⟨moved, held⟩ := HostRelocation.passed w f.act passed actual
  subst args
  subst ps
  exact ⟨_, _, moved, edge.hostSlots names lookup path moved.2.2.2.2
    (last sig ty written declared) (initial sig ty written d declared state ag _ _ held moved)
    keep (hostWriteOrder moved held (relocatedSlots w f.act shape)
      (apart sig ty written declared))⟩

#print axioms hostWriteOrder
#print axioms Edge.hostFromInstance

end Kernel.MemberEntry
