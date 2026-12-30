import Whitefoot.DescribeProof.Expressions.ExchangeLocated
import Whitefoot.DescribeProof.Expressions.PlaceCuts
import Whitefoot.DescribeProof.Expressions.ReadsFound

/-!
# The first operand across a consumption in the second [OP-11]

A subscript may take a binding. The first read witnesses that its own
root survived, and the evaluated subscripts keep their names and values.
-/

namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs RootTypes

variable {σ : StateSetting}

/-- Every prefix used to check existence is in the one surviving root. -/
theorem Emptied.exists_before {s t : Store} (h : Emptied s t) {p : Place}
    (root : (t.root? p.root).isSome = true) (exists_ : t.placeExists p = true) :
    s.placeExists p = true := by
  have same : t.rootExists p.root = s.rootExists p.root := by
    cases p.root <;> simp [Store.rootExists, h.acts]
  unfold Store.placeExists Store.holds at exists_
  simp only [same, h.same root] at exists_
  exact exists_

private theorem ordinary_root {S : State σ} {v : SValuation} {r : String} {base p : Place} {path : SPath}
    (own : S.formal? r = none) (at_ : v.place r = some base)
    (named : placeUnder σ S v r path = some p) : p.root = base.root := by
  obtain ⟨ver, hv⟩ := Writes.placeAtPath_root named
  unfold placeUnder placeAtPath at named
  rw [at_, hv] at named
  dsimp only at named
  rw [unprojected own] at named
  dsimp only at named
  split at named
  · cases named; rfl
  · dsimp only at named
    split at named
    · obtain ⟨⟨_, _⟩, _, last⟩ := Option.bind_eq_some_iff.1 named
      dsimp only at last
      split at last <;> cases last
      rfl
    · cases named

/-- A changed version would mean this binding was taken, but it still
has a value. No assumption that the offsets were quiet is needed. -/
theorem ordinary_after_operand {act : ActId} {S T : State σ} {s t : Store} {v w : SValuation}
    (after : AfterTaken act S T s t v w) {r : String} {p : Place} {path : SPath}
    (own : S.formal? r = none) (own' : T.formal? r = none)
    (named : placeUnder σ S v r path = some p) (there : (t.root? p.root).isSome = true) :
    placeUnder σ T w r path = some p := by
  have same : T.rootVer r = S.rootVer r := by
    rcases after.roots r with eq | ⟨gone, _, at_⟩
    · exact eq
    · rw [ordinary_root own at_ named, gone] at there
      cases there
  have h := after.carried
  obtain ⟨known, has_⟩ := known_subscripts (placeUnder_indexed named)
  obtain ⟨ver, hv⟩ := Writes.placeAtPath_root named
  have canon : path.canonical T.canon = path.canonical S.canon :=
    canonical_alike path fun y mem => h.names y (known y mem)
  have idx : ∀ u ty, walkPath σ (intIn (evalAll σ w T)) u ty (path.canonical S.canon) =
      walkPath σ (intIn (evalAll σ v S)) u ty (path.canonical S.canon) :=
    fun u ty => walkPath_congr u ty _ fun y mem => by
      rw [intIn_index, intIn_index]
      exact h.index (has_ y mem)
  rw [placeUnder_eq] at named ⊢
  rw [canon, h.place, same]
  cases at_ : v.place r with
  | none => rw [at_] at named; cases named
  | some base =>
    rw [at_, hv] at named
    rw [hv]
    dsimp only at named ⊢
    rw [unprojected own] at named
    rw [unprojected own']
    dsimp only at named ⊢
    split at named
    · next empty => rw [ite_eq_left empty]; exact named
    · next steps =>
      rw [ite_eq_right steps, h.content (h.version hv), h.type (h.version hv)]
      split at named
      · next u ty content type =>
        rw [content, type]
        dsimp only
        rw [idx]
        exact named
      · cases named

/-- The first operand when it is reached directly from a binding. -/
theorem exchange_direct {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn}
    {rd : ActReads (R.setting src)} {pos : SPos} {written : Tree → Tree}
    {K : Walking (R.setting src) SourcePt f.readAct False}
    (given : OperandPremises env start received m prior s f K fn rd pos written)
    {depth : Nat} {first second : Tree} {left right : String} {l r : PlaceAt}
    {as bs rest : List (Act (R.setting src))} {i : Act (R.setting src)}
    (firstActs : placeActs rd left depth first = some (as, l))
    (secondActs : placeActs rd right depth second = some (bs, r))
    (read : l.reading left = some i) (direct : l.through = none)
    {st : State (R.setting src)} {a b c : ArrivalAt (R.setting src)} {held mid out : SValuation → Prop}
    {acc es es' : List RowEvent} {p q : Place} {ks ks' : List Place} {next : Row SourcePt}
    (loc : Located R src m prior s f strand l r as bs (i :: rest) st a b c held mid out acc es es' p q ks ks' next)
    (placed : NamesPlaced rd.names f.readAct ((st.applyAll as).applyAll bs) c out)
    (exists_ : c.store.placeExists p = true) {x : Owned} (got : c.store.get? p = some (.owned x))
    {v : SValuation} (hv : out v) (cover : CoversUnder (R.setting src) ((st.applyAll as).applyAll bs) c v) :
    l.Is ((st.applyAll as).applyAll bs) c v p := by
  obtain ⟨_, _, h⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  obtain ⟨wf, formed, last, formal, _, u, hu, before, _, after⟩ :=
    operands_after given loc.edge.on loc.second ((operands_empty rd depth).place _ _ _ secondActs) placed hv cover
  have fi := (Bool.and_eq_true_iff.mp last).1
  have there := owned_root (owned_of_get got)
  have used : l.InUse (st.applyAll as) (bs ++ i :: rest) := by
    obtain ⟨path, goes, mem⟩ := reading_goes read
    refine ⟨fun _ root hr => ?_, .inr ⟨i, List.mem_append_right _ List.mem_cons_self, path, mem,
      [], by rw [goes, List.append_nil]⟩, fun _ _ through => by rw [direct] at through; cases through⟩
    simp only [PlaceAt.reading, hr, Option.some.injEq] at read
    subst i
    simp only [Act.formedIn, Bool.and_eq_true] at fi
    have capture := fi.1.2
    unfold State.capturePath at capture
    obtain ⟨_, type⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.mp capture).1
    obtain ⟨_, _, ver, ty, _⟩ := versionType_spec type
    obtain ⟨_, ver', _⟩ := rootTyOf_ver (rootTyOf_back h.laws (wellFormed_iff.1 wf) formed
      (Formed.place_rootless secondActs) (rootTyOf_some ver ty))
    rw [ver']
    rfl
  have found := (loc.refersFirst u hu before p ks rfl).1 (after.store.exists_before there exists_) used
  rcases found with storage | ⟨_, _, _, _, _, _, through, _⟩
  · refine ⟨fun root hr => ?_, fun _ through => by rw [direct] at through; cases through⟩
    obtain ⟨_, scope⟩ := direct_root firstActs direct hr
    have own := (loc.edge.on.named h.accepts h.reads h.laws given.fn_ listed scope).1
    obtain ⟨named, binding⟩ := storage.1 root hr
    exact ⟨ordinary_after_operand after own ((formal root).trans own) named there, binding⟩
  · rw [direct] at through
    cases through

end Kernel.DescribeProof
