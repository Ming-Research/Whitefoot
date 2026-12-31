module

public import Whitefoot.StateProof.CallWrites

/-!
# Parts exposed by a returning call

A root observed as a whole already agrees at every path, including
ones the caller will see only after the call. For a projection the empty
path observes its elements separately, so retain that case.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites StateProof.Iterations

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a b : ArrivalAt σ}
  {ws : List (String × Place)}

private theorem part_alike {x y : Option Owned} {part : ObservedPart} (h : Alike x y part) :
    partAlike x y part = true := by
  unfold partAlike
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun i hi => ?_, ?_⟩
  · apply beq_iff_eq.mpr
    refine h.1 _ (List.take_prefix i part.path) fun _ eq => ?_
    have lt := List.mem_range.mp hi
    have len := congrArg List.length eq
    rw [List.length_take] at len
    omega
  · cases look : part.lookup with
    | some pair =>
      obtain ⟨z, k⟩ := pair
      exact beq_iff_eq.mpr (h.2.2 z k look)
    | none =>
      dsimp only
      cases mark : part.prefixOnly with
      | true => exact beq_iff_eq.mpr (h.1 _ (List.prefix_refl _) fun e => not_marked look e)
      | false => exact decide_eq_true (h.2.1 look mark)

theorem whole_observed {d : FormalReads} {memo : List (String × Option Held)} {entry now : Store}
    {r ver : String} {p : Place} {c : Held} {ty : σ.Ty}
    (F : FormalParts st d memo entry now r ver p c ty) (plain : d.mode.isSome = false)
    (whole : [] ∈ d.regions σ (frozenIndex st entry memo d) false) :
    contentValue memo ver = captureContents now c := by
  have eq := (region_agrees whole F.agree F.typed).1
  rw [plain, observe_nil, observe_nil] at eq
  exact congrArg ObservedPart.value (List.cons.inj eq).1.symm

/-- The comparison still needed where the version differs and the region
does not observe the whole value. Positions use the caller's frozen inputs. -/
def PartialObservations (st : State σ) (v : SValuation) (a b : ArrivalAt σ)
    (ws : List (String × Place)) : Prop :=
  ∀ r ver, (r, ver) ∈ st.roots → ∀ d, st.formal? r = some d →
    (∃ z, (r, z) ∈ ws) → ∀ p c ty,
    FormalParts st d (evalAll σ v st) a.entry a.store r ver p c ty →
    contentValue (evalAll σ v st) ver ≠ captureContents a.store c →
    (d.mode.isSome = false → [] ∉ d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false) →
    ∀ part ∈ observed st d (evalAll σ v st) a.entry ty (captureContents b.store c),
      ∀ z, physicalObservation c part = some z → (∀ q, (r, q) ∈ ws → q.covers z ≠ true) →
        Alike (contentValue (evalAll σ v st) ver) (captureContents a.store c) part

theorem shown_alike (laws : StateLaws σ) (cov : CoversUnder σ st a v)
    (rooted : st.formalsRooted = true) (parts : PartialObservations st v a b ws) :
    shownAlike σ st v a b ws = true := by
  apply List.all_eq_true.mpr
  rintro ⟨r, ver⟩ hm
  dsimp only
  cases hf : st.formal? r with
  | none => rfl
  | some d =>
    rw [Option.all_some, Bool.or_eq_true]
    cases any : ws.any (fun w => w.1 == r) with
    | false => exact .inl rfl
    | true =>
      right
      obtain ⟨⟨x, y⟩, hy, same⟩ := List.any_eq_true.mp any
      have eq : x = r := beq_iff_eq.mp same
      subst x
      obtain ⟨p, _, agree⟩ := cov.2.2.2.1 (r, ver) hm
      unfold RootAgreement at agree
      rw [hf] at agree
      obtain ⟨c, ty, F⟩ := formalParts_of laws agree
      obtain ⟨cap, idx⟩ := formal_frame cov rooted hm hf F
      rw [cap, F.verTy]
      dsimp only
      apply List.all_eq_true.mpr
      intro part hp
      cases hz : physicalObservation c part with
      | none => rfl
      | some z =>
        rw [Option.all_some, Bool.or_eq_true]
        by_cases covered : ∃ q, (r, q) ∈ ws ∧ q.covers z = true
        · obtain ⟨q, hq, over⟩ := covered
          exact .inl (List.any_eq_true.mpr ⟨(r, q), hq, by simp [over]⟩)
        right
        apply part_alike
        by_cases equal : contentValue (evalAll σ v st) ver = captureContents a.store c
        · rw [equal]
          exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
        refine parts r ver hm d hf ⟨y, hy⟩ p c ty F equal
          (fun plain whole => equal (whole_observed F plain whole)) part ?_ z hz
          (fun q hq over => covered ⟨q, hq, over⟩)
        unfold observed observedEach at hp ⊢
        rw [idx] at hp
        exact hp

end Kernel.DescribeProof.Returns
