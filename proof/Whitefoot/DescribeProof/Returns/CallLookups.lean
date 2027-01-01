module

public import Whitefoot.DescribeProof.Returns.Lookup

/-! # Locate the length write behind a lookup at argument evaluation -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

open StateProof RootsMade FormalsApart OwnWriteApart StateProof.UnderRow CallWriteApart

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {entryStart : EntryStart}
  {received : entryStart.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy}
  {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy} {st0 : State (R.setting src)}
  {a : ArrivalAt (R.setting src)} {before after : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)} {held : SValuation → Prop} {v : SValuation}

open StateProof.CallWrites

/-- Only an actual parameter write to the length word can cover a
lookup through another root. Retain the resolved comparison and the
standing prefix in the machine store for the window comparison. -/
theorem crossings_at_arguments (K : RowFacts R w permits src env entryStart received m prior s f i j body fn b n o rt)
    (outside : EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct)
    {start : SPt} (into : SymCode.into (R.symbolic src) start = .continuation (SPt.of f.point) before info after)
    (state : R.stateAt src (SPt.of f.point) = some st0)
    (on : OnEdge R src m prior s f [] (st0.applyAll before) a held)
    (hv : held v) (cover : CoversUnder (R.setting src) (st0.applyAll before) a v)
    {finish : ArrivalAt (R.setting src)}
    (lengths : letI := R.bodyTypes src
      ∀ z ∈ callPlaces (R.setting src) (st0.applyAll before) info v a.store,
      ∀ d0, (st0.applyAll before).formal? z.1 = some d0 →
      UnderRow.Placed fn.boundary o (w.callVal m f) m.store f.act d0.parameter z.2 →
      ∀ d : FormalReads, d0.parameter ≠ d.parameter →
      ∀ (base : Place) (ts : List (StepR R.BodyTy)) (k : Nat) (step : StepR R.BodyTy)
        (idx : Int) (write : Bool) (code : CodePath),
      z.2 = base.below [Layout.len] →
      (write, code) ∈ comparedCovers fn.boundary →
      o.resolve code = some (.path ⟨.refParam d.parameter, ts⟩) →
      ∀ u x, RegionReads.FromTyped (R.cells src) u x ts →
      (⟨.refParam d.parameter, ts.take k⟩ : RPlace R.BodyTy).Stands (R.cells src)
        (w.callVal m f) m.store f.act (.one base) →
      ts[k]? = some step → PlacesSeen.LookupPosition (R.cells src) (w.callVal m f) step idx →
      ∃ old now, wordAt a.store base Layout.len = some old ∧ wordAt finish.store base Layout.len = some now ∧
        (old ≠ now → lengthAdmits (ownedAt a.store (base.below [Layout.len])) idx =
          lengthAdmits (ownedAt finish.store (base.below [Layout.len])) idx)) :
    LookupCrossings (st0.applyAll before) a finish
      (callPlaces (R.setting src) (st0.applyAll before) info v a.store) := by
  letI := R.bodyTypes src
  intro r ver d c ty mem hd cap ht part hp p loc idx bit look z hz different over
  have rooted := formed_roots (call_formed K.premises.accepts K.premises.reads into state).1
  obtain ⟨wf, _, sep, t, _, _, trail⟩ := trail_on K outside on ⟨v, hv⟩
  obtain ⟨ver0, p0, mem0, hver0, hp0, root⟩ := place_root K.premises.laws cover hz
  obtain ⟨ty', _, _, c', _, ht', F, content, under, _⟩ := formal_at K on cover rooted mem hd (trail.at_ mem hd)
  have eq : c = c' := Option.some.inj (cap.symm.trans F.held)
  subst c'
  obtain rfl := Option.some.inj (ht'.symm.trans ht)
  have physical := (physical_placeOf c part).trans loc
  cases hd0 : (st0.applyAll before).formal? z.1 with
  | none =>
    obtain ⟨q, hq, _⟩ := cover.2.2.2.1 (r, ver) mem
    have hq : a.place r = some q := hq
    have ne := sep.roots z.1 ⟨ver0, mem0⟩ ((Iterations.formal?_known wf z.1).symm.trans hd0)
      p0 hp0 r ⟨ver, mem⟩ (by rw [← Iterations.formal?_known wf, hd]; rfl) q hq
    obtain ⟨e, he, ep⟩ := physical_root physical
    exact (ne (root.symm.trans ((ov_covers_iff.mp over).1.symm.trans (ep.trans (under e he q hq))))).elim
  | some d0 =>
    obtain ⟨writable, auth⟩ := call_written K into state on hv cover hz hd0
    have there : ∀ c : Place, c.root = z.2.root →
        RowEdit.addressTy (R.cells src) t rt c = RowEdit.addressTy (R.cells src) a.store rt c := fun c eq =>
      RowOperands.addressTy_congr (by rw [eq, root]; exact trail.at_ mem0 hd0 p0 hp0) rfl
    have writable : CallWritable (R.cells src) rt t z.2 := by
      rcases writable with typed | ⟨c, u, e, addr, elem, eq⟩
      · exact .inl (by rw [there _ rfl]; exact typed)
      · exact .inr ⟨c, u, e, by rw [there c (by rw [eq]; rfl)]; exact addr, elem, eq⟩
    obtain ⟨ty0, _, _, _, _, hty0, F0, content0, _⟩ := formal_at K on cover rooted mem0 hd0 (trail.at_ mem0 hd0)
    have source : UnderRow.Placed fn.boundary o (w.callVal m f) m.store f.act d0.parameter z.2 := by
      refine placed_of_attributed (step := false) K.node.lawful K.node.cells trail.wrote F0 K.node.whole K.node.below trail.since
        hd0 hver0 hty0 ?_
      rw [attributed_at (a := a) (b := { a with store := t }) hd0 F0.held F0.held rfl rfl content0]
      exact auth
    have ne : d0.parameter ≠ d.parameter := by
      intro eq
      apply different
      rw [sep.named r d (by rw [← Iterations.formal?_known wf]; exact hd),
        sep.named z.1 d0 (by rw [← Iterations.formal?_known wf]; exact hd0), eq]
    rw [← content] at hp
    rcases formal_call_observation K.node.lawful K.node.cells trail.wrote F K.node.whole K.node.below
        trail.since writable ne source hp physical with
      spared | ⟨base, ts, k, step, _, i', flag, write, code, word, listed, res, path, stands, atStep, _, seen, pos⟩
    · exact absurd over (by rw [spared.1]; decide)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (seen.symm.trans look))
    obtain ⟨old, now, beforeWord, afterWord, changed⟩ :=
      lengths z hz d0 hd0 source d ne base ts k step _ write code word listed res _ _ path stands atStep pos
    rw [word]
    apply length_agreement beforeWord afterWord
    by_cases same : old = now
    · rw [admission_at_length beforeWord, admission_at_length afterWord, same]
    exact changed same

#print axioms crossings_at_arguments

end Kernel.DescribeProof.Returns
