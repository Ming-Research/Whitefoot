module

public import Whitefoot.ArrivalValues
public import Whitefoot.DescribeProof.ClauseReads.AtHeader

/-! # Reading the comparison of an ownership question at node entry -/

@[expose] public section


namespace Kernel.ArrivalValues

open ClauseReads ClauseRoots RelSubst DescribeProof

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {u : SValuation}

theorem goalReads (st : State σ) (g : Stated) {f : RelFrame σ.toRelSetting}
    (reads : frameReads σ f (st.readsFor [g]) = true) :
    frameReads σ f (Obligation.entails [] g).rootReads = true := by
  apply List.all_eq_true.2
  intro t ht
  exact List.all_eq_true.1 reads t (List.mem_append_right _ (by
    simpa [Obligation.rootReads] using ht))

/-- Take just the valid roots clause of selection, before any act of this
transfer. In particular the valuation belongs to this standing's inputs. -/
theorem selectingAt {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {inputs : SValuation → Prop} {st : State (R.setting src)} {acts : List (Act (R.setting src))}
    (select : SelectsReferences R src env start m prior)
    (standing : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (transfer : (SPt.of f.point, some st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (state : R.stateAt src (SPt.of f.point) = some st)
    (admitted : inputs u) (cover : CoversUnder (R.setting src) st (R.reading src m prior s f) u) :
    Selecting st (R.reading src m prior s f) u := by
  have sel := (select s f.readAct _ _ inputs standing st acts [] acts transfer state rfl _ inputs
    (.nil _ _ _) u admitted cover).2.1
  intro r ver p h ty rty hv formal hp valid hg ht ref _ known
  obtain ⟨q, hq, content, _⟩ := StateProof.HeaderBinder.plain_agrees cover formal hv
  cases Option.some.inj (hq.symm.trans hp)
  exact (sel r ver _ h ty rty (StateProof.mem_of_lookup _ hv) hp valid
    (content.symm.trans hg) ht ref known).1

theorem frame_eq (cover : CoversUnder σ st a u) : a.frameOf st = pointFrame σ st u a := by
  simp only [ArrivalAt.frameOf, pointFrame, ArrivalAt.rootEntry_eq_pointEntry cover]

/-- A source binding and the cell read by its event. -/
structure Cell (st : State σ) (a : ArrivalAt σ) (x r : String) (ty : σ.Ty) (p : Place) (h : Held) : Prop where
  name : st.names.lookup x = some r
  version : ∃ ver, st.rootVer r = some ver ∧ st.tyOf ver = some ty
  place : a.place r = some p
  held : a.store.get? p = some h

variable {x r : String} {ty : σ.Ty} {p : Place} {h : Held}

theorem Cell.lookup (cell : Cell st a x r ty p h) (cover : CoversUnder σ st a u) :
    (a.frameOf st).lookup x = some { name := x, root := p.root, held := h, ty } := by
  obtain ⟨ver, hv, ht⟩ := cell.version
  obtain ⟨q, hq, _, found⟩ := StateProof.HeaderInvariants.point_lookup cover cell.name hv ht
  cases Option.some.inj (hq.symm.trans cell.place)
  rw [frame_eq cover, found, cell.held]
  rfl

/-- A reference operand at this point, with its static target information
and the physical contents supplied by the frame's typing. -/
structure ReferenceCell (st : State σ) (a : ArrivalAt σ) (x r : String) (ty rt : σ.Ty)
    (p : Place) (h : Held) : Prop extends Cell st a x r ty p h where
  ref : σ.referent ty = some rt
  known : ∀ ver, st.rootVer r = some ver → st.placesKnown ver = true
  valid : σ.refValid a.history p.root = true
  count : h.counted
  typed : ReferentThere σ a.store rt h

def RefName (st : State σ) (a : ArrivalAt σ) (x : String) : Prop :=
  ∃ r ty rt p h, ReferenceCell st a x r ty rt p h

def ReadName (st : State σ) (a : ArrivalAt σ) (x : String) : Prop :=
  (∃ r ty p w, Cell st a x r ty p (.owned w)) ∨ RefName st a x

structure Operand (st : State σ) (a : ArrivalAt σ) (t : Term) : Prop where
  now : NoEntry t
  rooted : Rooted (ReadName st a) (RefName st a) [] t

theorem Cell.named (c : Cell st a x r ty p h) : Named st x ty := by
  obtain ⟨ver, hv, ht⟩ := c.version
  exact ⟨r, ver, c.name, hv, ht⟩

theorem ReadName.state (read : ReadName st a x) : StateName st x := by
  rcases read with ⟨_, _, _, _, c⟩ | ⟨_, _, _, _, _, c⟩
  · exact .inl ⟨_, c.named⟩
  · exact .inl ⟨_, c.toCell.named⟩

theorem RefName.state (read : RefName st a x) : StateReference st x := by
  obtain ⟨_, _, _, _, _, c⟩ := read
  exact ⟨_, c.toCell.named, by rw [c.ref]; rfl⟩

theorem ReferenceCell.live {rt : σ.Ty} (c : ReferenceCell st a x r ty rt p h) (through : Bool) :
    RootLive σ st a r through := by
  obtain ⟨v, hv, ht⟩ := c.version
  refine ⟨p, h, c.place, c.held, ?_, fun _ => ⟨c.valid, c.count, v, ty, rt, hv, ht, c.ref, c.typed⟩⟩
  intro v' t h' t' no
  cases Option.some.inj (hv.symm.trans h')
  cases Option.some.inj (ht.symm.trans t')
  rw [c.ref] at no
  contradiction

theorem liveName {through : Bool} (read : ReadName st a x) (ref : through = true → RefName st a x)
    (hn : st.names.lookup x = some r) : RootLive σ st a r through := by
  cases through with
  | true =>
    obtain ⟨_, _, _, _, _, c⟩ := ref rfl
    cases Option.some.inj (c.name.symm.trans hn)
    exact c.live true
  | false =>
    rcases read with ⟨_, _, _, w, c⟩ | ⟨_, _, _, _, _, c⟩
    · cases Option.some.inj (c.name.symm.trans hn)
      exact ⟨_, _, c.place, c.held, fun _ _ _ _ _ => ⟨w, rfl⟩, by simp⟩
    · cases Option.some.inj (c.name.symm.trans hn)
      exact c.live false

structure AtPoint (st : State σ) (a : ArrivalAt σ) (u : SValuation) : Prop where
  laws : StateLaws σ
  counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true
  wf : st.WellFormed = true
  cover : CoversUnder σ st a u
  stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true
  folds : ConstantsInStore σ.toRelSetting (a.frameOf st)
  selecting : Selecting st a u

theorem relationReads (atPt : AtPoint st a u) (r : Rel)
    (over : StatedOver (fun _ => True) (.rel r))
    (rooted : StatedRooted (ReadName st a) (RefName st a) (.rel r)) :
    let o := Obligation.entails [] (.rel r)
    frameReads σ (a.frameOf st) o.rootReads = true ∧ FrameSources σ st u (a.frameOf st) o.readUses := by
  let g := Stated.rel r
  have facts := formed_uses over rooted (by intro c e; cases e)
  have uses : UsesIn st [g] := by
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    refine ⟨fun w hw => ?_, facts.2⟩
    obtain ⟨plain, ⟨name, ref⟩, mem⟩ := facts.1 w hw
    exact ⟨plain, ⟨name.state, fun yes => (ref yes).state⟩, mem⟩
  have ready : RootsReady st a u [g] := by
    constructor
    · intro s hs w hw root hn
      obtain rfl := List.mem_singleton.mp hs
      exact liveName (facts.1 w hw).2.1.1 (facts.1 w hw).2.1.2 hn
    · intro s hs w hw sel root ver t rt q hd hn hv reads ht ref hp hg valid
      obtain rfl := List.mem_singleton.mp hs
      obtain ⟨_, _, _, _, _, c⟩ := (facts.1 w hw).2.1.2 (by rw [sel]; rfl)
      cases Option.some.inj (c.name.symm.trans hn)
      exact atPt.selecting _ _ _ _ _ _ hv (StateProof.formal?_of_name hn) hp valid hg ht ref reads (c.known ver hv)
  obtain ⟨src, reads⟩ := sources_at atPt.laws atPt.counts atPt.wf atPt.cover atPt.stand
    (fun x ty k hx => (atPt.folds x ty k hx).1) uses ready
  dsimp only
  rw [frame_eq atPt.cover]
  refine ⟨goalReads st g reads, ?_⟩
  simpa [Obligation.readUses, g] using StateProof.frameSources_of_covers atPt.cover src

theorem comparisonReads (atPt : AtPoint st a u) (op : Cmp) {l t : Term}
    (left : Operand st a l) (right : Operand st a t) :
    let o := Obligation.entails [] (.rel (.cmp op l t))
    frameReads σ (a.frameOf st) o.rootReads = true ∧ FrameSources σ st u (a.frameOf st) o.readUses :=
  relationReads atPt (.cmp op l t) ⟨⟨left.now, right.now⟩, fun _ _ => trivial⟩ ⟨left.rooted, right.rooted⟩

end Kernel.ArrivalValues
