import Whitefoot.DescribeProof.HeldReferences.Returns
import Whitefoot.DescribeProof.WaysKept.Addresses
import Whitefoot.DescribeProof.WaysKept.CallerContents

/-!
# A surviving reference below a written argument [TYPE-12, REF-2]

The typed value is in the callee's end store. Only its descendant
covered by a write is necessarily copied to the return arrival. Follow
the steps inside the end store before using that equality.
-/

namespace Kernel.WaysKept

open DescribeProof.ReferencesSelect (leads_congr tagsIn_below tagsAt_owned)

variable {σ : StateSetting}

theorem step_typed (laws : StateLaws σ)
    {ty el : σ.Ty} {a c : Owned} {q : Path} (typed : σ.typed a ty = true)
    (step : TypeStep σ a.tag? ty q el) (found : a.at? q = some c) : σ.typed c el = true := by
  cases step with
  | field f i _ field =>
    exact laws.parts (fun _ => none) a ty [.field f] [i] el c typed
      (by simp [walkPath, field, found]) found
  | payload vn f vs i _ variants field tag index =>
    exact laws.parts (fun _ => none) a ty [.payload vn f] [i] el c typed
      (by simp [walkPath, variants, field, tag, index, found]) found
  | slot k _ element => exact laws.slots_typed ty el a c k typed element found
  | entry k _ entry => exact laws.entries_typed ty el a c k typed entry found

/-- A physical path may pass through an occupied slot for which there
is no successful walkPath at the end of the call. -/
theorem path_typed (laws : StateLaws σ)
    {tags : Path → Option Nat} {ty el : σ.Ty} {q : Path} (way : TypeLeads σ tags ty q el)
    {a c : Owned} (agree : tags = tagsIn a) (typed : σ.typed a ty = true)
    (found : a.at? q = some c) : σ.typed c el = true := by
  induction way generalizing a with
  | nil =>
    obtain rfl : a = c := Option.some.inj found
    exact typed
  | cons t q mid _ step _ ih =>
    rw [agree] at step
    rw [ov_at?_append] at found
    obtain ⟨b, here, there⟩ := Option.bind_eq_some_iff.mp found
    exact ih (a := b) (by rw [agree]; exact tagsIn_below here) (step_typed laws typed step here) there

/-- The caller's path needs only the tags above its target. The
argument itself can have changed throughout the call. -/
theorem below_argument (laws : StateLaws σ)
    {s last : Store} {held : Held} (heads : HeadsKept s last held)
    {p q z : Place} {ty el : σ.Ty} {a c : Owned} (mem : z ∈ heldPlaces held)
    (over : q.covers z = true)
    (led : LedFrom σ s p ty q el) (value : ownedAt last p = some a) (typed : σ.typed a ty = true)
    (found : ownedAt last q = some c) : σ.typed c el = true := by
  obtain ⟨path, rfl, way⟩ := led
  have same : TypeLeads σ (tagsAt last p) ty path el := by
    refine leads_congr way fun d pre ne => ?_
    have above : (p.below d).covers (p.below path) = true :=
      ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj p.path).mpr pre⟩
    refine heads.tags _ mem (p.below d) (ov_covers_trans above over) fun same => ne ?_
    have eq := covers_antisymm above (by rw [same]; exact over)
    have paths : p.path ++ d = p.path ++ path := congrArg Place.path eq
    exact List.append_cancel_left paths
  unfold Place.below at found
  rw [StateProof.ownedAt_suffix, value, Option.bind_some] at found
  exact path_typed laws same (tagsAt_owned value) typed found

open DescribeProof DescribeProof.Formed StateProof.Extend

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- A typed path in the state suffices. Where the two addresses
are known in the machine we can instead project the argument's fit
directly, including a read-only word below a map entry. This requires
no inverse of ownType for the intermediate storage types. -/
def ArgumentPath (R : Reader) (src : SourceProgram) (s : Store)
    (p : Place) (tp : (R.setting src).Ty) (q : Place) (el : (R.setting src).Ty) : Prop :=
  LedFrom (R.setting src) s p tp q el ∨
    ∃ rt T U, R.ownType src tp = some T ∧ R.ownType src el = some U ∧
      RowEdit.addressTy (R.cells src) s rt p = some T ∧ RowFormedStep.PlaceAt (R.cells src) s rt U q

theorem ArgumentPath.typed (h : DescribePremises w permits src env start received)
    (law : LawfulCells (R.cells src)) {s last : Store} {held : Held} (heads : HeadsKept s last held)
    {p q : Place} {tp el : (R.setting src).Ty} {a c : Owned} (mem : q ∈ heldPlaces held)
    (over : p.covers q = true) (path : ArgumentPath R src s p tp q el) (value : ownedAt last p = some a)
    (typed : (R.setting src).typed a tp = true) (found : ownedAt last q = some c) :
    (R.setting src).typed c el = true := by
  rcases path with led | ⟨rt, T, U, own, result, address, target⟩
  · exact below_argument h.laws heads mem (ov_covers_refl _) led value typed found
  · have get := StateProof.ownedAt_get value
    rw [h.typed tp T own a] at typed
    have fit : holdsFitExcept (R.cells src) last T p [] = true := by
      simpa [holdsFitExcept, get, exemptUnder, fitsTyExcept, fitsTy] using typed
    obtain ⟨d, read, shape⟩ := ClauseReads.fits_value
      (heads.fit_below mem law over address target fit (StateProof.ownedAt_get found))
    rw [StateProof.ownedAt_get found] at read
    cases read
    exact (h.typed el _ result c).trans shape

open DescribeProof.HeldReferences in
/-- A nonempty row supplies the original argument type, even if
the row writes only a part of the argument. -/
theorem WritesPlace.member {st : State σ} {info : CallInfo σ} {v : SValuation} {a b : ArrivalAt σ}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {A : Place → σ.Ty → Prop} {arg : Held} {t ty : σ.Ty} {d : Place}
    (actual : WritesPlace σ st info v a.store arg t d)
    (back : CallReturned σ st info v a b params result) (refers : σ.referent t = some ty)
    (track : ∀ w ∈ callWrites σ info st.canon, ∀ tg ∈ (st.targetsOf st.nodes.length w.1).filter
      (RefTarget.selected v (evalAll σ v st)), ∀ qs, rowPlaces σ st v a.store w.1 tg w.2 = some qs →
      d ∈ qs → Tracked σ st v a.store A w.1 ∧ st.placesKnown w.1 = true)
    (x : Place × σ.Ty) (hx : x ∈ arg.typedPlaces ty) : A x.1 x.2 := by
  obtain ⟨ref, row, mem, content, typed, tg, chosen, qs, places, hd⟩ := actual
  obtain ⟨tracked, known⟩ := track _ mem tg chosen qs places hd
  obtain ⟨other, ps, one, _, found, each⟩ :=
    DescribeProof.HeldReferences.written_argument back mem tracked content typed refers known
  rw [one] at chosen
  obtain rfl := List.mem_singleton.mp chosen
  obtain rfl := Option.some.inj (places.symm.trans found)
  exact each d hd x hx

/-- Two paths rooted at a written argument and a caller target agree
on the type where one leads to the other. Only the direction in which
the argument covers the target is needed for a covered write. -/
def UnderArguments (R : Reader) (src : SourceProgram) (st : State (R.setting src)) (v : SValuation)
    (s : Store) (held : Held) (ty : (R.setting src).Ty)
    (passed : List (String × Held)) (info : CallInfo (R.setting src)) : Prop :=
  let σ := R.setting src
  ∀ name arg, (name, arg) ∈ passed → ∀ t rty, (name, t) ∈ info.ctx.params → σ.referent t = some rty →
    ∀ region, (name, region) ∈ σ.rowWrites info.callee →
    ∀ d, WritesPlace σ st info v s arg t d → ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → p.covers d = true →
    ∀ q el, (q, el) ∈ held.typedPlaces ty → d.covers q = true → ArgumentPath R src s p tp q el

open DescribeProof.HeldReferences in
/-- Both endpoints may be reached by steps from the aligned set.
A descriptor word below a written argument is a separate case. Its
being read-only does not by itself exclude a write above it. -/
theorem UnderArguments.of_settled {R : Reader} {src : SourceProgram} {s : Store}
    {held : Held} {ty : (R.setting src).Ty} {passed : List (String × Held)}
    {info : CallInfo (R.setting src)} {A : Place → (R.setting src).Ty → Prop}
    {st : State (R.setting src)} {v : SValuation} {tg : RefTarget}
    (laws : StateLaws (R.setting src)) (aligned : Aligned (R.setting src) s A)
    (settled : DescribeProof.HeldReferences.Settled (R.setting src) st v s A tg held ty)
    (written : ∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, WritesPlace (R.setting src) st info v s arg t d →
      ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → A p tp)
    (words : ReadOnly st tg.root → ∀ q el, (q, el) ∈ held.typedPlaces ty → Wordlike (R.setting src) s A q →
      ∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, WritesPlace (R.setting src) st info v s arg t d → d.covers q = true →
      ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → A p tp → p.covers d = true → ArgumentPath R src s p tp q el) :
    UnderArguments R src st v s held ty passed info := by
  intro name arg _ t rty _ ref region _ d actual p tp hp over q el hq hit
  have inA := written arg t rty ref d actual p tp hp
  have reach : Reached (R.setting src) s A p tp := ⟨p, tp, inA, ledFrom_self s p tp⟩
  have above := ov_covers_trans over hit
  rcases settled.places (q, el) hq with member | word
  · exact .inl (aligned_reached laws aligned p tp q el reach ⟨q, el, member, ledFrom_self s q el⟩ above)
  · exact words (settled.word (q, el) hq word.1) q el hq word.1 arg t rty ref d actual hit p tp hp inA over

/-- For a write strictly below the target, the returned value can be
assembled from several writes. Its head agrees with the old one. -/
def PartsTyped (σ : StateSetting) (s t : Store) (held : Held) (ty : σ.Ty)
    (writes : List (String × Place)) (passed : List (String × Held)) (info : CallInfo σ) : Prop :=
  ∀ q el, (q, el) ∈ held.typedPlaces ty → ∀ c d, ownedAt s q = some c → σ.typed c el = true →
    c ≠ d → ownedAt t q = some d → (∀ x ∈ writes, x.2.covers q = false) →
    RowKept.SameHead (s.get? q) (t.get? q) →
    ∀ x ∈ writes, q.covers x.2 = true → q ≠ x.2 →
    ∀ name arg, (name, arg) ∈ passed → ∀ region, (name, region) ∈ σ.rowWrites info.callee →
    ∀ p ∈ heldPlaces arg, p.covers x.2 = true → σ.typed d el = true

/-- Apply the argument's type to the callee's actual end store. Only
the selected target needs to agree with the symbolic return there. -/
theorem body_referent (h : DescribePremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier k rs atEnd)
    {q : SPt} {a1 a2 : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (leaves : R.CallLeaves src atEnd atEnd (SPt.of g.point) q a1 args a2)
    (actual : R.BodyArguments src (SPt.of g.point) q a1 args store passed dests)
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st)
    (taken : ActsTaken (R.setting src) st before (R.reading src made earlier s g) a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    {ty : (R.setting src).Ty}
    (under : UnderArguments R src (st.applyAll before) v a1.store held ty passed info)
    (parts : PartsTyped (R.setting src) a1.store a2.store held ty
      (callPlaces (R.setting src) (st.applyAll before) info v a1.store) passed info)
    (there : ReferentThere (R.setting src) a1.store ty held) :
    ReferentThere (R.setting src) a2.store ty held := by
  obtain ⟨_, formed, well, _⟩ := call_continues know h.accepts into state
  obtain ⟨sent, given, passedAt⟩ := actual.2 _ _ _ _ into state v admits covers
  have call := ClauseReads.continuation_formed know.formed into state
  refine returned_referent h.laws (wellFormed_iff.mp well) call returned given
    (leaves.2 _ _ _ _ into state v admits covers)
    (body_present h know free ex direct row ends leaves actual into state taken admits covers
      returned mem place holds valid1 valid2) ?_ ?_ there
  · intro z el hz c d _ _ _ last e he region writes x hit coversZ p hp above
    have over := ov_covers_trans above coversZ
    have param : (e.name, e.ty) ∈ info.ctx.params := by
      rw [← given.1]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    obtain ⟨rty, referent⟩ : ∃ rty, (R.setting src).referent e.ty = some rty := by
      rcases (given.2.2 e he).2 with ⟨_, _, _, eq, _⟩ | ⟨_, rty, _, _, _, refers, _⟩
      · rw [eq] at hp
        cases hp
      · exact ⟨rty, refers⟩
    have sub := List.suffix_cons m prior
    have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans sub))
    have own : g.act = act := (Others.read_ready h free reach row.ready).symm.trans row.own
    have ends' : CalleeEnds R src prior s g.act earlier k rs atEnd := by rw [own]; exact ends
    obtain ⟨tp, _, a, placed, _, value, typed⟩ :=
      written_at_end h know.formed free ex direct row into state ends' writes param referent (passedAt e he) hp
    have heads := body_machine_heads h free ex sub row ends (a := R.reading src made earlier s g) (a2 := a2)
      rfl taken (wellFormed_iff.mp (know.states _ _ state)) formed (call_operands h.reads into)
      admits covers leaves.1 mem place holds valid1 valid2
    have law : LawfulCells (R.cells src) := CountRows.cells_lawful (Others.owned_reached h free reach).1
    exact ArgumentPath.typed h law heads (HeldReferences.places_held hz) over
      (under _ _ (passedAt e he) _ _ param referent region writes x hit p tp placed above z el hz coversZ) value typed last
  · intro z el hz c d old typed diff new off same x hx over ne e he
    exact parts z el hz c d old typed diff new off same x hx over ne _ _ (passedAt e he)

end Kernel.WaysKept
