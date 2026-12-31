import Whitefoot.SafetyProof.MemberIteration
import Whitefoot.SafetyProof.MemberLayers
import Whitefoot.SafetyProof.MemberOperands
import Whitefoot.SafetyProof.MemberBinder
import Whitefoot.DescribeProof.RootTypes.Placed
import Whitefoot.SourceSites

namespace Probe.MemberBinder
open Kernel Kernel.StateProof Kernel.StateProof.HeaderBinder

/-- A later iteration starts with the old valuation and a new home.
The caller has no back edge or coverage at that home. -/
example {σ : StateSetting} (hl : StateLaws σ) {s T : State σ}
    {a : ArrivalAt σ} {w : SValuation} {b : Counted} {lo hi : String} {ty : σ.Ty}
    {terms : String → Term} {ordered : Bool} (hw : s.WellFormed = true)
    (hw' : T.WellFormed = true) (added : BinderAdded s b ty terms (BinderFact b terms lo hi ordered) T)
    (fresh : s.has b.value = false) (val : ∀ x, b.value ≠ entryVerName x)
    (ver : ∀ x, b.ver ≠ entryVerName x) (localRoot : ∀ e ∈ s.known, e.1 ≠ b.root)
    (noEntry : s.has (entryVerName b.root) = false) {l u : SVal}
    (low : (⟨lo, .val l, ty⟩ : SNode σ) ∈ s.nodes) (high : (⟨hi, .val u, ty⟩ : SNode σ) ∈ s.nodes)
    {lower upper : Int} {k : Nat}
    (lv : contentIn (evalAll σ w s) lo = some (.owned (.int 64 false lower)))
    (uv : contentIn (evalAll σ w s) hi = some (.owned (.int 64 false upper)))
    (prior : CoversUnder σ s a w) (free : ∀ n ∈ s.nodes, b.root ∉ n.placeRoots)
    {child : ArrivalAt σ} (entry : child.entry = a.entry) (route : child.took = a.took)
    (places : ∀ x, x ≠ b.root → child.place x = a.place x)
    (constants : ConstantsKept σ.toRelSetting a.store child.store)
    (reads : ReadsKept s (evalAll σ w s) a child (· == b.root))
    {f : SourceFn} {q : SPos} {pi : PosInfo} {h : HeaderInfo}
    (counts : DescribeProof.RootTypes.Counts f q h) (counter : h.counted = some b)
    (position : posInfo f q = some pi)
    {y : StrandId} (home : child.place b.root = some (.binding (y,0) b.root))
    (get : child.store.root? (.binding (y,0) (loopBinder pi.stmt q)) = some (.owned (.int 64 false (lower + k))))
    (typed : typedHeld σ (.owned (.int 64 false (lower + k))) ty = true)
    (inside : lower + k < upper) :
    CoversUnder σ T child
      (({w with place := child.place} : SValuation).supply [(b.value, some (.owned (.int 64 false (lower + k))))]) := by
  rw [← MemberEntry.countedRoot counts counter position] at get
  exact MemberEntry.independentBinder hl hw hw' added fresh val ver localRoot noEntry low high lv uv
    prior free entry route places constants reads home get typed inside

end Probe.MemberBinder

namespace Probe.MemberBinder
open Kernel Kernel.CallProof Kernel.MemberEntry Kernel.StateProof Kernel.StateProof.HeaderBinder

section
variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    {witness : Witness R} {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {σ : StateSetting} (hl : StateLaws σ) {s T : State σ}
    {a : ArrivalAt σ} {w : SValuation} {b : Counted} {lo hi : String}
    {terms : String → Term} {ordered : Bool} (hw : s.WellFormed = true)
    (hw' : T.WellFormed = true) (added : BinderAdded s b (σ.int 64 false) terms (BinderFact b terms lo hi ordered) T)
    (fresh : s.has b.value = false) (val : ∀ x, b.value ≠ entryVerName x)
    (ver : ∀ x, b.ver ≠ entryVerName x) (localRoot : ∀ e ∈ s.known, e.1 ≠ b.root)
    (noEntry : s.has (entryVerName b.root) = false) {l u : SVal}
    (low : (⟨lo, .val l, σ.int 64 false⟩ : SNode σ) ∈ s.nodes) (high : (⟨hi, .val u, σ.int 64 false⟩ : SNode σ) ∈ s.nodes)
    {lower upper : Int}
    (lv : contentIn (evalAll σ w s) lo = some (.owned (.int 64 false lower)))
    (uv : contentIn (evalAll σ w s) hi = some (.owned (.int 64 false upper)))
    (prior : CoversUnder σ s a w) (free : ∀ n ∈ s.nodes, b.root ∉ n.placeRoots)
    {h : HeaderInfo} (counts : DescribeProof.RootTypes.Counts fn site.first h)
    (counter : h.counted = some b) (apart : FreshPlacement s a (.binding (y,0) b.root))
    (typed : ∀ z : Int, 0 ≤ z → z < 2^64 → typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true)
    {refs inside} (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))

include values atSite loop found hl hw hw' added fresh val ver localRoot noEntry low high
  lv uv prior free counts counter apart typed caller

/-- Instantiate the logical binder at the launched index. The old model
supplies captures, while the physical counter comes from the child row. -/
example :
    ∃ model : ArrivalAt σ,
      model.place b.root = some (.binding (y,0) b.root) ∧
      model.store.root? (.binding (y,0) b.root) = (ms (j+1)).store.root? (.binding (y,0) b.root) ∧
      ReadsKept s (evalAll σ w s) a model (fun _ => false) ∧
      CoversUnder σ T model (({w with place := model.place} : SValuation).supply
        [(b.value, some (.owned (.int 64 false (lower + k.index))))]) :=
  launchedBinder values atSite loop found hl hw hw' added fresh val ver localRoot noEntry low high
    lv uv prior free counts counter apart typed caller

/-- Fresh placement alone keeps all other names at their earlier places,
including names for which the source makes no physical read. -/
example : ∃ model : ArrivalAt σ,
    (∀ x, x ≠ b.root → model.place x = a.place x) ∧
    ReadsKept s (evalAll σ w s) a model (fun _ => false) ∧
    CoversUnder σ T model (({w with place := model.place} : SValuation).supply
      [(b.value, some (.owned (.int 64 false (lower + k.index))))]) := by
  obtain ⟨model, _, _, _, _, places, _, reads, covers⟩ :=
    placedBinder values atSite loop found hl hw hw' added fresh val ver localRoot noEntry low high
      lv uv prior free counts counter apart typed caller
  exact ⟨model, places, reads, covers⟩

end

/-- The final member of [7,10) gets 9, even though the sequential base
would supply 7. Prior roots need only exist at the starter. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    {witness : Witness R} {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {σ : StateSetting} (hl : StateLaws σ) {s T : State σ}
    {a : ArrivalAt σ} {w : SValuation} {b : Counted} {lo hi : String}
    {terms : String → Term} {ordered : Bool} (hw : s.WellFormed = true)
    (hw' : T.WellFormed = true) (added : BinderAdded s b (σ.int 64 false) terms (BinderFact b terms lo hi ordered) T)
    (fresh : s.has b.value = false) (val : ∀ x, b.value ≠ entryVerName x)
    (ver : ∀ x, b.ver ≠ entryVerName x) (localRoot : ∀ e ∈ s.known, e.1 ≠ b.root)
    (noEntry : s.has (entryVerName b.root) = false) {l u : SVal}
    (low : (⟨lo, .val l, σ.int 64 false⟩ : SNode σ) ∈ s.nodes) (high : (⟨hi, .val u, σ.int 64 false⟩ : SNode σ) ∈ s.nodes)
    (lv : contentIn (evalAll σ w s) lo = some (.owned (.int 64 false 7)))
    (uv : contentIn (evalAll σ w s) hi = some (.owned (.int 64 false 10)))
    (prior : CoversUnder σ s a w) (free : ∀ n ∈ s.nodes, b.root ∉ n.placeRoots)
    {h : HeaderInfo} (counts : DescribeProof.RootTypes.Counts fn site.first h)
    (counter : h.counted = some b) (index : k.index = 2)
    (live : ∀ r ∈ s.roots, ∀ d, a.place r.1 = some d → (ms j).store.rootExists d.root = true)
    (typed : ∀ z : Int, 0 ≤ z → z < 2^64 → typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true)
    {refs inside} (caller : g.point.caller = some (.launch (some (7,10)) refs inside)) :
    ∃ model : ArrivalAt σ,
      (b.root, b.ver) ∈ T.roots ∧ model.place b.root = some (.binding (y,0) b.root) ∧
      model.store.root? (.binding (y,0) b.root) = some (.owned (.int 64 false 9)) ∧
      (ms (j+1)).store.root? (.binding (y,0) b.root) ≠ some (.owned (.int 64 false 7)) ∧
      (∀ x, x ≠ b.root → model.place x = a.place x) ∧
      (∀ r, r ≠ Root.binding (y,0) b.root → model.store.root? r = a.store.root? r) ∧
      ReadsKept s (evalAll σ w s) a model (fun _ => false) ∧
      CoversUnder σ T model (({w with place := model.place} : SValuation).supply
        [(b.value, some (.owned (.int 64 false 9)))]) := by
  obtain ⟨model, version, home, installed, actual, places, roots, reads, covers⟩ :=
    indexedBinder values atSite loop found hl hw hw' added fresh val ver localRoot noEntry low high
      lv uv prior free counts counter live typed caller
  have last : (7 : Int) + k.index = 9 := by rw [index]; decide
  rw [last] at installed actual covers
  exact ⟨model, version, home, installed, by rw [actual]; simp, places, roots, reads, covers⟩

example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    {witness : Witness R} {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {b : Counted}
    (counter : h.counted = some b) {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside)) :
    let σ := siteStateSetting (R.code src).base.source
    let c := soloCode (R.code src).base.params (R.code src).base.source fn
      (site.outer ++ [.iteration site.first])
    let clean := {h with writes := [], summaries := [], invariants := []}
    StateLaws σ → ∀ (entering : State σ) (a : ArrivalAt σ) (w : SValuation)
      (rl ru : String) (pl pu : Place),
      let T := header σ (siteDerivationFor (R.code src).base.source c) entering clean
      entering.WellFormed = true → clean.formedIn entering [] = true →
      entering.names.lookup b.lower = some rl → entering.names.lookup b.upper = some ru →
      entering.versionType rl [] = some (σ.int 64 false) →
      CoversUnder σ entering a w →
      a.place rl = some pl → a.place ru = some pu →
      a.store.get? pl = some (.owned (.int 64 false lower)) →
      a.store.get? pu = some (.owned (.int 64 false upper)) →
      entering.has (entryVerName b.root) = false →
      (∀ n ∈ T.nodes, b.root ∉ n.placeRoots) →
      (∀ r ∈ entering.roots, ∀ d, a.place r.1 = some d →
        ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
      (es[k.index]'L.index).2.head? = some (b.root, Held.owned (.int 64 false (lower + k.index))) ∧
      c.table.lookup {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts clean) ∧
      c.nexts.lookup {fn := fn.name, pos := site.first, tag := "header"} = none ∧
      ∃ model : ArrivalAt σ,
        (b.root, b.ver) ∈ T.roots ∧
        model.place b.root = some (.binding (y,0) b.root) ∧
        model.store.root? (.binding (y,0) b.root) = some (.owned (.int 64 false (lower + k.index))) ∧
        (ms (j+1)).store.root? (.binding (y,0) b.root) = some (.owned (.int 64 false (lower + k.index))) ∧
        (∀ x, x ≠ b.root → model.place x = a.place x) ∧
        (∀ r, r ≠ Root.binding (y,0) b.root → model.store.root? r = a.store.root? r) ∧
        CoversUnder σ T model (({w with place := model.place} : SValuation).supply
          [(b.value, some (.owned (.int 64 false (lower + k.index))))]) :=
  iterationHeaderModel values atSite loop found lookup counter caller

end Probe.MemberBinder
