import Fixtures.Interface
import Whitefoot.LaunchSteps
import Whitefoot.OpMeaning
import Whitefoot.QuotientValues
import Whitefoot.SoloTable

/-! # A quotient instance needs the original range [DER-1] -/

namespace QuotientSelection
open Kernel OwnFixture

example {σ : StateSetting} (s : State σ) (xs : List String) (ev : String → Option String)
    (requests : Option (List ReadUse)) :
    QuotientProof.RowsFrom s (s.valuesFor xs ev requests).1 :=
  QuotientProof.RowsFrom.valuesFor s xs ev requests

example {src : Source} (derive : SiteState src → Obligation → Bool)
    (lookup : SPt → Option (SiteState src)) (sig : EntrySig (siteStateSetting src))
    {st : SiteState src} (made : siteTransfer derive lookup (.entry sig) = some st) :
    QuotientProof.Published st.facts :=
  QuotientProof.published_entry derive lookup sig made

-- Even a successful local proof cannot be the first source of a row
-- if no action ran between its predecessor and the proof.
example {src : Source} (code : SrcCode (siteStateSetting src))
    (derive : SiteState src → Obligation → Bool) (pre : List SPt) (point pred : SPt)
    (inv : LocalInvariant) (site : String) {raw : SiteState src} {g : Fact}
    (edge : SymCode.into code point = .invariant pred [] inv site)
    (made : siteTransferRule derive (fun d => (SoloTable.prefixTable code derive pre).lookup d)
      (SymCode.into code point) = some raw)
    (mem : g ∈ raw.facts) (row : g.source = .row) :
    QuotientProof.EarlierRow code derive pre point g := by
  apply Classical.byContradiction
  intro fresh
  obtain ⟨_, _, before, act, after, eq, _⟩ :=
    QuotientProof.edge_origin code derive (pre := pre) (point := point) (pred := pred) (acts := [])
      (Or.inr ⟨inv, site, edge⟩) made mem row fresh
  cases before <;> cases eq

-- Nonempty joins need row evidence only for the live inputs, even
-- when the join places versions and bounds their payloads.
example {σ : StateSetting} (j : String) (fork : State σ) (inputs : List (State σ))
    (nonempty : inputs ≠ [])
    (arms : ∀ i s, (i, s) ∈ liveInputs σ inputs → QuotientProof.Published s.facts) :
    QuotientProof.Published (join σ j fork inputs).facts :=
  QuotientProof.published_joined j fork inputs (fun empty => (nonempty empty).elim) arms

example {σ : StateSetting} (j : String) (fork : State σ)
    (base : QuotientProof.Published fork.facts) :
    QuotientProof.Published (join σ j fork []).facts := by
  apply QuotientProof.published_joined j fork [] (fun _ => base)
  intro i s live
  cases live

-- A join cannot introduce a row merely by adding an arm condition.
example {src : Source} (code : SrcCode (siteStateSetting src))
    (derive : SiteState src → Obligation → Bool) (pre : List SPt) (point fork : SPt)
    (j : String) (ins : List (SPt × List (Act (siteStateSetting src))))
    (idle : ∀ e ∈ ins, e.2 = []) {raw : SiteState src} {g : Fact}
    (edge : SymCode.into code point = .join j fork ins)
    (made : siteTransferRule derive (fun d => (SoloTable.prefixTable code derive pre).lookup d)
      (SymCode.into code point) = some raw)
    (mem : g ∈ raw.facts) (row : g.source = .row) :
    QuotientProof.EarlierRow code derive pre point g := by
  apply Classical.byContradiction
  intro fresh
  obtain ⟨i, p, acts, _, _, atEdge, _, _, _, before, act, after, eq, _⟩ :=
    QuotientProof.join_edge_origin code derive (pre := pre) (point := point) edge made mem row fresh
  have empty : acts = [] := idle (p, acts) (List.mem_of_getElem? atEdge)
  rw [empty] at eq
  cases before <;> cases eq

private def narrow : RangeClause :=
  ⟨"", [⟨"j", tK 1, tK 2⟩], [], [rLe (tK 1) (.name "j")]⟩

private def original : Fact := ⟨"bound", [], .range narrow, .row, none⟩

#guard (rowFamily original).isSome
#guard decideStated relSetting (relFrame []) original.stated
#guard decideStated relSetting (relFrame []) (quotientInstance original narrow "j" 1).stated
#guard !(decideStated relSetting (relFrame []) (quotientInstance original narrow "j" 0).stated)

example {σ : StateSetting} {s t : State σ} {o : Obligation}
    (picked : rowProblem s o = some t) {g : Fact} (mem : g ∈ t.facts) (newFact : g ∉ s.facts) :
    ∃ f ∈ s.facts, ∃ c x q j, rowFamily f = some (c, x, q) ∧ j < 2 ^ 64 ∧
      g = quotientInstance f c x j ∧ g.cond = f.cond ∧ g.route = f.route ∧ g.source = f.source := by
  obtain ⟨f, hf, c, x, q, j, found, bound, rfl⟩ :=
    (QuotientProof.origin picked mem).resolve_left newFact
  exact ⟨f, hf, c, x, q, j, found, bound, rfl, rfl, rfl, rfl⟩

example {σ : StateSetting} {s t : State σ} {o : Obligation} {v : SValuation}
    {entry now : Store} {history : σ.History}
    (picked : rowProblem s o = some t)
    (published : ∀ f ∈ s.facts, ∀ c x q, rowFamily f = some (c, x, q) →
      c.binders = [⟨x, tK 0, tK (2 ^ 64)⟩] ∧ ∀ r ∈ c.guards ++ c.concl, CertRelOk [x] r)
    (holds : FactsHold σ s v entry now history) :
    FactsHold σ t v entry now history :=
  QuotientProof.selected_hold picked published holds

/-- Both a comparison and falsum must use the same witnesses even
when they select different lists of facts. -/
example {src : Source} {s : State (siteStateSetting src)} {p q : SitePlace}
    {ask : Option (List Stated)} {v : SValuation} {fr : RelFrame (siteStateSetting src).toRelSetting}
    (model : ModelsUnder (siteStateSetting src) s fr v)
    (published : QuotientProof.Published s.facts)
    (reads : ∀ r, (r = falsumRel ∨ ∃ x, questionRel p q x = some r) →
      FrameSources (siteStateSetting src) s v fr (Obligation.entails (ask.getD []) (.rel r)).readUses) :
    ∀ r, (r = falsumRel ∨ ∃ x, questionRel p q x = some r) →
      let o := Obligation.entails (ask.getD []) (.rel r)
      ∀ t, rowProblem s o = some t →
        ModelsUnder (siteStateSetting src) t fr v ∧ FrameSources (siteStateSetting src) t v fr o.readUses := by
  intro r used o t selected
  exact ⟨QuotientProof.selected_model selected published model,
    QuotientProof.selected_sources selected (reads r used)⟩

/-- The actual ordered choice supplies the state for every question.
No selected model or selected read evidence is passed in. -/
example {src : Source} {R : SoloReader src} {s : SiteState src} {p q : SitePlace}
    {ask : Option (List Stated)} {v : SValuation} {offsets : Valuation}
    {fr : RelFrame (siteStateSetting src).toRelSetting}
    (chosen : some s ∈ (pairStates R ask p q).get)
    (model : ModelsUnder (siteStateSetting src) s fr v) (published : QuotientProof.Published s.facts)
    (constants : ConstantsInStore (siteStateSetting src).toRelSetting fr)
    (steps : ∀ b ∈ ask.getD [], Holds (siteStateSetting src).toRelSetting fr b)
    (values : ∀ i t, offsetTerm p q i = some t →
      evalVal (siteStateSetting src).toRelSetting fr t = some (.int (offsets i)))
    (available : ∀ r, (r = falsumRel ∨ ∃ x, questionRel p q x = some r) →
      let o := Obligation.entails (ask.getD []) (.rel r)
      frameReads (siteStateSetting src) fr o.rootReads = true ∧
        FrameSources (siteStateSetting src) s v fr o.readUses) :
    LaunchFrame.Described R ask p q offsets := by
  refine ⟨some s, chosen, ?_⟩
  intro t eq
  cases eq
  exact ⟨fr, v, LaunchFrame.Describes.ofPublished model published constants steps values available⟩

/-- A fresh family at any scalar row gets its bounds from publication,
without an assumed operation kind, arity or successful payload. -/
example {src : Source} (st : SiteState src) (name r : String) (args : List String)
    (ty : (siteStateSetting src).Ty) (f : Fact) (c : RangeClause) (x : String) (q : Term)
    (hit : f ∈ (siteAct st (.row name r args ty)).facts) (fresh : f ∉ st.facts)
    (selected : rowFamily f = some (c, x, q)) :
    c.binders = [⟨x, tK 0, tK (2^64)⟩] ∧ f.cond = [] :=
  (QuotientProof.new_family st name r args ty hit fresh selected).imp_right And.left

/-- A lookup in the launch slice yields a matching FirstRow somewhere
in the full table, preserving the identifier, route and clause. -/
example {src : Source} (c : SrcCode (siteStateSetting src)) (p : SPt) (st : SiteState src)
    (f : Fact) (cl : RangeClause) (x : String) (q : Term)
    (hit : siteStateAt c (siteDerivationFor src c) p = some st)
    (mem : f ∈ st.facts) (family : rowFamily f = some (cl, x, q)) :
    ∃ original : Fact, ∃ extra : Cond, QuotientProof.FirstRow c (siteDerivationFor src c) original ∧
      f = { original with cond := extra ++ original.cond } ∧
      rowFamily original = some (cl, x, q) := by
  rw [SoloTable.slice_eq] at hit
  obtain ⟨original, extra, first, rfl⟩ :=
    QuotientProof.table_origin c _ hit mem (QuotientProof.recognized family).1
  exact ⟨original, extra, first, rfl, family⟩

/-- A later sibling cannot acquire a new family by reading measures
at its redirected entrance, even if a measure adds more reads. -/
example (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember)
    (w : Withheld) (first here : SPos) (different : first ≠ here)
    (ordered : SymCode.Ordered (withheldCode prm src f (outer ++ [.statement first here]) w))
    (present : ({ fn := f.name, pos := here } : SPt) ∈ (soloCode prm src f outer).order)
    (edge : ∃ i, (soloCode prm src f outer).table.find?
      (·.1 == ({ fn := f.name, pos := here } : SPt)) = some ({ fn := f.name, pos := here }, i)) :
    let code := withheldCode prm src f (outer ++ [.statement first here]) w
    let states := siteStatesOf code (siteDerivationFor src code)
    ∀ st, states.lookup { fn := f.name, pos := here } = some st →
      ∃ base, states.lookup { fn := f.name, pos := first } = some base ∧
        (∀ fact ∈ st.facts, fact.source = .row → fact ∈ base.facts) ∧
        (QuotientProof.Published base.facts → QuotientProof.Published st.facts) := by
  intro code states st lookup
  rw [SoloTable.later prm src f outer w first here different ordered present edge] at lookup
  obtain ⟨base, found, rfl⟩ := Option.map_eq_some_iff.mp lookup
  exact ⟨base, found, fun _ mem row => QuotientProof.before_measures row mem,
    QuotientProof.published_measures⟩

end QuotientSelection

namespace QuotientSelection
open Kernel

/-- The checked publication needs the actual payload, even when both
operands are literals. -/
example {ρ : RelSetting} {fr : RelFrame ρ} {inv : Inventory} {ctx : List Bound}
    {lay : Layouts} {env : FactEnv} {z : Owned} {occ : Occurrence} {c : RangeClause}
    (table : ResultFact.Holds inv ctx lay (.onOk (.family fun j =>
      .whenG (rLe (.sub (tOpd 0) (.mul (tK ((j : Int) + 1)) (tOpd 1))) (tK (-1)))
        (.plain (rLe tR (tK j))))) env)
    (route : (List.lookup "r" env).map (·.1) = some (okValue z))
    (a : evalVal ρ fr (tK 7) = evalVal _ (factFrame inv ctx lay (okEnv env z)) (tOpd 0))
    (b : evalVal ρ fr (tK 2) = evalVal _ (factFrame inv ctx lay (okEnv env z)) (tOpd 1))
    (q : evalVal ρ fr (.payload (.name "q") "Ok" "value") =
      evalVal _ (factFrame inv ctx lay (okEnv env z)) tR)
    (published : (Stated.range c, some ("q", "Ok")) ∈ resultClauses occ "q" [tK 7, tK 2]
      [] false (.onOk (.family fun j =>
        .whenG (rLe (.sub (tOpd 0) (.mul (tK ((j : Int) + 1)) (tOpd 1))) (tK (-1)))
          (.plain (rLe tR (tK j)))))) :
    holdsRange ρ fr c :=
  QuotientProof.checked_publication table route (.literal ..) (.literal ..) (by decide)
    a b q published

end QuotientSelection

namespace QuotientSelection
open Kernel

/-- Conditioned facts are recovered from the contributing input, including
its route. A fact with the same id in the fork need not be that fact. -/
example {σ : StateSetting} {j : String} {fork first : State σ} {inputs : List (State σ)}
    {remaining live : List (Nat × State σ)} {f : Fact}
    (mem : f ∈ (joinBase j fork inputs remaining live first).facts) (branch : f ∉ first.facts) :
    ∃ i st, (i, st) ∈ live ∧ ∃ g ∈ st.facts,
      f = { g with cond := { join := j, input := i } :: g.cond } :=
  (QuotientProof.join_origin mem).resolve_left branch

end QuotientSelection

namespace QuotientSelection
open Kernel Kernel.QuotientProof

/-- The quotient behind a right shift divides by a computed power.
The shift count and the dividend must both survive substitution. -/
example {a b : Term} (ha : Argument a) (hb : Argument b) (t : IntTy) :
    let p := Term.row "ishl" [] (.cons (tOne t) (.cons b .nil))
    let q := Term.row "/" [] (.cons a (.cons p .nil))
    Published [⟨"shift", [], .range (clause a p q), .row, none⟩] := by
  intro p q
  have hp : Argument p := .binary (.literal ..) hb
  exact published_clause ha hp (.binary ha hp) _ _ _

example : ¬ Argument (.name "%quotient bound") := by
  intro h
  cases h with
  | named fresh => exact fresh rfl

end QuotientSelection

namespace QuotientSelection
open Kernel Kernel.QuotientProof

example {a b : Term} (t : IntTy) (v : String) (occ : Occurrence) :
    let power := Term.row "ishl" [] (.cons (tOne t) (.cons (tOpd 1) .nil))
    let quotient := Term.row "/" [] (.cons (tOpd 0) (.cons power .nil))
    let p := Term.row "ishl" [] (.cons (tOne t) (.cons b .nil))
    let q := Term.row "/" [] (.cons a (.cons p .nil))
    resultClauses occ v [a, b] [] false
      ((ResultFact.family division).substMany [("r", quotient), ("b", power)]) =
      [(.range (clause a p q), none)] :=
  shift_clauses t v occ

end QuotientSelection

namespace QuotientSelection
open Kernel Kernel.QuotientProof

/-- A guarded plain relation can also become a range clause. Only a
family can supply a nonempty binder list, even under a checked row. -/
example (occ : Occurrence) (v : String) (args : List Term) (fs : List ResultFact)
    (c : RangeClause) (route : Option (String × String))
    (hit : (Stated.range c, route) ∈ fs.flatMap (resultClauses occ v args [] false))
    (bound : c.binders ≠ []) :
    c.binders = [⟨"%quotient bound", tK 0, tK (2^64)⟩] ∧
      (route = none ∨ route = some (v, "Ok")) :=
  result_bounds occ v args fs hit bound

end QuotientSelection

namespace QuotientSelection
open Kernel Kernel.QuotientProof

/-- A fresh bound clause in the actual row output must come from the
selected row. Neither a colliding identifier nor an application equality
can stand in for the publishing action. -/
example {src : Source} (st : SiteState src) (name r : String) (args : List String)
    (ty : (siteStateSetting src).Ty) (occ : Occurrence) (row : ScalarRow) (result : Ty)
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ)
    (selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, result))
    (f : Fact) (c : RangeClause) (shape : f.stated = .range c) (bound : c.binders ≠ [])
    (hit : f ∈ (siteAct st (.row name r args ty)).facts)
    (fresh : f ∉ (st.perform (.row name r args ty)).facts)
    (absent : f ∉ (st.perform (.own name (.owned result))).facts) :
    c.binders = [⟨"%quotient bound", tK 0, tK (2^64)⟩] ∧ f.cond = [] ∧ f.source = .row ∧
    (f.route = none ∨ f.route = some ((st.perform (.row name r args ty)).canon name, "Ok")) :=
  row_bounds st name r args ty occ row result read selected f c shape bound hit fresh absent

end QuotientSelection

namespace QuotientSelection
open Kernel Kernel.QuotientProof

/-- No supplied operation selection or intermediate-state exclusion. -/
example {src : Source} (st : SiteState src) (name r : String) (args : List String)
    (ty : (siteStateSetting src).Ty) (f : Fact) (c : RangeClause)
    (source : f.source = .row) (shape : f.stated = .range c) (bound : c.binders ≠ [])
    (hit : f ∈ (siteAct st (.row name r args ty)).facts) (newFact : f ∉ st.facts) :
    c.binders = [⟨"%quotient bound", tK 0, tK (2^64)⟩] ∧ f.cond = [] ∧
      (f.route = none ∨ f.route = some ((st.perform (.row name r args ty)).canon name, "Ok")) := by
  obtain ⟨occ, row, result, read, selected, fresh, absent⟩ :=
    row_introduced st name r args ty f c source shape hit newFact
  obtain ⟨bounds, cond, _, route⟩ :=
    row_bounds st name r args ty occ row result read selected f c shape bound hit fresh absent
  exact ⟨bounds, cond, route⟩

end QuotientSelection

namespace QuotientSelection
open Kernel Kernel.QuotientProof

/-- In a checked remainder the hidden quotient is a row term. Its
publication is still conditional on the checked result's Ok route. -/
example (occ : Occurrence) (ctx : FactCtx) (v : String) (a b : Term)
    (c : RangeClause) (route : Option (String × String))
    (mem : (Stated.range c, route) ∈ (rowCheckedDiv.stepFacts .remChecked ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    c = clause a b (quotient a b) ∧ route = some (v, "Ok") :=
  checked_remainder occ ctx v a b mem bound

example (occ : Occurrence) (ctx : FactCtx) (v : String) (a b : Term)
    (c : RangeClause) (route : Option (String × String))
    (mem : (Stated.range c, route) ∈ (rowIshr.stepFacts .ishr ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    ∃ t, ctx.intTy? = some t ∧ t.signed = false ∧
      c = clause a (power t b) (quotient a (power t b)) ∧ route = none :=
  shifted occ ctx v a b mem bound

end QuotientSelection

namespace QuotientSelection
open Kernel Kernel.QuotientProof

/-- The three plain names in a division clause are substitution positions.
No prior publication invariant or name freshness is needed for this fact. -/
example {src : Source} (st : SiteState src) (name r a b : String) (ty : (siteStateSetting src).Ty)
    (f : Fact) (hit : f ∈ (siteAct st (.row name r [a,b] ty)).facts) (newFact : f ∉ st.facts)
    (read : ∀ occ, readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r [a,b] = some occ →
      occ.op = .div) : Published [f] := by
  apply published_new_binary st name r a b ty hit newFact
  intro occ found
  rw [read occ found]
  exact .division

/-- A payload base and an operand whose type a nested row needs cannot
be the variable specialized to an integer. -/
example (x : String) :
    ¬ CertSubstOk [x] (.payload (.name x) "Ok" "value") ∧
    ¬ CertSubstOk [x] (quotient (.name x) (tK 1)) := by
  constructor
  · exact fun h => h.2 (show Term.isBoundIn [x] (.name x) from List.mem_cons_self)
  · exact fun h => h.2.1 List.mem_cons_self

/-- Structural admissibility alone would allow the bound name. Formation
and the node exclusion also give equality of all three evaluations. -/
example {σ : StateSetting} (st : State σ) (name a b : String) (ty : σ.Ty)
    (wf : st.WellFormed = true) (free : st.has "%quotient bound" = false)
    (named : name ≠ "%quotient bound")
    (formed : (Act.row name "/" [a,b] ty).formedIn st = true)
    (fr : RelFrame σ.toRelSetting) (z : Int) :
    let v := (st.perform (.row name "/" [a,b] ty)).canon name
    let bound := fr.bind "%quotient bound" z
    evalVal _ bound (st.termOf a) = evalVal _ fr (st.termOf a) ∧
    evalVal _ bound (st.termOf b) = evalVal _ fr (st.termOf b) ∧
    evalVal _ bound (.name v) = evalVal _ fr (.name v) := by
  obtain ⟨left, right, result⟩ := formed_arguments st name "/" a b ty wf free named formed
  exact ⟨left.unchanged z, right.unchanged z, (Argument.named result).unchanged z⟩

/-- The checked payload may use a previous result's canonical name.
The client supplies no freshness equations for canonical names. -/
example {src : Source} (st : SiteState src) (name a b : String) (ty : (siteStateSetting src).Ty)
    (wf : st.WellFormed = true) (free : st.has "%quotient bound" = false)
    (named : name ≠ "%quotient bound")
    (formed : (Act.row name "/checked" [a,b] ty).formedIn st = true)
    (f : Fact) (hit : f ∈ (siteAct st (.row name "/checked" [a,b] ty)).facts)
    (newFact : f ∉ st.facts) : Published [f] :=
  published_formed_binary st name "/checked" a b ty wf free named formed
    (by change "/checked" ∈ ["/", "%", "ishr", "/checked", "%checked"]; decide) hit newFact

/-- A checked division inherits prior families or introduces a new one
with admissible binder occurrences. No successful select? is required. -/
example {src : Source} (st : SiteState src) (name r a b : String) (ty : (siteStateSetting src).Ty)
    (prior : Published st.facts)
    (fresh : (st.perform (.row name r [a,b] ty)).canon name ≠ "%quotient bound")
    (left : st.canon a ≠ "%quotient bound") (right : st.canon b ≠ "%quotient bound")
    (read : ∀ occ, readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r [a,b] = some occ →
      occ.op = .divChecked) :
    Published (siteAct st (.row name r [a,b] ty)).facts :=
  published_binary st name r a b ty prior fresh left right
    (fun occ h => by rw [read occ h]; exact .inr (.inr (.inr (.inl rfl))))

end QuotientSelection

namespace QuotientSelection
open Kernel Kernel.QuotientProof

/-- Only the two source operands are supplied. The intermediate shift
has neither a source binding nor a separately assumed value. -/
example {src : Source} {fr : RelFrame (siteRelSetting src)} {lay : Layouts}
    {env : FactEnv} {a b : Term} (t : IntTy)
    (left : OperandAt fr lay env a (tOpd 0)) (right : OperandAt fr lay env b (tOpd 1)) :
    evalVal _ fr (quotient a (power t b)) =
      evalVal _ (factFrame (Inventory.of []) [] lay env)
        (quotient (tOpd 0) (power t (tOpd 1))) :=
  quotient_value left (power_operand t right)

end QuotientSelection

namespace QuotientSelection
open Kernel Kernel.QuotientProof

/-- The checked case uses the payload environment only on success. -/
example {src : Source} {fr : RelFrame (siteRelSetting src)} {lay : Layouts}
    {ctx : FactCtx} {vs : List Owned} {rt : Ty} {z : Owned} {a b : Term}
    {occ : Occurrence} {v : String} {c : RangeClause} {route : Option (String × String)}
    (run : Application .remChecked rowCheckedDiv ctx vs rt (okValue z))
    (ha : Argument a) (hb : Argument b)
    (left : OperandAt fr lay (okEnv (appEnv ctx.tys vs rt (okValue z)) z) a (tOpd 0))
    (right : OperandAt fr lay (okEnv (appEnv ctx.tys vs rt (okValue z)) z) b (tOpd 1))
    (mem : (Stated.range c, route) ∈ (rowCheckedDiv.stepFacts .remChecked ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    route = some (v, "Ok") ∧ holdsRange _ fr c :=
  checked_remainder_at run ha hb left right mem bound

example {src : Source} {fr : RelFrame (siteRelSetting src)} {lay : Layouts}
    {ctx : FactCtx} {vs : List Owned} {rt : Ty} {z : Owned} {a b : Term}
    {occ : Occurrence} {v : String} {c : RangeClause} {route : Option (String × String)}
    (run : Application .ishr rowIshr ctx vs rt z)
    (ha : Argument a) (hb : Argument b)
    (left : OperandAt fr lay (appEnv ctx.tys vs rt z) a (tOpd 0))
    (right : OperandAt fr lay (appEnv ctx.tys vs rt z) b (tOpd 1))
    (mem : (Stated.range c, route) ∈ (rowIshr.stepFacts .ishr ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    route = none ∧ holdsRange _ fr c :=
  shifted_at run ha hb left right mem bound

end QuotientSelection

namespace QuotientSelection
open Kernel Kernel.QuotientProof

/-- The checked result is read through its payload in the same frame
that supplied the operands. -/
example {src : Source} {fr : RelFrame (siteRelSetting src)} {lay : Layouts}
    {ctx : FactCtx} {vs : List Owned} {rt : Ty} {z : Owned} {a b : Term}
    {occ : Occurrence} {v : String} {c : RangeClause} {route : Option (String × String)}
    (run : Application .divChecked rowCheckedDiv ctx vs rt (okValue z))
    (ha : Argument a) (hb : Argument b) (fresh : v ≠ "%quotient bound")
    (left : OperandAt fr lay (okEnv (appEnv ctx.tys vs rt (okValue z)) z) a (tOpd 0))
    (right : OperandAt fr lay (okEnv (appEnv ctx.tys vs rt (okValue z)) z) b (tOpd 1))
    (result : evalVal _ fr (.payload (.name v) "Ok" "value") =
      evalVal _ (factFrame (Inventory.of []) [] lay (okEnv (appEnv ctx.tys vs rt (okValue z)) z)) tR)
    (mem : (Stated.range c, route) ∈ (rowCheckedDiv.stepFacts .divChecked ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    route = some (v, "Ok") ∧ holdsRange _ fr c :=
  checked_division_at run ha hb fresh left right result mem bound

end QuotientSelection
