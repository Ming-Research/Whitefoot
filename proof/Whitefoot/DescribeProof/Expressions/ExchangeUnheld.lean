module

public import Whitefoot.DescribeProof.Expressions.ExchangeMoves
public import Whitefoot.DescribeProof.Expressions.ExchangeOneType
public import Whitefoot.DescribeProof.Expressions.ExchangeTemporary
public import Whitefoot.DescribeProof.Expressions.RunParts

/-!
# What holds the reference an operand is reached through [REF-1, REF-2]

The acts of an operand give the reference in one of two ways. They read it whole out of
a binding, and that binding still holds it after them, since they consume only bindings
that hold words. Or they form a run, a new value that no version has. So where no root
of the state holds the reference it is a temporary of the state
(`ExchangeSite.first_temporary`, `ExchangeSite.second_temporary`). Nothing is asked of
the names under which the store has references.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend PassedLive

section Acts

variable {σ : StateSetting}

/-- The acts of an evaluation leave a binding they do not consume its version. -/
theorem rootVer_after (laws : StateLaws σ) {r : String} : ∀ {acts : List (Act σ)} {S : State σ}, WF S →
    S.actsFormed acts = true → Formed.ArgumentActs acts → (∀ x k, Act.write x [] .consumed k ∈ acts → x ≠ r) →
      (S.applyAll acts).rootVer r = S.rootVer r
  | [], _, _, _, _, _ => rfl
  | op :: rest, S, w, formed, args, away => by
    obtain ⟨one, more⟩ := RootTypes.formed_cons formed
    show ((S.perform op).applyAll rest).rootVer r = _
    refine (rootVer_after laws (RootTypes.perform_wf laws w one) more
      (fun a mem => args a (List.mem_cons_of_mem _ mem))
      fun x k mem => away x k (List.mem_cons_of_mem _ mem)).trans ?_
    rcases argument_act_cases (args op List.mem_cons_self) with ⟨x, k, rfl⟩ | ⟨quiet, _⟩
    · exact move_rootVer S (Ne.symm (away x k List.mem_cons_self))
    · exact (perform_quiet laws w op one quiet).1.rootVer r

/-- A reference that a binding's version holds is held after acts that do not consume the
binding. -/
theorem held_after (laws : StateLaws σ) {acts : List (Act σ)} {S : State σ} {r ver ref : String} (w : WF S)
    (formed : S.actsFormed acts = true) (args : Formed.ArgumentActs acts)
    (away : ∀ x k, Act.write x [] .consumed k ∈ acts → x ≠ r) (at_ : S.rootVer r = some ver)
    (held : HeldBy S ver (S.canon ref)) (known : FormsProof.Known S ref) : (S.applyAll acts).holdersOf ref ≠ [] := by
  obtain ⟨_, _, nodes, canon⟩ := operands_keep laws w formed args
  have mem : (r, ver) ∈ (S.applyAll acts).holdersOf ref :=
    heldBy_holder (RootTypes.applyAll_wf laws w formed).wellFormed (by rw [canon ref known]; exact held.later nodes)
      (StateProof.mem_of_lookup _ ((rootVer_after laws w formed args away).trans at_))
  intro none_
  rw [none_] at mem
  cases mem

/-- A value new to a state is held by no version of the state after an act that adds only
versions of observed non-reference values. -/
theorem formed_temporary {S T : State σ} {name : String} {ts : List RefTarget} {ty : σ.Ty} (w : WF S) (wT : WF T)
    (new : S.has name = false) (node : (⟨name, .val (.ref ts), ty⟩ : SNode σ) ∈ T.nodes)
    (versions : ∀ n ∈ T.nodes, ∀ v, n.kind = .ver v → n ∈ S.nodes ∨ ∃ y, v = .value y ∧ ObservedValue T y) : T.temporaryReference name = true := by
  have found : T.node? name = some ⟨name, .val (.ref ts), ty⟩ := node?_of_mem (wf_parts wT.wellFormed).1 node
  unfold State.temporaryReference
  rw [found, Bool.and_eq_true]
  refine ⟨rfl, List.all_eq_true.2 fun n mem => ?_⟩
  obtain ⟨nm, kind, t⟩ := n
  cases kind with
  | val _ => rfl
  | ver k =>
    rcases versions _ mem k rfl with old | ⟨y, rfl, seen⟩
    case inr =>
      apply observed_not_temporary wT.wellFormed seen (x := name)
      rw [found]
    have away : ∀ y ∈ SNode.reads (⟨nm, .ver k, t⟩ : SNode σ), y ≠ name := by
      intro y reads eq
      have there := w.reads old y reads
      rw [eq, new] at there
      cases there
    cases k with
    | value y => exact bne_iff_ne.2 (away y (by simp [SNode.reads]))
    | write _ _ wk =>
      cases wk with
      | value y => exact bne_iff_ne.2 (away y (by simp [SNode.reads]))
      | _ => rfl
    | slots _ _ _ wk =>
      cases wk with
      | value y => exact bne_iff_ne.2 (away y (by simp [SNode.reads]))
      | _ => rfl
    | _ => rfl

/-- The reference that an act forms with its length and a fact is a node of the state after it. -/
theorem formed_reference_node {S : State σ} {name : String} (new : S.has name = false) {ts : List RefTarget}
    {ty ty' : σ.Ty} {len id : String} {sv : SVal} {r : Stated} : (⟨name, .val (.ref ts), ty⟩ : SNode σ) ∈
      (((S.addValue name (.ref ts) ty).addValue len sv ty').addFact id [] r .formation).nodes := by
  rw [(addFact_facts _ id [] r .formation none).nodes]
  refine (addValue_keeps _ len sv ty').1 _ ?_
  rw [addValue_nodes, addNode_nodes _ _ _ _ new]
  exact List.mem_cons_self

/-- The reference to a run that an act forms is a temporary of the state after it. -/
private theorem run_forms_temporary (laws : StateLaws σ) {S : State σ} (w : WF S) {act : Act σ} {name : String}
    (is : (∃ len root path ty sel e, act = .formRange name len root path ty sel e) ∨
      ∃ len ref mode lo hi ty e, act = .slice name len ref mode lo hi ty e)
    (one : act.formedIn S = true) :
    (S.perform act).has name = true ∧ (S.perform act).temporaryReference name = true := by
  obtain ⟨_, new, there⟩ := form_names (name := name) one (by
    rcases is with ⟨len, root, path, ty, sel, e, eq⟩ | ⟨len, ref, mode, lo, hi, ty, e, eq⟩
    · exact .inr (.inl ⟨len, root, path, ty, sel, e, eq⟩)
    · exact .inr (.inr (.inr (.inl ⟨len, ref, mode, lo, hi, ty, e, eq⟩))))
  have quiet : act.quiet = true := by
    rcases is with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;> rfl
  have kept := perform_quiet laws w act one quiet
  have node : ∃ ts ty, (⟨name, .val (.ref ts), ty⟩ : SNode σ) ∈ (S.perform act).nodes := by
    rcases is with ⟨len, root, path, ty, sel, e, rfl⟩ | ⟨len, ref, mode, lo, hi, ty, e, rfl⟩
    · change (S.formRange name len root path ty sel (S.canonTerm e)).has name = true at there
      show ∃ ts t, (⟨name, .val (.ref ts), t⟩ : SNode σ) ∈
        (S.formRange name len root path ty sel (S.canonTerm e)).nodes
      unfold State.formRange at there ⊢
      cases at_ : S.rootVer root with
      | none =>
        rw [at_] at there
        exact absurd there (by simp [new])
      | some ver => exact ⟨_, _, formed_reference_node new⟩
    · exact ⟨_, _, formed_reference_node new⟩
  obtain ⟨ts, ty, mem⟩ := node
  exact ⟨there, formed_temporary w (RootTypes.perform_wf laws w one) new mem kept.1.versions⟩

/-- The acts of a run end in the act that forms it. -/
theorem run_temporary (laws : StateLaws σ) {S : State σ} (w : WF S) {rd : ActReads σ} {name : String} {fuel : Nat}
    {run : RunBorrow} {e : Tree} {as : List (Act σ)} {made : RunSource}
    (gives : runActs rd name fuel run e = some (as, made)) (formed : S.actsFormed as = true) :
    (S.applyAll as).has name = true ∧ (S.applyAll as).temporaryReference name = true := by
  cases fuel with
  | zero => unfold runActs at gives; cases gives
  | succ fuel =>
    obtain ⟨bs, _, ls, _, us, _, _, _, parts, rfl⟩ := run_cases gives
    obtain ⟨first, last⟩ := RootTypes.formed_append formed
    have w1 := RootTypes.applyAll_wf laws w first
    rw [State.applyAll_append]
    generalize S.applyAll (bs ++ ls ++ us) = M at last w1 ⊢
    cases parts.forms with
    | known => exact run_forms_temporary laws w1 (.inl ⟨_, _, _, _, _, _, rfl⟩) (RootTypes.formed_cons last).1
    | part => exact run_forms_temporary laws w1 (.inr ⟨_, _, _, _, _, _, _, rfl⟩) (RootTypes.formed_cons last).1
    | below =>
      obtain ⟨one, two⟩ := RootTypes.formed_cons last
      exact run_forms_temporary laws (RootTypes.perform_wf laws w1 one) (.inr ⟨_, _, _, _, _, _, _, rfl⟩)
        (RootTypes.formed_cons two).1

/-- The state knows whose value `ref` is: a binding's current version has it, or it is a
temporary. -/
def HeldOrTemporary (S : State σ) (ref : String) : Prop :=
  (∃ r ver, S.rootVer r = some ver ∧ HeldBy S ver (S.canon ref)) ∨
    S.has (S.canon ref) = true ∧ S.temporaryReference (S.canon ref) = true

/-- After acts that consume no binding, a reference no root holds is a temporary. -/
theorem HeldOrTemporary.unheld (laws : StateLaws σ) {S : State σ} {ref : String} (either : HeldOrTemporary S ref)
    (w : WF S) (known : FormsProof.Known S ref) {acts : List (Act σ)} (formed : S.actsFormed acts = true)
    (args : Formed.ArgumentActs acts) (still : ∀ x k, Act.write x [] .consumed k ∉ acts)
    (empty : (S.applyAll acts).holdersOf ref = []) :
    (S.applyAll acts).temporaryReference ((S.applyAll acts).canon ref) = true := by
  rcases either with ⟨r, ver, at_, held⟩ | ⟨has_, temp⟩
  · exact absurd empty (held_after laws w formed args (fun x k mem => absurd mem (still x k)) at_ held known)
  · rw [(operands_keep laws w formed args).2.2.2 ref known]
    exact exchange_unbound laws w.wellFormed formed args has_ temp

/-- The version a reference was read whole of still has it after acts that consume no
binding. -/
theorem read_held_after (laws : StateLaws σ) {name r ver : String} {rest : List (Act σ)} {S : State σ} (w : WF S)
    (formed : S.actsFormed (.read name r [] :: rest) = true) (args : Formed.ArgumentActs rest)
    (plain : S.formal? r = none) (at_ : S.rootVer r = some ver) :
    HeldBy (S.applyAll (.read name r [] :: rest)) ver ((S.applyAll (.read name r [] :: rest)).canon name) := by
  obtain ⟨one, more⟩ := RootTypes.formed_cons formed
  have w1 := RootTypes.perform_wf laws w one
  have held := read_heldBy laws w one plain at_
  have known : FormsProof.Known (S.perform (.read name r [])) name := by
    cases alias_ : (S.perform (.read name r [])).aliases.lookup name with
    | some y => exact .inr (by rw [alias_]; rfl)
    | none =>
      obtain ⟨n, mem, called, _⟩ := held
      rw [ValueActs.canon_unaliased alias_] at called
      have has_ := has_of_mem mem
      rw [called] at has_
      exact .inl has_
  obtain ⟨_, _, nodes, canon⟩ := operands_keep laws w1 more args
  change HeldBy ((S.perform (.read name r [])).applyAll rest) ver
    (((S.perform (.read name r [])).applyAll rest).canon name)
  rw [canon _ known]
  exact held.later nodes

/-- A reference read whole out of a binding is what the store held there, and the version
it was read of still has it after acts that consume no binding. -/
theorem exchange_read_held (laws : StateLaws σ) {act : ActId} {name r : String} {rest : List (Act σ)} {S : State σ}
    {a : ArrivalAt σ} {v z : SValuation} (w : WF S) (formed : S.actsFormed (.read name r [] :: rest) = true)
    (args : Formed.ArgumentActs rest) (plain : S.formal? r = none) (placed : a.place r = some (Place.binding act r))
    (cv : CoversUnder σ S a v) (carry : FormsProof.Carried S (S.applyAll (.read name r [] :: rest)) v z) {g : Held}
    (content : contentIn (evalAll σ z (S.applyAll (.read name r [] :: rest)))
      ((S.applyAll (.read name r [] :: rest)).canon name) = some g) :
    ∃ ver, S.rootVer r = some ver ∧ HeldBy (S.applyAll (.read name r [] :: rest)) ver
      ((S.applyAll (.read name r [] :: rest)).canon name) ∧ a.store.root? (.binding act r) = some g := by
  obtain ⟨one, more⟩ := RootTypes.formed_cons formed
  have w1 := RootTypes.perform_wf laws w one
  obtain ⟨ver, _, at_, found⟩ := read_version one
  change contentIn (evalAll σ z ((S.perform (.read name r [])).applyAll rest))
    (((S.perform (.read name r [])).applyAll rest).canon name) = some g at content
  have now : HeldBy ((S.perform (.read name r [])).applyAll rest) ver
      (((S.perform (.read name r [])).applyAll rest).canon name) := read_held_after laws w formed args plain at_
  have stored : a.store.root? (.binding act r) = some g := by
    have value := now.content (RootTypes.applyAll_wf laws w1 more).wellFormed content
    have old : S.has ver = true := by
      unfold State.has
      rw [found]
      rfl
    have same := carry.content old
    change contentIn (evalAll σ z ((S.perform (.read name r [])).applyAll rest)) ver = _ at same
    obtain ⟨p, loc, agrees⟩ := cv.2.2.2.1 (r, ver) (StateProof.mem_of_lookup _ at_)
    cases Option.some.inj (placed.symm.trans loc)
    unfold RootAgreement at agrees
    rw [plain] at agrees
    exact agrees.1.trans (same.symm.trans value)
  exact ⟨ver, at_, now, stored⟩

/-- The reference an operand is reached through, after the operand's acts. The store is
used only for the binding the acts read it from: what they consume held words. -/
theorem exchange_operand_held (laws : StateLaws σ) {act : ActId} {rd : ActReads σ} {name : String} {fuel : Nat}
    {operand : Tree} {as : List (Act σ)} {l : PlaceAt} {S : State σ} {a : ArrivalAt σ} {t : Store} {v z : SValuation}
    (made : placeActs rd name fuel operand = some (as, l)) (w : WF S) (formed : S.actsFormed as = true)
    (plain : ∀ x r, List.lookup x rd.names = some r → S.formal? r = none)
    (placed : ∀ x r, List.lookup x rd.names = some r → a.place r = some (Place.binding act r))
    (cv : CoversUnder σ S a v) (carry : FormsProof.Carried S (S.applyAll as) v z)
    (words : ExchangeWords act a.store t as)
    {ref : String} (via : l.through = some ref) {g : Held}
    (content : contentIn (evalAll σ z (S.applyAll as)) ((S.applyAll as).canon ref) = some g)
    (refers : g.targets.isNone = false) : HeldOrTemporary (S.applyAll as) ref := by
  cases fuel with
  | zero => unfold placeActs at made; cases made
  | succ fuel =>
  have args := (Formed.argument_walks rd (fuel + 1)).place _ _ _ made
  obtain ⟨x, r, _, _, scope, form⟩ := place_cases made
  rcases form with ⟨_, _, _, direct, _⟩ | ⟨_, _, _, rest, _, _, _, rfl, _, through, _⟩ |
    ⟨_, _, _, _, front, _, tail, _, _, _, _, gives, _, rfl, _, through, _⟩
  · rw [via] at direct
    cases direct
  · obtain rfl : ref = name ++ " reference" := Option.some.inj (via.symm.trans through)
    obtain ⟨one, more⟩ := RootTypes.formed_cons formed
    have w1 := RootTypes.perform_wf laws w one
    have later : Formed.ArgumentActs rest := fun act mem => args act (List.mem_cons_of_mem _ mem)
    obtain ⟨ver, at_, now, stored⟩ := exchange_read_held laws w formed later (plain x.text r scope)
      (placed x.text r scope) cv carry content
    have away : ∀ y k, Act.write y [] .consumed k ∈ rest → y ≠ r := by
      intro y k mem eq
      obtain ⟨u, n, before, word⟩ := words.word y k (List.mem_cons_of_mem _ mem)
      rw [eq] at word
      rcases before.roots (.binding act r) with same | gone
      · rw [same, stored] at word
        cases Option.some.inj word
        cases refers
      · rw [gone] at word
        cases word
    refine .inl ⟨r, ver, ?_, now⟩
    show ((S.perform (.read (name ++ " reference") r [])).applyAll rest).rootVer r = some ver
    exact (rootVer_after laws w1 more later away).trans (((perform_quiet laws w _ one rfl).1.rootVer r).trans at_)
  · obtain rfl : ref = name ++ " run" := Option.some.inj (via.symm.trans through)
    obtain ⟨first, more⟩ := RootTypes.formed_append formed
    have w1 := RootTypes.applyAll_wf laws w first
    have later : Formed.ArgumentActs tail := fun act mem => args act (List.mem_append_right _ mem)
    obtain ⟨has_, temp⟩ := run_temporary laws w gives first
    obtain ⟨_, _, nodes, canon⟩ := operands_keep laws w1 more later
    refine .inr ?_
    rw [State.applyAll_append, canon _ (.inl has_), w1.canon has_]
    obtain ⟨n, mem, called⟩ := has_iff.1 has_
    exact ⟨by rw [← called]; exact has_of_mem (nodes n mem), exchange_unbound laws w1.wellFormed more later has_ temp⟩

end Acts

namespace ExchangeSite

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The reference the first operand is reached through, where the walk of the second
begins. -/
theorem first_temporary (u : ExchangeSite R src m prior) (h : DescribePremises w permits src env start received)
    {v : SValuation} (hv : u.mid v) (cv : CoversUnder (R.setting src) (u.st.applyAll u.as) u.b v) {ref : String}
    (via : u.l.through = some ref) (empty : (u.st.applyAll u.as).holdersOf ref = []) :
    (u.st.applyAll u.as).temporaryReference ((u.st.applyAll u.as).canon ref) = true := by
  have edge := u.row.1
  obtain ⟨wf, acts⟩ := edge.formed h.accepts h.reads h.laws
  have front := (RootTypes.formed_append (RootTypes.formed_append acts).1).1
  have names := fun x r (scope : List.lookup x u.rd.names = some r) =>
    edge.named h.accepts h.reads h.laws u.lookup u.listed scope
  have placed : NamesPlaced u.rd.names u.f.readAct u.st u.a u.held := fun v hv cv x r scope =>
    OwnWriteApart.value_place (u.row.2.2 v hv cv) (names x r scope).2
  obtain ⟨v0, hv0, cv0, after⟩ := after_taken h.laws u.located.first
    ((operands_empty u.rd u.fuel).place _ _ _ u.firstActs) wf front (fun pre post eq x r scope => by
      have part := front
      rw [eq] at part
      rw [BindingKeys.formal_after h.laws r wf (RootTypes.formed_append part).1 fun act mem =>
        Formed.place_rootless u.firstActs act (by rw [eq]; exact List.mem_append_left _ mem)]
      exact (names x r scope).1) placed v hv cv
  obtain ⟨⟨_, _, place⟩, _⟩ := (u.firstIs h hv cv).2 ref via
  obtain ⟨g, _, _, content, _, _, sel⟩ := HeldReferences.through_parts place
  have refers : g.targets.isNone = false := by
    obtain ⟨_, shape, _⟩ := selected_below sel
    rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
  have either := exchange_operand_held h.laws u.firstActs (wellFormed_iff.1 wf) front
    (fun x r scope => (names x r scope).1) (placed v0 hv0 cv0) cv0 after.carried (u.wordsFirst h) via content refers
  exact either.unheld h.laws (wellFormed_iff.1 after.carried.after) (known_of_content content) (acts := []) rfl
    Formed.argument_nil (fun _ _ mem => by cases mem) empty

/-- The reference the second operand is reached through, after the reads of both places. -/
theorem second_temporary (u : ExchangeSite R src m prior) (h : DescribePremises w permits src env start received)
    {out : SValuation → Prop} (reads : ActsTaken (R.setting src) ((u.st.applyAll u.as).applyAll u.bs) [u.i, u.j]
      u.endWalk u.endWalk u.out out) (some_ : ∃ z, out z) {ref : String} (via : u.r.through = some ref)
    (empty : ((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j).holdersOf ref = []) :
    (((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j)).temporaryReference
      (((((u.st.applyAll u.as).applyAll u.bs).perform u.i).perform u.j).canon ref) = true := by
  have edge := u.located.edge.on
  obtain ⟨wf, acts⟩ := edge.formed h.accepts h.reads h.laws
  have front := (RootTypes.formed_append acts).1
  have names := fun x r (scope : List.lookup x u.rd.names = some r) =>
    edge.named h.accepts h.reads h.laws u.lookup u.listed scope
  have placed : NamesPlaced u.rd.names u.f.readAct (u.st.applyAll u.as) u.b u.mid := fun v hv cv x r scope =>
    OwnWriteApart.value_place (u.located.edge.placed v hv cv) (names x r scope).2
  obtain ⟨_, _, one, two⟩ := taken_split [u.i] (ys := [u.j]) reads
  obtain ⟨z, _, hz, cz, _⟩ := one_covered one (taken_from two some_)
  obtain ⟨v0, hv0, cv0, after⟩ := after_taken h.laws u.located.second
    ((operands_empty u.rd u.fuel).place _ _ _ u.secondActs) wf front (fun pre post eq x r scope => by
      have part := front
      rw [eq] at part
      rw [BindingKeys.formal_after h.laws r wf (RootTypes.formed_append part).1 fun act mem =>
        Formed.place_rootless u.secondActs act (by rw [eq]; exact List.mem_append_left _ mem)]
      exact (names x r scope).1) placed z hz cz
  obtain ⟨⟨_, _, place⟩, _⟩ := (u.secondIs h hz cz).2 ref via
  obtain ⟨g, _, _, content, _, _, sel⟩ := HeldReferences.through_parts place
  have refers : g.targets.isNone = false := by
    obtain ⟨_, shape, _⟩ := selected_below sel
    rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
  have either := exchange_operand_held h.laws u.secondActs (wellFormed_iff.1 wf) front
    (fun x r scope => (names x r scope).1) (placed v0 hv0 cv0) cv0 after.carried (u.words h) via content refers
  obtain ⟨_, last⟩ := u.located.last.on.formed h.accepts h.reads h.laws
  have reading : ∀ {q : PlaceAt} {n : String} {op : Act (R.setting src)}, q.reading n = some op →
      ∀ x k, op ≠ .write x [] .consumed k := by
    intro q n op is x k eq
    subst eq
    unfold PlaceAt.reading at is
    split at is
    · cases is
    · obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.1 is
      cases bad
  refine either.unheld h.laws (wellFormed_iff.1 after.carried.after) (known_of_content content) (acts := [u.i, u.j])
    (RootTypes.formed_append (xs := [u.i, u.j]) (ys := [u.c, u.d, .lit u.name .unit u.ty]) last).1
    (Formed.argument_cons (Formed.reading_argument _ _ _ u.ri)
      (Formed.argument_one (Formed.reading_argument _ _ _ u.rj))) (fun x k mem => ?_) empty
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with eq | eq
  · exact reading u.ri x k eq.symm
  · exact reading u.rj x k eq.symm

end ExchangeSite

end Kernel.DescribeProof
