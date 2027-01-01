module

public import Whitefoot.SafetyProof.SiteRows
public import Whitefoot.SiteSteps
public import Whitefoot.SoloTable

/-!
# No node of a site's state is the variable a quotient's certificate binds [OP-17, DER-1]

An operation's facts about a quotient bind a variable of their own, so a state
must have no node of its name. Every name an edge of a site's code gives has a
character that variable's lacks (`NamedCode`), and so has every name the state
chooses itself. So no state of the code has such a node (`states_free`,
`stateAt_free`), and none is made on the way along an edge (`actsFree`).
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges DescribeProof.Formed SiteSteps
open SoloArgumentNames (Free)

variable {src : Source}

theorem free_iff {σ : StateSetting} {s : State σ} : Free s ↔ ∀ n ∈ s.nodes, n.name ≠ "%quotient bound" := by
  constructor
  · intro free n mem same
    have has := has_of_mem mem
    rw [same] at has
    exact Bool.false_ne_true (free.symm.trans has)
  · intro each
    unfold Free State.has State.node?
    cases found : s.nodes.find? (·.name == "%quotient bound") with
    | none => rfl
    | some n =>
      have is : (n.name == "%quotient bound") = true :=
        List.find?_some (p := fun n : SNode σ => n.name == "%quotient bound") found
      exact absurd (eq_of_beq is) (each n (List.mem_of_find?_eq_some found))

/-- A state whose new names are unlike the variable has no node of its name
where the earlier one has none. -/
theorem free_from {σ : StateSetting} {s t : State σ} (h : NamesFrom s t) (free : Free s) : Free t :=
  free_iff.2 fun n mem => (h n mem).elim (free_iff.1 free n) Unlike.ne

theorem empty_free {σ : StateSetting} : Free ({} : State σ) := free_iff.2 fun _ mem => by cases mem

/-! ## Along an edge -/

/-- An operation taken as a value of its own keeps the name of its result. -/
theorem taken_names (s : SiteState src) {act : Act (siteStateSetting src)} (h : ActNames Unlike act) :
    ActNames Unlike (taken s act) := by
  unfold taken
  split
  · split
    · split
      · split <;> exact h
      · exact h
    · exact h
  · exact h

theorem siteAct_named (s : SiteState src) {act : Act (siteStateSetting src)} (h : ActNames Unlike act) :
    NamesFrom s (siteAct s act) :=
  (NamesFrom.perform s (taken_names s h)).over (siteAct_nodes s act)

theorem siteActs_named {acts : List (Act (siteStateSetting src))} (h : Batch acts) (s : SiteState src) :
    NamesFrom s (siteActs s acts) :=
  NamesFrom.fold acts (fun s act mem => siteAct_named s (h act mem).names) s

/-- Every state on the way along an edge of the code has no such node, where
the state it starts from has none. -/
theorem actsFree {s : SiteState src} {before after : List (Act (siteStateSetting src))}
    (h : Batch (before ++ after)) (free : Free s) : Free (siteActs s before) :=
  free_from (siteActs_named (fun act mem => h act (List.mem_append_left _ mem)) s) free

/-! ## The states of the code -/

theorem transfer_free {derives : SiteState src → Obligation → Bool} {lookup : SPt → Option (SiteState src)}
    {into : Into (siteStateSetting src) SPt} (acts : TransferActs Shaped into) (makes : TransferNamed into)
    (old : ∀ d ∈ into.deps, ∀ s, lookup d = some s → Free s) {st : SiteState src}
    (made : siteTransfer derives lookup into = some st) : Free st := by
  unfold siteTransfer at made
  obtain ⟨t, ruled, same⟩ := Option.map_eq_some_iff.1 made
  clear made
  subst same
  unfold siteTransferRule at ruled
  dsimp only at ruled
  refine free_from (NamesFrom.readMeasures t) ?_
  cases into with
  | entry sig =>
    cases ruled
    exact free_from (NamesFrom.entry sig) empty_free
  | step p as =>
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 ruled
    exact free_from (siteActs_named acts s) (old p List.mem_cons_self s at_)
  | header p as h =>
    obtain ⟨u, arrived, rfl⟩ := Option.map_eq_some_iff.1 ruled
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 arrived
    exact free_from ((siteActs_named acts s).trans (NamesFrom.header derives _ makes))
      (old p List.mem_cons_self s at_)
  | invariant p as inv site =>
    obtain ⟨u, arrived, rfl⟩ := Option.map_eq_some_iff.1 ruled
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 arrived
    exact free_from ((siteActs_named acts s).trans (NamesFrom.localInvariant derives _ inv site))
      (old p List.mem_cons_self s at_)
  | continuation p before info after =>
    obtain ⟨u, arrived, rfl⟩ := Option.map_eq_some_iff.1 ruled
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 arrived
    have first : Batch before := fun act mem => acts act (List.mem_append_left _ mem)
    have last : Batch after := fun act mem => acts act (List.mem_append_right _ mem)
    exact free_from (((siteActs_named first s).trans (NamesFrom.callContinuation _ makes)).trans
      (siteActs_named last _)) (old p List.mem_cons_self s at_)
  | join j fork inputs =>
    obtain ⟨s, at_, ruled⟩ := Option.bind_eq_some_iff.1 ruled
    obtain ⟨states, arms, ruled⟩ := Option.bind_eq_some_iff.1 ruled
    cases ruled
    have each : ∀ u ∈ states, Free u := by
      refine gives_mapM inputs (fun x mem => ?_) states arms
      intro u made
      obtain ⟨r, at_, rfl⟩ := Option.map_eq_some_iff.1 made
      exact free_from (siteActs_named (acts x mem) r)
        (old x.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem mem)) r at_)
    refine free_iff.2 fun n mem => ?_
    rcases NamesFrom.joined makes.1 s states n mem with here | ⟨u, among, here⟩ | new
    · exact free_iff.1 (old fork List.mem_cons_self s at_) n here
    · exact free_iff.1 (each u among) n here
    · exact new.ne

/-- What a code gives a point has the shapes and the names of the source's edges. -/
theorem NamedCode.into {c : SrcCode (siteStateSetting src)} (h : NamedCode c) (q : SPt) :
    TransferActs Shaped (SymCode.into c q : Into (siteStateSetting src) SPt) ∧
      TransferNamed (SymCode.into c q : Into (siteStateSetting src) SPt) := by
  change TransferActs Shaped (((c.table.find? (·.1 == q)).map (·.2)).getD (.step q [])) ∧
    TransferNamed (((c.table.find? (·.1 == q)).map (·.2)).getD (.step q []))
  cases found : c.table.find? (·.1 == q) with
  | none => exact ⟨fun _ mem => (by cases mem), trivial⟩
  | some x =>
    obtain ⟨p, into⟩ := x
    have mem := List.mem_of_find?_eq_some found
    refine ⟨?_, h.makes _ mem⟩
    have lists := h.table _ mem
    cases into with
    | entry => exact trivial
    | join j fork inputs => exact fun x there => lists x there
    | continuation p before info after =>
      intro act there
      rcases List.mem_append.1 there with there | there
      · exact lists (p, before) List.mem_cons_self act there
      · exact lists (p, after) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) act there
    | step p as => exact lists (p, as) List.mem_cons_self
    | header p as h => exact lists (p, as) List.mem_cons_self
    | invariant p as inv site => exact lists (p, as) List.mem_cons_self

variable {c : SrcCode (siteStateSetting src)} {derives : SiteState src → Obligation → Bool}

/-- **No state of a site's code has a node named as a quotient's bound
variable.** The derivation only selects facts, so it may be any. -/
theorem states_free (h : NamedCode c) {q : SPt} {s : SiteState src}
    (hit : (siteStatesOf c derives).lookup q = some s) : Free s :=
  SoloTable.prefix_induction c derives (fun _ s => Free s)
    (fun _ p _ _ _ old made => transfer_free (h.into p).1 (h.into p).2 old made) hit

theorem stateAt_free (h : NamedCode c) {q : SPt} {s : SiteState src}
    (hit : siteStateAt c derives q = some s) : Free s :=
  SoloTable.lookup_induction c derives (fun _ s => Free s)
    (fun p _ _ _ old made => transfer_free (h.into p).1 (h.into p).2 old made) hit

theorem withheld_named (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember) (w : Withheld) :
    NamedCode (withheldCode prm src f ms w) := (solo_named prm src f ms).withholding w

/-- At every act of an edge the site judges, before or after a launch. -/
theorem edge_free (h : NamedCode c) {p : SPt} {s : SiteState src} {from_ : Option (SiteState src)}
    {acts before after : List (Act (siteStateSetting src))}
    (edge : (p, from_, acts) ∈ siteEdges c (siteStatesOf c derives)) (split_ : acts = before ++ after)
    (start : Free s) : Free (siteActs s before) := by
  subst split_
  exact actsFree (h.edge edge) start

#print axioms states_free
#print axioms stateAt_free
#print axioms edge_free

end Kernel.SiteEdges
