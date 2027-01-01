module

public import Whitefoot.DescribeProof.DeclaredCalls
public import Whitefoot.DescribeProof.KnownReferents.Evaluation
public import Whitefoot.DescribeProof.RootTypes.Names

/-!
# The operands of expressions and calls (part L8, #2193)

Each side of an exchange is either a borrow or a reference read by name.
The targets are therefore subject to the same restriction as a borrow,
including when the name is read without an explicit dereference. The
arguments of a call are operands of its expression even when paired with
formal parameters, or read specially for an in-place update.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open _root_.Kernel.DescribeProof.Formed (Gives gives_none gives_some gives_any gives_bind gives_map gives_mapM)

variable {σ : StateSetting} {F : Fixes} {rd : ActReads σ} {A : Tree → Prop}
  {prm : RowParams} {src : Source} {sp : SourceStateParams σ}
  {fuel : Nat} {e a p : Tree} {ck : List Tree} {as : List (Act σ)} {name v : String}

def Args (A : Tree → Prop) (e : Tree) : Prop := ∀ a ∈ operandsOf e, A a

theorem args_call (h : Args A e) (hk : e.kids = [.node "call" ck]) :
    ∀ a ∈ (callArgs ck).map (·.2), A a := by
  unfold Args operandsOf at h
  rw [hk] at h
  exact h

theorem referred_input (I : Inputs F rd A) (ok : A a) (h : referredPlace? a = some p) :
    PathInput F rd A false p := by
  unfold referredPlace? at h
  split at h
  · next amp t hk =>
    cases h
    exact I.borrow a amp p ok hk
  · next base _ =>
    cases h
    intro x steps kids
    have eq : [Tree.node "psuffix" [wordLeaf "^"]] = steps := (List.cons.inj kids).2
    subst steps
    refine ⟨fun _ _ _ => .inr rfl, fun s hs o a rest shape => ?_⟩
    rw [List.mem_singleton.1 hs] at shape
    cases shape
  · cases h

theorem exchange_walks (I : Inputs F rd A) (args : ∀ a ∈ (callArgs ck).map (·.2), A a)
    {q : Tree} (pair : exchangedPlaces ck = some (p, q)) :
    Gives (exchangeActs rd fuel name p q) fun x => Walks F x.1 := by
  have both : PathInput F rd A false p ∧ PathInput F rd A false q := by
    unfold exchangedPlaces at pair
    split at pair
    · next one two got =>
      cases pair
      have each := gives_mapM (f := fun x => referredPlace? x.2) (P := PathInput F rd A false) (callArgs ck)
        (fun x hx y hy => referred_input I (args _ (List.mem_map_of_mem hx)) hy) _ got
      exact ⟨each _ List.mem_cons_self, each _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · cases pair
  have ev := evaluations I fuel
  have left : WrittenStem s!"{name} first written" :=
    ⟨name ++ " first ", by rw [String.append_assoc]; rfl⟩
  have right : WrittenStem s!"{name} second written" :=
    ⟨name ++ " second ", by rw [String.append_assoc]; rfl⟩
  unfold exchangeActs
  refine gives_bind (ev.place _ _ both.1) fun ⟨_, _⟩ ha => ?_
  refine gives_bind (ev.place _ _ both.2) fun ⟨_, _⟩ hb => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (reading_calm (F := F) _ _) fun _ h1 => ?_
  refine gives_bind (reading_calm (F := F) _ _) fun _ h2 => ?_
  refine gives_bind (writing_calm ha.2 _ _ left) fun _ h3 => ?_
  refine gives_bind (writing_calm hb.2 _ _ right) fun _ h4 => ?_
  exact gives_some ((ha.1.append hb.1).append (.calm h1 (.calm h2 (.calm h3 (.calm h4 (walks_one trivial))))))

theorem operand_walks (I : Inputs F rd A) {args : List Tree} (ok : ∀ a ∈ args, A a) (N : Nat → String) :
    Gives (args.zipIdx.mapM fun (a, i) => atomActs rd (N i) fuel a) fun ps => ∀ x ∈ ps, Walks F x.1 :=
  gives_mapM _ fun ⟨a, i⟩ mem => (evaluations I fuel).atom (N i) a (ok a (zipped_mem mem))

theorem expr_walks (I : Inputs F rd A) (ok : Args A e) {truth : σ.Ty}
    (h : exprActs prm sp src rd truth fuel name e = some (as, v)) : Walks F as := by
  have ev := evaluations I fuel
  let N := fun i : Nat => s!"{name} operand {i}"
  suffices Gives (exprActs prm sp src rd truth fuel name e) fun x => Walks F x.1 from this _ h
  unfold exprActs
  dsimp only
  split
  · next a op b hk =>
    unfold Args operandsOf at ok
    rw [hk] at ok
    have ok : ∀ t ∈ [a, b], A t := ok
    refine gives_bind (ev.atom _ _ (ok a List.mem_cons_self)) fun ⟨_, _⟩ ha => ?_
    refine gives_bind (ev.atom _ _ (ok b (List.mem_cons_of_mem _ List.mem_cons_self))) fun ⟨_, _⟩ hb => ?_
    exact gives_bind (gives_any _) fun _ _ => gives_some ((ha.append hb).append (walks_one trivial))
  · next ak hk =>
    unfold Args operandsOf at ok
    rw [hk] at ok
    exact ev.atom _ _ (ok _ List.mem_cons_self)
  · next row rest hk =>
    unfold Args operandsOf at ok
    rw [hk] at ok
    have ok : ∀ a ∈ rest.filter (·.prod == "atom"), A a := ok
    exact gives_bind (operand_walks I ok N) fun _ all => gives_some ((walks_flat all).append (walks_one trivial))
  · next ck hk =>
    have args := args_call ok hk
    split
    · split
      · exact gives_none
      · refine gives_bind (operand_walks I args N) fun _ all => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some ((walks_flat all).append (walks_one trivial))
    · intro res got
      obtain ⟨⟨p, q⟩, pair, got⟩ := Option.bind_eq_some_iff.1 got
      exact exchange_walks I args pair res got
    · exact gives_bind (gives_any _) fun _ _ => gives_some (walks_one trivial)
    · refine gives_bind (operand_walks I args N) fun _ all => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some ((walks_flat all).append (walks_one trivial))
    · exact gives_none
  · exact gives_none

theorem target_walks (I : Inputs F rd A) (path : PathInput F rd A false p)
    (stem : WrittenStem name) (h : targetActs rd fuel name v p = some as) : Walks F as := by
  unfold targetActs at h
  obtain ⟨⟨acts, q⟩, got, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨act, write, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have before := (evaluations I fuel).place _ _ path _ got
  exact before.1.append (walks_one (writing_calm before.2 _ _ stem act write))

/-! ## Which atoms a declared call evaluates -/

def Arguments (A : Tree → Prop) (args : List (String × Tree)) : Prop := ∀ x ∈ args, A x.2

theorem paired_args (ok : Args A e) (hk : e.kids = [.node "call" ck]) (params : List String) :
    Arguments A (((callArgs ck).zip params).map fun ((_, a), p) => (p, a)) := by
  intro x hx
  obtain ⟨⟨⟨n, a⟩, p⟩, hm, rfl⟩ := List.mem_map.1 hx
  exact args_call ok hk _ (List.mem_map.2 ⟨(n, a), (List.of_mem_zip hm).1, rfl⟩)

theorem call_args (ok : Args A e) {g : SourceFn} {args : List (String × Tree)}
    (called : callOf prm src e = some (g, args)) : Arguments A args := by
  unfold callOf at called
  split at called
  · next ck hk =>
    split at called
    · cases called
    · split at called
      · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 called
        cases eq
        exact paired_args ok hk _
      · cases called
  · cases called

variable {dc : DeclaredCall σ} {nm : String → String} {result site : String} {info : CallInfo σ}

theorem instance_args {caller : String} {mark : Option String} {t : CallTarget} {ts : List Tree}
    (h : instanceOf? prm src caller mark e = some (t, ts)) :
    ∃ ck, e.kids = [.node "call" ck] ∧ ts = (callArgs ck).map (·.2) := by
  unfold instanceOf? at h
  split at h
  · next ck hk =>
    split at h
    · cases h
    · split at h
      · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 h
        cases eq
        exact ⟨ck, hk, rfl⟩
      · cases h
  · cases h

theorem target_args (ok : Args A e) {caller : String} {mark : Option String} {t : CallTarget} {ts : List Tree}
    (h : instanceOf? prm src caller mark e = some (t, ts)) : Arguments A ((t.params.map (·.1)).zip ts) := by
  obtain ⟨ck, hk, rfl⟩ := instance_args h
  exact fun _ mem => args_call ok hk _ (List.of_mem_zip mem).2

/-- Judging a call by a formal leaves it the same atoms. -/
theorem judged_args {caller : String} {args : List (String × Tree)} (all : Arguments A args) :
    Arguments A (sp.judgedArgs caller e args) := fun _ mem =>
  have ⟨y, there, same⟩ := judgedArgs_from mem
  same ▸ all y there

theorem declared_args (ok : Args A e) {caller : String}
    (decl : declaredCall? prm sp src caller e = some dc) : Arguments A dc.args := by
  unfold declaredCall? at decl
  cases called : callOf prm src e with
  | some pair =>
    obtain ⟨g, as⟩ := pair
    simp only [called] at decl
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 decl
    exact judged_args (call_args ok called)
  | none =>
    cases inst : instanceOf? prm src caller none e with
    | some pair =>
      obtain ⟨t, ts⟩ := pair
      simp only [called, inst] at decl
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 decl
      exact judged_args (target_args ok inst)
    | none =>
      simp only [called, inst] at decl
      split at decl
      · next ck hk =>
        split at decl
        · cases decl
        · split at decl
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 decl
            exact judged_args (paired_args ok hk _)
          · cases decl
      · cases decl

/-- The operands of a transfer are operands of the expression returned. -/
theorem tail_args (ok : Args A e) {fn : SourceFn}
    (decl : declaredTail? prm sp src fn e = some dc) : Arguments A dc.args := by
  obtain ⟨_, _, _, passed⟩ := CallEdges.declared_tail decl
  unfold tailArgs at passed
  split at passed
  · next ck hk =>
    have same : (callArgs ck).map (·.2) = dc.args.map (·.2) := by
      split at passed
      · split at passed
        · split at passed
          · exact Option.some.inj passed
          · cases passed
        · cases passed
      · cases passed
    intro x mem
    refine args_call ok hk _ ?_
    rw [same]
    exact List.mem_map_of_mem mem
  · cases passed

theorem info_walks {value : String → Tree → Option (List (Act σ) × String)}
    (each : ∀ name a, A a → Gives (value name a) fun x => Walks F x.1) (args : Arguments A dc.args)
    (h : callInfoBy value dc nm result site = some (as, info)) : Walks F as := by
  unfold callInfoBy at h
  obtain ⟨parts, made, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  have all := gives_mapM (P := fun y : String × List (Act σ) × String × Bool => Walks F y.2.1) dc.args
    (fun x hx => gives_bind (gives_any _) fun _ _ =>
      gives_bind (each _ _ (args x hx)) fun _ h' => gives_some h') parts made
  exact walks_flat all

theorem call_walks (I : Inputs F rd A) (args : Arguments A dc.args)
    (h : callInfoOf rd fuel dc nm result site = some (as, info)) : Walks F as :=
  info_walks (evaluations I fuel).atom args h

theorem start_walks {caller : String} (I : Inputs F rd A) (ok : Args A e)
    (h : startCall prm sp src caller rd fuel e nm result site = some (as, info)) : Walks F as := by
  unfold startCall at h
  obtain ⟨⟨g, args⟩, called, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨_, _⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, h⟩ := RootTypes.guarded h
  cases h
  refine call_walks I (judged_args ?_) made
  rcases started_cases called with ⟨_, spawned, _⟩ | ⟨_, _, _, inst, _, rfl⟩
  · clear called
    have called := spawned
    unfold spawnOf at called
    split at called
    · next ck spawned =>
      have hk : e.kids = [.node "call" ck] := by
        unfold spawnCall? at spawned
        split at spawned
        · next hk =>
          split at spawned
          · cases spawned
            exact hk
          · cases spawned
        · cases spawned
      split at called
      · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 called
        cases eq
        exact paired_args ok hk _
      · cases called
    · cases called
  · exact target_args ok inst

theorem update_walks (I : Inputs F rd A) (args : Arguments A dc.args) {param : String} {place : Tree}
    (path : PathInput F rd A false place) {ver : String} {put : Act σ}
    (stem : WrittenStem ver) (h : updateActs rd fuel dc param place nm result site ver = some (as, info, put)) : Walks F as ∧ Calm F put := by
  unfold updateActs at h
  dsimp only at h
  obtain ⟨⟨acts, q⟩, got, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨walk, out⟩ := (evaluations I fuel).place _ _ path _ got
  have given : ∀ {take : Act σ} (old : String), Calm F take → ∀ n a, A a →
      Gives (if n == old then some (acts ++ [take], old) else atomActs rd n fuel a)
        fun x => Walks F x.1 := by
    intro take old c n a ha
    split
    · exact gives_some (walk.append (walks_one c))
    · exact (evaluations I fuel).atom _ _ ha
  dsimp only at h
  split at h
  all_goals
    obtain ⟨⟨take, write⟩, which, h⟩ := Option.bind_eq_some_iff.1 h
    cases which
  all_goals
    obtain ⟨⟨before, call⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine ⟨info_walks ?_ args made, ?_⟩
    · apply given
      exact trivial
    first
      | exact ⟨stem, _, rfl⟩
      | exact ⟨out.root rfl _ (by assumption), out.direct (by assumption) _ (by assumption), fun e => nomatch e⟩

end Kernel.DescribeProof.KnownReferents
