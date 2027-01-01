module

public import Whitefoot.DescribeProof.Forms.Acts
public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeProof.Forms.NamesKept
public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.StateProof.Extend
public import Whitefoot.StateProof.Identities
public import Whitefoot.StateProof.Values

/-!
# Several values, and the one they make (part L8, #2124)

A return of several expressions evaluates them in order, and then its edge
makes one value of theirs, whose fields are the function's results. `does_exprs`
takes the acts of the evaluations beside the row, and leaves each value at its
name. `construct_taken` takes the act that makes the one value, where it is of
the type the act gives it.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing

section Construct

variable {σ : StateSetting}

/-- Where a second reading gives what the first does, so it is of a list. -/
theorem mapM_given {α β : Type} {g g' : α → Option β} : ∀ {l : List α} {r : List β},
    (∀ x ∈ l, ∀ y, g x = some y → g' x = some y) → l.mapM g = some r → l.mapM g' = some r
  | [], r, _, h => by
    rw [List.mapM_nil] at h ⊢
    exact h
  | x :: l, r, same, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, one, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, more, h⟩ := Option.bind_eq_some_iff.1 h
    rw [List.mapM_cons, same x List.mem_cons_self y one, mapM_given (fun z mem => same z (List.mem_cons_of_mem _ mem)) more]
    exact h

/-- The new value has the content its fields' values make, where that is of the
type the act gives it. -/
theorem construct_content (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name : String} {tag : Nat}
    {fields : List (SStep × String)} {ty : σ.Ty}
    (formed : (Act.construct name tag fields ty : Act σ).formedIn st = true) {ws : List Owned}
    (typed : σ.typed (.agg false tag (Parts.ofList (ws.map some))) ty = true) {v : SValuation}
    (values : (fields.map fun f => st.canon f.2).mapM (contentValue (evalAll σ v st)) = some ws) :
    contentIn (evalAll σ v (st.perform (.construct name tag fields ty))) name =
      some (.owned (.agg false tag (Parts.ofList (ws.map some)))) := by
  have formed' : (st.fresh name && fields.all fun f => st.readsVal f.2) = true := formed
  have fresh : st.fresh name = true := (Bool.and_eq_true_iff.1 formed').1
  have wf' := (ValueActs.perform_wf transfersExtend laws wf formed).2
  have nodes : (st.perform (.construct name tag fields ty)).nodes =
      ⟨name, .val (.construct tag (fields.map fun (s, x) => (s, st.canon x))), ty⟩ :: st.nodes :=
    addValue_new_nodes st name _ ty (fresh_parts fresh).1
  have mem : (⟨name, .val (.construct tag (fields.map fun (s, x) => (s, st.canon x))), ty⟩ : SNode σ) ∈
      (st.perform (.construct name tag fields ty)).nodes := by
    rw [nodes]
    exact List.mem_cons_self
  have later : (fields.map fun f => st.canon f.2).mapM
      (contentValue (evalAll σ v (st.perform (.construct name tag fields ty)))) = some ws := by
    refine mapM_given (fun x _ w value => ?_) values
    have value := contentValue_some value
    obtain ⟨n, there, eq⟩ := node_of_content value
    refine contentValue_of ?_
    rw [← eq] at value ⊢
    rw [content_sub v wf wf' (fun n mem => by rw [nodes]; exact List.mem_cons_of_mem _ mem) n there]
    exact value
  rw [node_content wf' v mem, evalNode_val rfl]
  have names : ((fields.map fun (s, x) => (s, st.canon x)).map (·.2)) = fields.map fun f => st.canon f.2 := by
    rw [List.map_map]
    rfl
  have content : nodeContent σ v (evalAll σ v (st.perform (.construct name tag fields ty)))
      (st.perform (.construct name tag fields ty)).tyOf
      ⟨name, .val (.construct tag (fields.map fun (s, x) => (s, st.canon x))), ty⟩ =
        some (.owned (.agg false tag (Parts.ofList (ws.map some)))) := by
    have reading : nodeContent σ v (evalAll σ v (st.perform (.construct name tag fields ty)))
        (st.perform (.construct name tag fields ty)).tyOf
        ⟨name, .val (.construct tag (fields.map fun (s, x) => (s, st.canon x))), ty⟩ =
          (((fields.map fun (s, x) => (s, st.canon x)).map (·.2)).mapM
            (contentValue (evalAll σ v (st.perform (.construct name tag fields ty))))).map
              fun ws => Held.owned (.agg false tag (Parts.ofList (ws.map some))) := rfl
    rw [reading, names, later]
    rfl
  have range : inTypeRange σ (.owned (.agg false tag (Parts.ofList (ws.map some)))) ty = true :=
    inTypeRange_of_typed laws typed
  rw [content]
  simp only [Option.filter_some, range, ↓reduceIte]

/-- **The act that makes one value of several is taken**, and its name has the
value. -/
theorem construct_taken (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name : String} {tag : Nat}
    {fields : List (SStep × String)} {ty : σ.Ty}
    (formed : (Act.construct name tag fields ty : Act σ).formedIn st = true) {a : ArrivalAt σ}
    {prior : SValuation → Prop} {ws : List Owned}
    (typed : σ.typed (.agg false tag (Parts.ofList (ws.map some))) ty = true)
    (values : ∀ v, prior v → CoversUnder σ st a v →
      (fields.map fun f => st.canon f.2).mapM (contentValue (evalAll σ v st)) = some ws) :
    ActsTaken σ st [.construct name tag fields ty] a a prior (FromAct st (.construct name tag fields ty) a a prior) ∧
      ∀ v, FromAct st (.construct name tag fields ty) a a prior v →
        contentIn (evalAll σ v (st.perform (.construct name tag fields ty)))
          ((st.perform (.construct name tag fields ty)).canon name) =
            some (.owned (.agg false tag (Parts.ofList (ws.map some)))) := by
  have formed' : (st.fresh name && fields.all fun f => st.readsVal f.2) = true := formed
  have fresh : st.fresh name = true := (Bool.and_eq_true_iff.1 formed').1
  have parts := fresh_parts fresh
  have nodes : (st.perform (.construct name tag fields ty)).nodes =
      ⟨name, .val (.construct tag (fields.map fun (s, x) => (s, st.canon x))), ty⟩ :: st.nodes :=
    addValue_new_nodes st name _ ty parts.1
  have canon : (st.perform (.construct name tag fields ty)).canon name = name :=
    addValue_canon_self (Option.isNone_iff_eq_none.1 parts.2.1) _ ty
  constructor
  · refine taken_here fun v holds covers => ?_
    have content := construct_content laws wf formed typed (values v holds covers)
    refine ⟨rfl, fun n mem new => ?_⟩
    rw [nodes] at mem
    rcases List.mem_cons.1 mem with rfl | mem
    · refine ⟨by rw [content]; rfl, fun h is => ?_⟩
      rw [content] at is
      obtain rfl := Option.some.inj is
      show (inTypeRange σ _ ty && σ.typed _ ty) = true
      rw [inTypeRange_of_typed laws typed]
      exact typed
    · rw [has_of_mem mem] at new
      cases new
  · intro v from_
    rw [canon]
    obtain ⟨u, holds, covers, keeps⟩ := fromAct_keeps from_
    refine construct_content laws wf formed typed (mapM_given (fun x _ w value => ?_) (values u holds covers))
    have value := contentValue_some value
    obtain ⟨n, there, eq⟩ := node_of_content value
    refine contentValue_of ?_
    rw [← eq] at value ⊢
    rw [← keeps n there]
    exact value

end Construct

section Evaluate

open DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
  {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
  {pos : SPos} {w : Tree → Tree} {Post : Store → List RowEvent → Control SourcePt → Prop}

/-- Expressions evaluated in their order: the acts of each are taken, and each
name they give a value has it at the end. The type of each value is read
just after the acts of its expression. No expression borrows a place, so a later
one that stops needs nothing of the places of those before it. -/
theorem does_exprs (expressions : ExpressionsTake R src env entryStart m prior) (laws : StateLaws (R.setting src))
    (wf : st0.WellFormed = true)
    (formed : ∀ acts after, (SPt.of f.point, some st0, acts ++ after) ∈ (R.symbolic src).transfers (R.derives src) →
      st0.actsFormed acts = true)
    (ordinary : (R.code src).preparationNames f.point = none) (ready : Ready m s f)
    (at_ : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reads : (tree, rd, fuel, pos, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (nm : Nat → String) : ∀ (l : List (Tree × Nat)) {parts : List (List (Act (R.setting src)) × String)},
    (∀ x ∈ l, (pos, w x.1) ∈ typedExprs fn) → (∀ x ∈ l, RowOrigin R src f fn rd pos w x.1) →
    (∀ x ∈ l, borrowedOutright x.1 = none) →
    (l.mapM fun (e, i) => exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      (nm i) e) = some parts →
    ∀ {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
      {acc : List RowEvent} {k : List Held → Row SourcePt},
    Along R src m prior s f st0 inputs done a held → OnEdge R src f st0 (done ++ parts.flatMap (·.1)) →
    Stood R src m s f st0 strand (withExprs (R.params src) (R.source src) f.readAct rd.names fuel (l.map (·.1)) k)
      acc done a →
    (∀ hs b out acc, hs.length = l.length →
      Along R src m prior s f st0 inputs (done ++ parts.flatMap (·.1)) b out →
      ActsTaken (R.setting src) (st0.applyAll done) (parts.flatMap (·.1)) a b held out →
      Stood R src m s f st0 strand (k hs) acc (done ++ parts.flatMap (·.1)) b →
      (∀ p ∈ (l.map Prod.fst).zip hs, ∀ ty, rd.exprTy p.1 = some ty →
        typedHeld (R.setting src) p.2 ty = true) →
      (∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ parts.flatMap (·.1))) b v →
        ∀ (i : Nat) (p : List (Act (R.setting src)) × String) (h : Held), parts[i]? = some p → hs[i]? = some h →
          contentIn (evalAll (R.setting src) v (st0.applyAll (done ++ parts.flatMap (·.1))))
            ((st0.applyAll (done ++ parts.flatMap (·.1))).canon p.2) = some h) →
      Does strand.reach Post (R.SiteReached src) (k hs) b.store acc) →
    Does strand.reach Post (R.SiteReached src)
      (withExprs (R.params src) (R.source src) f.readAct rd.names fuel (l.map (·.1)) k) a.store acc
  | [], parts, _, _, _, gives, done, a, held, acc, k, along, edge, stood, rest => by
    rw [List.mapM_nil] at gives
    obtain rfl := Option.some.inj gives
    have none_ : done ++ ([] : List (List (Act (R.setting src)) × String)).flatMap (·.1) = done := List.append_nil _
    refine rest [] a held acc rfl ?_ (.nil _ _ _) ?_ (fun _ h => by cases h) fun _ _ _ _ _ _ at_ _ => by simp at at_
    · rw [none_]
      exact along
    · rw [none_]
      exact stood
  | (e, i) :: l, parts, inside, origins, values, gives, done, a, held, acc, k, along, edge, stood, rest => by
    rw [List.mapM_cons] at gives
    obtain ⟨⟨acts, x⟩, one, gives⟩ := Option.bind_eq_some_iff.1 gives
    obtain ⟨more, others, gives⟩ := Option.bind_eq_some_iff.1 gives
    obtain rfl := Option.some.inj gives
    have one : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel (nm i) e =
      some (acts, x) := one
    have split_ : done ++ ((acts, x) :: more).flatMap (·.1) = (done ++ acts) ++ more.flatMap (·.1) := by
      rw [List.flatMap_cons, List.append_assoc]
    have edge : OnEdge R src f st0 ((done ++ acts) ++ more.flatMap (·.1)) := by
      rw [← split_]
      exact edge
    have rootless : ∀ p ∈ more, Rootless p.1 := by
      intro p mem
      have all : Gives (l.mapM fun (e, i) => exprActs (R.params src) (R.stateParams src) (R.source src) rd
          (R.setting src).truth fuel (nm i) e) fun ps => ∀ p ∈ ps, Rootless p.1 :=
        gives_mapM l fun ⟨_, _⟩ _ y found => expr_rootless (x := y.2) found
      exact all _ others p mem
    have here : (pos, w e) ∈ typedExprs fn := inside (e, i) List.mem_cons_self
    have stood : Stood R src m s f st0 strand (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e
        fun h => withExprs (R.params src) (R.source src) f.readAct rd.names fuel (l.map fun x => x.1)
          fun hs => k (h :: hs)) acc done a := stood
    show Does strand.reach Post (R.SiteReached src) (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e
      fun h => withExprs (R.params src) (R.source src) f.readAct rd.names fuel (l.map fun x => x.1)
        fun hs => k (h :: hs)) a.store acc
    refine does_expr_typed expressions ordinary ready at_ fn_ reads here (origins (e, i) List.mem_cons_self) one along edge.before stood
      (fun borrow => absurd (values (e, i) List.mem_cons_self) borrow) ?_
    intro h b out acc along' taken stood says
    refine does_exprs expressions laws wf formed ordinary ready at_ fn_ reads nm l
      (fun x mem => inside x (List.mem_cons_of_mem _ mem)) (fun x mem => origins x (List.mem_cons_of_mem _ mem))
      (fun x mem => values x (List.mem_cons_of_mem _ mem)) others along' edge stood ?_
    intro hs b' out' acc' len along'' taken' stood' typed says'
    have before : st0.applyAll (done ++ acts) = (st0.applyAll done).applyAll acts := State.applyAll_append _ _ _
    have taken'' : ActsTaken (R.setting src) (st0.applyAll done) (((acts, x) :: more).flatMap (·.1)) a b' held out' := by
      rw [List.flatMap_cons]
      exact taken.append (by rw [← before]; exact taken')
    refine rest (h :: hs) b' out' acc' (by rw [List.length_cons, List.length_cons, len]) (by rw [split_]; exact along'')
      taken'' (by rw [split_]; exact stood') ?_ ?_
    · intro p mem ty type
      rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at mem
      rcases mem with rfl | mem
      · obtain ⟨after, there⟩ := edge.before
        obtain ⟨_, u, holds, covers⟩ := acts_covered laws along'.taken wf (formed _ after there) along'.admits
        exact (says u holds covers).2 ty type
      · exact typed p mem ty type
    rw [split_]
    intro v holds covers j p h' atp ath
    cases j with
    | succ j =>
      rw [List.getElem?_cons_succ] at atp ath
      exact says' v holds covers j p h' atp ath
    | zero =>
      rw [List.getElem?_cons_zero] at atp ath
      obtain rfl := Option.some.inj atp
      obtain rfl := Option.some.inj ath
      obtain ⟨after, there⟩ := edge
      have all := formed _ _ there
      rw [actsFormed_append, Bool.and_eq_true] at all
      have parts_ := Identities.acts_ok laws (done ++ acts) st0 wf
        (formed (done ++ acts) (more.flatMap (·.1) ++ after) (by rw [← List.append_assoc]; exact there))
      have formed' : (st0.applyAll (done ++ acts)).actsFormed (more.flatMap (·.1)) = true := all.2
      have kept := rootless_kept laws taken' parts_.2 formed' (rootless_flat rootless)
        (fun u holds covers => (says u holds covers).1) v holds
      rw [← State.applyAll_append] at kept
      exact kept covers

end Evaluate

end FormsProof

end Kernel
