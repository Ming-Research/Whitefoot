module

public import Whitefoot.DescribeProof.Expressions.Operations

/-!
# An expression that constructs a value (part L8, #2182)

A construction evaluates the atom written for each field, in order, and holds their
values in the order its type declares the fields [GRAM-8]. Its acts are those of the
atoms and then the one that names the value (`construct_named`). The row finds each
field's value by its label, and the acts find the name of its value the same way, so
the two choose the same atoms (`fields_chosen`). `construction_taken` puts them
together. A struct or variant without a field writes none and is a literal of the acts.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open StateProof StateProof.Growing StateProof.ValueActs RootTypes
open DescribeProof.Formed (Rootless expr_rootless)

/-! ## The act -/

section TheAct

variable {σ : StateSetting}

/-- **A construction's act.** Where each field's name stands for a value, the act is
taken and its name stands for the aggregate of the values. -/
theorem construct_named (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name : String} {tag : Nat}
    {fields : List (SStep × String)} {ty : σ.Ty} (formed : (Act.construct name tag fields ty).formedIn st = true)
    (a : ArrivalAt σ) {v : SValuation} {ws : List Owned} (len : (fields.map (·.2)).length = ws.length)
    (holds : ∀ x w, (x, w) ∈ (fields.map (·.2)).zip ws → contentIn (evalAll σ v st) (st.canon x) = some (.owned w))
    (typed : typedHeld σ (.owned (.agg false tag (Parts.ofList (ws.map some)))) ty = true) :
    Named st (.construct name tag fields ty) name a v (.owned (.agg false tag (Parts.ofList (ws.map some)))) := by
  have fresh : st.fresh name = true := by
    have parts : (st.fresh name && fields.all fun f => st.readsVal f.2) = true := formed
    exact (Bool.and_eq_true_iff.1 parts).1
  obtain ⟨new, alias_, made, _⟩ := fresh_parts fresh
  have alias_ : st.aliases.lookup name = none := Option.isNone_iff_eq_none.mp alias_
  have wf' := (perform_wf transfersExtend laws wf formed).2
  obtain ⟨value, is⟩ : ∃ value : SVal, value = .construct tag (fields.map fun (s, x) => (s, st.canon x)) := ⟨_, rfl⟩
  have wf' : (st.addValue name value ty).WellFormed = true := by
    rw [is]
    exact wf'
  have named : ReadNamed st name (st.addValue name value ty) :=
    readNamed_addValue new alias_ (ne_entry_of_made made) _ _
  have self : (st.addValue name value ty).canon name = name := addValue_canon_self alias_ _ _
  have nodes := addValue_new_nodes st name value ty new
  have mem : (⟨name, .val value, ty⟩ : SNode σ) ∈ (st.addValue name value ty).nodes := by
    rw [nodes]
    exact List.mem_cons_self
  have kept : ∀ k ∈ st.nodes, k ∈ (st.addValue name value ty).nodes := fun k hk => by
    rw [nodes]
    exact List.mem_cons_of_mem _ hk
  have operands : ((fields.map (·.2)).map st.canon).mapM
      (contentValue (evalAll σ v (st.addValue name value ty))) = some ws := by
    refine mapM_contents (by rw [List.length_map]; exact len) fun y u mem' => ?_
    rw [List.zip_map_left] at mem'
    obtain ⟨⟨x, u'⟩, there, is⟩ := List.mem_map.1 mem'
    cases is
    have old := holds x u' there
    obtain ⟨k, memk, called⟩ := node_of_content old
    have same := content_sub v wf wf' kept k memk
    rw [called] at same
    exact same.trans old
  have content : contentIn (evalAll σ v (st.addValue name value ty)) name =
      some (.owned (.agg false tag (Parts.ofList (ws.map some)))) := by
    have shown := node_content wf' v mem
    rw [evalNode_val rfl] at shown
    rw [shown]
    have found : nodeContent σ v (evalAll σ v (st.addValue name value ty)) (st.addValue name value ty).tyOf
        ⟨name, .val value, ty⟩ = some (.owned (.agg false tag (Parts.ofList (ws.map some)))) := by
      subst is
      show (((fields.map fun (s, x) => (s, st.canon x)).map (·.2)).mapM (contentValue _)).map _ = _
      have same : (fields.map fun (s, x) => (s, st.canon x)).map (·.2) = (fields.map (·.2)).map st.canon := by
        rw [List.map_map, List.map_map]
        rfl
      rw [same, operands]
      rfl
    rw [found]
    exact filter_some_of (inTypeRange_of_typedHeld typed)
  subst is
  refine ⟨⟨rfl, new_nodes named wf' mem self.symm content typed⟩, ?_, ?_, ty, ?_, typed⟩
  · show (st.addValue name _ ty).isVal ((st.addValue name _ ty).canon name) = true
    rw [self]
    exact isVal_of_node (wf_parts wf').1 mem rfl
  · show contentIn _ ((st.addValue name _ ty).canon name) = _
    rw [self]
    exact content
  · show (st.addValue name _ ty).tyOf ((st.addValue name _ ty).canon name) = _
    rw [self]
    exact tyOf_of_mem (wf_parts wf').1 mem

end TheAct

/-! ## The fields by their labels -/

section Fields

variable {σ : StateSetting} {rd : ActReads σ} {st : State σ} {v : SValuation}

/-- What the acts find for the field `f` is the name of the value the row finds for it,
which is that of the atom the source writes for it. -/
theorem field_chosen (f : String) : ∀ {as : List (Option String × Tree)} {xs : List String} {hs : List Held},
    OperandsStand rd st v (as.map (·.2)) xs hs → ∀ {p}, ((as.map (·.1)).zip xs).find? (·.1 == some f) = some p →
      ∃ n h, (as.find? (·.1 == some f)).map (·.2) = some n ∧
        (((as.map (·.1)).zip hs).find? (·.1 == some f)).map (·.2) = some h ∧ OperandStands rd st v n p.2 h
  | [], _, _, stands, p, found => by
    cases stands
    cases found
  | (l, n) :: as, _, _, stands, p, found => by
    cases stands with
    | @cons _ _ x xs h hs here rest =>
      rw [List.map_cons, List.zip_cons_cons, List.find?_cons] at found
      rw [List.map_cons, List.zip_cons_cons, List.find?_cons, List.find?_cons]
      cases same : (l == some f) with
      | true =>
        have found : some (l, x) = some p := by simpa only [same] using found
        cases found
        exact ⟨n, h, by simp only [Option.map_some], by simp only [Option.map_some], here⟩
      | false =>
        have found : ((as.map (·.1)).zip xs).find? (·.1 == some f) = some p := by simpa only [same] using found
        obtain ⟨n', h', tree, value, stands⟩ := field_chosen f rest found
        exact ⟨n', h', by simpa only [same] using tree, by simpa only [same] using value, stands⟩

/-- The same of each field, in declared order. -/
theorem fields_chosen {as : List (Option String × Tree)} {xs : List String} {hs : List Held}
    (stands : OperandsStand rd st v (as.map (·.2)) xs hs) {step : String → Option SStep} :
    ∀ {fields : List String} {values : List (SStep × String)},
      (fields.mapM fun f => (step f).bind fun s =>
        (((as.map (·.1)).zip xs).find? (·.1 == some f)).bind fun p => some (s, p.2)) = some values →
      ∃ ns gs, (fields.mapM fun f => (as.find? (·.1 == some f)).map (·.2)) = some ns ∧
        (fields.map fun f => (((as.map (·.1)).zip hs).find? (·.1 == some f)).map (·.2)) = gs.map some ∧
          OperandsStand rd st v ns (values.map (·.2)) gs
  | [], values, h => by
    rw [List.mapM_nil] at h
    cases h
    exact ⟨[], [], by rw [List.mapM_nil] <;> rfl, rfl, .nil⟩
  | f :: fields, values, h => by
    rw [List.mapM_cons] at h
    obtain ⟨one, here, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rest, more, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨s, _, here⟩ := Option.bind_eq_some_iff.1 here
    obtain ⟨p, found, here⟩ := Option.bind_eq_some_iff.1 here
    cases here
    obtain ⟨n, g, tree, value, first⟩ := field_chosen f stands found
    obtain ⟨ns, gs, trees, others, all⟩ := fields_chosen stands more
    refine ⟨n :: ns, g :: gs, ?_, ?_, .cons first all⟩
    · rw [List.mapM_cons, tree, trees]
      rfl
    · rw [List.map_cons, List.map_cons, value, others]

theorem parts_there (gs : List Held) : ((gs.map some).any (·.isNone)) = false ∧ (gs.map some).filterMap id = gs := by
  constructor
  · rw [List.any_eq_false]
    intro x hx
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hx
    simp
  · rw [List.filterMap_map]
    exact List.filterMap_some

end Fields

/-! ## What the reading says of a construction -/

section Reading

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {f : SourceFn} {q : SPos}

theorem mapM_after {α β γ : Type} (g : α → Option β) (w : β → γ) : ∀ xs : List α,
    (xs.mapM fun x => (g x).map w) = (xs.mapM g).map (List.map w)
  | [] => by
    rw [List.mapM_nil, List.mapM_nil]
    rfl
  | x :: xs => by
    rw [List.mapM_cons, List.mapM_cons, mapM_after g w xs]
    cases g x with
    | none => rfl
    | some y => cases xs.mapM g <;> rfl

/-- The atoms a construction writes for its fields are typed and none borrows a place,
the value it makes of values of their types is of its type, and one without a field
writes none. -/
theorem constructed_typed (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {pt : SourcePt} {tree : Tree}
    {rd : ActReads σ} {fuel : Nat} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp src f pt) {e : Tree}
    (mem : (q, written e) ∈ typedExprs f) {ck : List Tree} {tag : Nat} {fields : List String}
    (kids : e.kids = [.node "call" ck]) (target : resolveCall prm src (.node "call" ck) = .construction tag fields) :
    (∀ a ∈ (callArgs ck).map (·.2), a.prod = "atom" ∧ (q, written (atomExpr a)) ∈ typedExprs f ∧
      borrowedOutright (atomExpr a) = none) ∧
    (∀ (ns : List Tree) (ty : σ.Ty) (ts : List σ.Ty) (ws : List Owned),
      (fields.mapM fun x => ((callArgs ck).find? (·.1 == some x)).map (·.2)) = some ns → rd.exprTy e = some ty →
        ns.map (fun a => rd.exprTy (atomExpr a)) = ts.map some → TypedAs σ ts ws →
          σ.typed (.agg false tag (Parts.ofList (ws.map some))) ty = true) ∧
    (fields = [] → callArgs ck = []) := by
  obtain ⟨m, atoms, back, types, _⟩ := reading_written reads hf listed
  rw [back] at mem
  have is : e.prod = "expr" := (written_prod atoms e).symm.trans (typed_prod _ mem)
  obtain ⟨l, rfl⟩ := node_of is (by decide)
  have kids : l = [.node "call" ck] := kids
  subst kids
  have shape : m.written (.node "expr" [.node "call" ck]) = .node "expr" [.node "call" (ck.map m.written)] := by
    rw [written_node (by decide) (by decide)]
    show Tree.node "expr" [m.written (.node "call" ck)] = _
    rw [written_node (by decide) (by decide)]
  have resolves := (resolve_written (prm := prm) (src := src) atoms ck).trans target
  have args : callArgs (ck.map m.written) = (callArgs ck).map fun p => (p.1, m.written p.2) := args_back atoms ck
  have trees : (callArgs (ck.map m.written)).map (·.2) = ((callArgs ck).map (·.2)).map m.written := by
    rw [args, List.map_map, List.map_map]
    rfl
  have mem' := mem
  rw [shape] at mem'
  refine ⟨fun a ha => ?_, fun ns ty ts ws found given operands typed => ?_, fun none_ => ?_⟩
  · have there : m.written a ∈ (callArgs (ck.map m.written)).map (·.2) := by
      rw [trees]
      exact List.mem_map.2 ⟨a, ha, rfl⟩
    obtain ⟨atom, reads'⟩ := operands_typed reads hf mem' (m.written a) there
    have typed : (q, m.written (atomExpr a)) ∈ typedExprs f := by
      rw [written_expr]
      exact reads'
    refine ⟨(written_prod atoms a).symm.trans atom, by rw [back]; exact typed, ?_⟩
    refine outright_back reads hf atoms typed ?_
    rw [written_expr]
    refine reads.borrows f hf _ mem' (m.written a) ?_
    show m.written a ∈ (match resolveCall prm src (.node "call" (ck.map m.written)) with
      | .operation _ | .construction _ _ => (callArgs (ck.map m.written)).map Prod.snd
      | _ => [])
    rw [resolves]
    exact there
  · let field (ks : List Tree) (x : String) : Option Tree :=
      ((callArgs ks).find? (·.1 == some x)).map Prod.snd
    have each : field (ck.map m.written) = fun x => (field ck x).map m.written := by
      funext x
      unfold field
      rw [args, List.find?_map, Option.map_map, Option.map_map]
      rfl
    have made : constructionOf prm src (.node "expr" [.node "call" (ck.map m.written)]) =
        some (tag, ns.map m.written) := by
      show (match resolveCall prm src (.node "call" (ck.map m.written)) with
        | .construction tag fields => (fields.mapM (field (ck.map m.written))).map (tag, ·)
        | _ => none) = _
      rw [resolves]
      show (fields.mapM (field (ck.map m.written))).map (tag, ·) = _
      change fields.mapM (field ck) = some ns at found
      rw [each, mapM_after, found]
      rfl
    refine reads.types.constructions f hf _ mem' tag _ ty ts ws made ?_ ?_ typed
    · rw [← shape]
      exact (types _).symm.trans given
    · rw [← operands, List.map_map]
      refine List.map_congr_left fun a _ => ?_
      show sp.exprTy f q (atomExpr (m.written a)) = rd.exprTy (atomExpr a)
      rw [types, written_expr]
  · subst none_
    have none_ := reads.nullary f hf _ mem' _ tag rfl resolves
    rw [args] at none_
    exact List.map_eq_nil_iff.1 none_

end Reading

/-! ## The expression -/

section TheExpression

/-- What a construction's row does with the values of its atoms. -/
def constructed {Q : Type} (labels : List (Option String)) (tag : Nat) (fields : List String) (hs : List Held)
    (k : Held → Row Q) : Row Q :=
  let parts := fields.map fun f => ((labels.zip hs).find? (·.1 == some f)).map (·.2)
  if parts.any (·.isNone) then .outside "a construction that does not write each declared field"
  else
    match ownedAll (parts.filterMap id) with
    | some vs => k (.owned (.agg false tag (Parts.ofList (vs.map some))))
    | none => .outside "a construction holding a reference waits for part L4"

/-- It gives the aggregate of the values, where they are all there and owned, and is
outside the rows otherwise. -/
theorem constructed_ends {Q : Type} (labels : List (Option String)) (tag : Nat) (fields : List String)
    (hs : List Held) :
    (∃ why, stuckOwner why ≠ some .operations ∧
      (constructed labels tag fields hs : (Held → Row Q) → Row Q) = fun _ => .outside why) ∨
    ∃ ws, ownedAll ((fields.map fun f => ((labels.zip hs).find? (·.1 == some f)).map (·.2)).filterMap id) = some ws ∧
      (constructed labels tag fields hs : (Held → Row Q) → Row Q) =
        fun k => k (.owned (.agg false tag (Parts.ofList (ws.map some)))) := by
  cases missing : (fields.map fun f => ((labels.zip hs).find? (·.1 == some f)).map (·.2)).any (·.isNone) with
  | true =>
    refine .inl ⟨"a construction that does not write each declared field", by decide +kernel, funext fun k => ?_⟩
    unfold constructed
    dsimp only
    rw [missing] <;> rfl
  | false =>
    cases owned : ownedAll ((fields.map fun f => ((labels.zip hs).find? (·.1 == some f)).map (·.2)).filterMap id) with
    | none =>
      refine .inl ⟨"a construction holding a reference waits for part L4", by decide +kernel, funext fun k => ?_⟩
      unfold constructed
      dsimp only
      rw [missing, owned] <;> rfl
    | some ws =>
      refine .inr ⟨ws, rfl, funext fun k => ?_⟩
      unfold constructed
      dsimp only
      rw [missing, owned] <;> rfl

theorem withExpr_construction {Q : Type} {prm : RowParams} {source : Source} {act : ActId}
    {names : List (String × String)} {fuel : Nat} {e : Tree} {ck : List Tree} {tag : Nat} {fields : List String}
    (kids : e.kids = [.node "call" ck]) (target : resolveCall prm source (.node "call" ck) = .construction tag fields)
    (k : Held → Row Q) :
    withExpr prm source act names fuel e k =
      withAtoms prm source act names fuel ((callArgs ck).map (·.2)) fun hs =>
        constructed ((callArgs ck).map (·.1)) tag fields hs k := by
  unfold withExpr
  dsimp only
  split
  · next is =>
    rw [kids] at is
    simp at is
  · next is =>
    rw [kids] at is
    simp at is
  · next is =>
    rw [kids] at is
    simp at is
  · next ck' is =>
    have same : ck' = ck := by
      rw [kids] at is
      cases is
      rfl
    rw [same, target] <;> rfl
  · next other => exact absurd kids (other ck)

/-- The acts of a construction. -/
theorem exprActs_construction {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {rd : ActReads σ} {truth : σ.Ty} {fuel : Nat} {name x : String} {e : Tree} {ck : List Tree} {tag : Nat}
    {fields : List String} {acts : List (Act σ)} (kids : e.kids = [.node "call" ck])
    (target : resolveCall prm source (.node "call" ck) = .construction tag fields)
    (gives : exprActs prm sp source rd truth fuel name e = some (acts, x)) :
    x = name ∧ ∃ ty, rd.exprTy e = some ty ∧
      (fields = [] ∧ acts = [.lit name (Owned.agg false tag (Parts.ofList [])) ty] ∨
        ∃ ps values, PartsOf rd fuel ((callArgs ck).map (·.2)) ps ∧
          (fields.mapM fun f => (constructedStep ty (calleeVariant ck) f).bind fun s =>
            ((((callArgs ck).map (·.1)).zip (ps.map (·.2))).find? (·.1 == some f)).bind fun p => some (s, p.2)) =
              some values ∧ acts = ps.flatMap (·.1) ++ [.construct name tag values ty]) := by
  unfold exprActs at gives
  dsimp only at gives
  split at gives
  · next is =>
    rw [kids] at is
    simp at is
  · next is =>
    rw [kids] at is
    simp at is
  · next is =>
    rw [kids] at is
    simp at is
  rotate_left
  · cases gives
  next ck' is =>
  have same : ck' = ck := by
    rw [kids] at is
    cases is
    rfl
  subst same
  rw [target] at gives
  cases fields with
  | nil =>
    obtain ⟨ty, given, gives⟩ := Option.bind_eq_some_iff.1 gives
    cases Option.some.inj gives
    exact ⟨rfl, ty, given, .inl ⟨rfl, rfl⟩⟩
  | cons f fields =>
    obtain ⟨ps, parts, gives⟩ := Option.bind_eq_some_iff.1 gives
    obtain ⟨ty, given, gives⟩ := Option.bind_eq_some_iff.1 gives
    obtain ⟨values, chosen, gives⟩ := Option.bind_eq_some_iff.1 gives
    cases Option.some.inj gives
    exact ⟨rfl, ty, given, .inr ⟨ps, values, parts_of _ 0 _ parts, chosen, rfl⟩⟩

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop} {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

/-- **A construction.** An expression that constructs a struct or a variant is
evaluated as its acts are taken, whatever walks it: its name stands for the value that
holds each field's. -/
theorem construction_taken (given : OperandPremises env start received m prior s f K fn rd q written)
    (atoms : ∀ n, AtomsTo K fn rd q written n) {e : Tree} {ck : List Tree} {tag : Nat} {fields : List String}
    (kids : e.kids = [.node "call" ck])
    (target : resolveCall (R.params src) (R.source src) (.node "call" ck) = .construction tag fields)
    (typed : (q, written e) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written e)
    {fuel fuel' : Nat} {name x : String} {acts : List (Act (R.setting src))}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel' name e =
      some (acts, x)) {later : List (Act (R.setting src))} {st : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} {acc : List RowEvent} {k : Held → Row Q} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (row : K.Stands (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) acc st b) :
    EndsTaken K (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) acts
      (fun st _ v h => StandsFor rd st e x v h) acc st b held := by
  obtain ⟨w, permits, h⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨operands, result, nullary⟩ := constructed_typed h.reads hf listed typed kids target
  have walk := fun k => withExpr_construction (Q := Q) (act := f.readAct) (names := rd.names) (fuel := fuel) kids
    target k
  have rootless : Rootless acts := fun act mem => expr_rootless gives act mem
  obtain ⟨rfl, ty, is, shape⟩ := exprActs_construction kids target gives
  rw [funext walk]
  rw [walk] at row
  have says : ∀ {st : State (R.setting src)} {b v} {h : Held},
      contentIn (evalAll (R.setting src) v st) (st.canon x) = some h → typedHeld (R.setting src) h ty = true →
        (fun st (_ : ArrivalAt (R.setting src)) v h => StandsFor rd st e x v h) st b v h :=
    fun content typed => ⟨content, fun t given => by cases is.symm.trans given; exact typed⟩
  rcases shape with ⟨rfl, rfl⟩ | ⟨ps, values, made, chosen, rfl⟩
  · rw [nullary rfl] at row ⊢
    obtain ⟨wf, formed⟩ := (given.edge edge).next.formed h.accepts h.reads h.laws
    have formed : (Act.lit x (Owned.agg false tag (Parts.ofList [])) ty).formedIn st = true := by
      simp only [State.actsFormed, Bool.and_eq_true] at formed
      exact formed.1
    have typed := result [] ty [] [] (by rw [List.mapM_nil] <;> rfl) is rfl ⟨rfl, fun _ mem => by cases mem⟩
    have typed : typedHeld (R.setting src) (.owned (.agg false tag (Parts.ofList []))) ty = true :=
      Bool.and_eq_true_iff.2 ⟨inTypeRange_of_typed h.laws typed, typed⟩
    have walk : (fun k : Held → Row Q => withAtoms (R.params src) (R.source src) f.readAct rd.names fuel
        (([] : List (Option String × Tree)).map (·.2)) fun hs =>
          constructed (([] : List (Option String × Tree)).map (·.1)) tag [] hs k) =
        fun k => k (.owned (.agg false tag (Parts.ofList []))) := by
      funext k
      show withAtoms (R.params src) (R.source src) f.readAct rd.names fuel [] _ = _
      rw [withAtoms]
      rfl
    rw [walk]
    obtain ⟨taken, holds⟩ := named_after (st := st) (act := .lit x (Owned.agg false tag (Parts.ofList [])) ty)
      (name := x) (a := b) (prior := held) (h := .owned (.agg false tag (Parts.ofList []))) fun v _ _ =>
        lit_named h.laws wf formed typed b v
    exact ⟨WalkEnd.gives b.store [] _, K.here b.store _, b, _, taken, rfl,
      K.left_kept row (addValue_roots _ _ _ _), fun v out _ => says (b := b) (holds v out).1 typed⟩
  · rw [List.append_assoc] at edge
    have first := operands_evaluated given atoms (fuel := fuel) made
      (fun n hn => ⟨(operands n hn).1, (operands n hn).2.1⟩)
      (fun n hn => origin_operands origin n (by rw [operandsOf, kids]; exact hn)) (fun n hn => (operands n hn).2.2) edge placed row
    refine first.then_ends (V := fun hs => constructed ((callArgs ck).map (·.1)) tag fields hs)
      fun events hs _ c out taken _ value _ stand => ?_
    have rootless : Rootless (ps.flatMap (·.1)) := fun act mem => rootless act (List.mem_append_left _ mem)
    obtain ⟨wf, formed⟩ := (given.edge (K.edge_after rootless edge taken)).next.formed h.accepts h.reads h.laws
    have formed : (Act.construct x tag values ty).formedIn (st.applyAll (ps.flatMap (·.1))) = true := by
      simp only [State.actsFormed, Bool.and_eq_true] at formed
      exact formed.1
    rcases constructed_ends (Q := Q) ((callArgs ck).map (·.1)) tag fields hs with ⟨why, owner, walk⟩ | ⟨ws, owned, walk⟩
    · rw [walk]
      exact ⟨_, K.outside _ _, fun is => absurd is owner⟩
    · rw [walk]
      have each : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll (ps.flatMap (·.1))) c v →
          (values.map (·.2)).length = ws.length ∧
            (∀ y w, (y, w) ∈ (values.map (·.2)).zip ws →
              OperandHolds (R.setting src) (st.applyAll (ps.flatMap (·.1))) v y (.owned w)) ∧
            typedHeld (R.setting src) (.owned (.agg false tag (Parts.ofList (ws.map some)))) ty = true := by
        intro v holds covers
        obtain ⟨ns, gs, trees, there, stands⟩ := fields_chosen (value v holds covers) chosen
        rw [there, (parts_there gs).2] at owned
        obtain ⟨len, contents, ts, types, typed⟩ := stands.owned owned
        have typed := result ns ty ts ws trees is types typed
        exact ⟨len, contents, Bool.and_eq_true_iff.2 ⟨inTypeRange_of_typed h.laws typed, typed⟩⟩
      obtain ⟨taken, holds⟩ := named_after (st := st.applyAll (ps.flatMap (·.1))) (act := .construct x tag values ty)
        (name := x) (a := c) (prior := out) (h := .owned (.agg false tag (Parts.ofList (ws.map some))))
        fun v ⟨u, before, covered, keeps⟩ _ => by
          obtain ⟨len, contents, typed⟩ := each u before covered
          exact construct_named h.laws wf formed c len
            (fun y w mem => content_of_inputs keeps (contents y w mem).1) typed
      refine ⟨WalkEnd.gives c.store [] _, K.here c.store _, c, _, taken, rfl,
        K.left_kept stand (addValue_roots _ _ _ _), fun v out' covers => says (b := c) (holds v out').1 ?_⟩
      obtain ⟨⟨u, before, covered⟩, _⟩ := FormsProof.acts_back taken ⟨v, out', covers⟩
      exact (each u before covered).2.2

end TheExpression

end DescribeProof
end Kernel
