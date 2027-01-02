module

public import Whitefoot.DescribeProof.Forms.AsideParts
public import Whitefoot.DescribeProof.Forms.Destructured
public import Whitefoot.DescribeProof.Forms.TupleNames
public import Whitefoot.DescribeProof.Forms.MatchTrees
public import Whitefoot.DescribeProof.Forms.ResumedRows

/-!
# A result list a library or host function returned (part L8, #2122)

Such a function returns its results as one value. The row takes it out of the
slot and writes its parts to the binders in order. The acts put it into a binding
of their own, `%results`, read each result there by its name, declare the binder
of it, and let that binding leave (`tuple_after_takes`). The two agree where the
result a name reads is the part of the same index (`results_in_order`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof StateProof.Growing StateProof.ValueActs

/-! ## Lists -/

theorem flatMap_zipIdx {α β : Type _} {g : α → List β} : ∀ (l : List α) (n : Nat),
    (l.zipIdx n).flatMap (fun y => g y.1) = l.flatMap g
  | [], _ => rfl
  | x :: l, n => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons, flatMap_zipIdx l (n + 1)]

/-- Where a value's first parts are all there, leaving out the vacant ones moves
none of them. -/
theorem full_parts : ∀ (l : List (Option Owned)) (n : Nat), (∀ k, k < n → ∃ u, l[k]? = some (some u)) →
    ∀ k, k < n → ∀ u, (l.filterMap id)[k]? = some u → l[k]? = some (some u)
  | [], _, full, k, lt, _, _ => by
    obtain ⟨_, no⟩ := full k lt
    simp at no
  | o :: l, n, full, k, lt, u, got => by
    obtain ⟨w, first⟩ := full 0 (by omega)
    rw [List.getElem?_cons_zero] at first
    obtain rfl := Option.some.inj first
    rw [List.filterMap_cons_some (f := id) (a := some w) (b := w) rfl] at got
    cases k with
    | zero =>
      rw [List.getElem?_cons_zero] at got ⊢
      rw [got]
    | succ k =>
      rw [List.getElem?_cons_succ] at got ⊢
      refine full_parts l (n - 1) (fun j lt' => ?_) k (by omega) u got
      obtain ⟨x, at_⟩ := full (j + 1) (by omega)
      exact ⟨x, by rw [List.getElem?_cons_succ] at at_; exact at_⟩

/-- The writes of the binders, each with the part of its index. -/
theorem listed_writes {act : ActId} {pos : SPos} {get : Nat → Owned} : ∀ (rs names : List String) (parts : List Owned)
    (n : Nat), names.length = rs.length → names.length = parts.length →
    (∀ k u, parts[k]? = some u → get (n + k) = u) →
    (names.map fun x => Place.binding act (binderName x pos)).zip (parts.map Held.owned) =
      ((rs.zip names).zipIdx n).map fun y => (Place.binding act (binderName y.1.2 pos), Held.owned (get y.2))
  | _, [], _, _, _, _, _ => by simp
  | [], _ :: _, _, _, no, _, _ => by simp at no
  | _ :: _, _ :: _, [], _, _, no, _ => by simp at no
  | r :: rs, x :: names, u :: parts, n, one, two, each => by
    have rest := listed_writes (act := act) (pos := pos) (get := get) rs names parts (n + 1) (by simpa using one) (by simpa using two) fun k w at_ => by
      have := each (k + 1) w (by rw [List.getElem?_cons_succ]; exact at_)
      rw [show n + 1 + k = n + (k + 1) by omega]
      exact this
    have first : get n = u := each 0 u List.getElem?_cons_zero
    simp only [List.map_cons, List.zip_cons_cons, List.zipIdx_cons, first, rest]

/-! ## The binding that holds the results -/

/-- The binding only the acts have that holds what the call returned. -/
abbrev resultsName (pos : SPos) : String := binderName "%results" pos

theorem slot_results (pos : SPos) : hiddenName "result" pos ≠ resultsName pos := by
  intro same
  have name : "#" ++ "result" = "%results" := RootTypes.binder_name (p := pos) (q := pos) same
  exact absurd name (by decide +kernel)

/-- A field's place in a binding that holds a value with parts. -/
theorem field_place {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    {root ver field : String} {act : ActId} {heap : Bool} {tag i : Nat} {parts : Parts} {ty el : σ.Ty}
    {y : Owned} (plain : st.formal? root = none) (now : st.rootVer root = some ver)
    (typed : st.tyOf ver = some ty) (at_ : a.place root = some (Place.binding act root))
    (got : a.store.get? (Place.binding act root) = some (.owned (.agg heap tag parts)))
    (found : σ.field ty field = some (i, el)) (part : parts.get? i = some (some y)) :
    placeUnder σ st v root [.field field] = some ⟨.binding act root, [i]⟩ := by
  obtain ⟨_, places, _, roots, _⟩ := covers
  obtain ⟨p, here, agrees⟩ := roots (root, ver) (StateProof.mem_of_lookup _ now)
  dsimp only at here agrees
  unfold RootAgreement at agrees
  rw [plain] at agrees
  rw [at_] at here
  cases here
  have content : contentIn (evalAll σ v st) ver = some (.owned (.agg heap tag parts)) := agrees.1.symm.trans got
  have projection : st.projectionOf root = none := by
    unfold State.projectionOf
    rw [plain]
    rfl
  have here' : v.place root = some (Place.binding act root) := by rw [places]; exact at_
  have inner : (Owned.agg heap tag parts).at? [i] = some y := by simp [Owned.at?, part]
  have walk : walkPath σ (intIn (evalAll σ v st)) (.agg heap tag parts) ty [.field field] = some ([i], el) := by
    simp [walkPath, found, inner]
  have inside : (Owned.agg heap tag parts).partAt [i] = true := by rfl
  have same : SPath.canonical [.field field] st.canon = [.field field] := rfl
  have steps : ([.field field] : SPath).isEmpty = false := rfl
  rw [placeUnder_eq, here', now]
  refine Eq.trans (b := some ⟨(Place.binding act root).root, (Place.binding act root).path ++ [i]⟩) ?_ rfl
  simp only [projection, same, steps, content, typed, walk, inside, Bool.false_eq_true, ↓reduceIte, Option.bind_some]

section Listed

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {fn : SourceFn} {stmt : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
  {acc : List RowEvent}

/-- A field of the value is read in such a binding. The arrival stays, and the
name of the read has the field. -/
theorem aside_field (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    {o ver name field : String} {v u : Owned} {ty : (R.setting src).Ty} {index : Nat}
    (edge : OnEdge R src f st0 (done ++ [.read name o [.field field]])) (aside : Aside R src m s f st0 acc done a o ver v ty)
    (steps : ((R.setting src).field ty field).map (·.1) = some index)
    (part : (partsOf v)[index]? = some (some u)) :
    ∃ out, ActsTaken (R.setting src) (st0.applyAll done) [.read name o [.field field]] a a held out ∧
      Aside R src m s f st0 acc (done ++ [.read name o [.field field]]) a o ver v ty ∧
      ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll (done ++ [.read name o [.field field]])) a w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ [.read name o [.field field]])))
            ((st0.applyAll (done ++ [.read name o [.field field]])).canon name) = some (.owned u) ∧
          ValueTyped (st0.applyAll (done ++ [.read name o [.field field]])) w name := by
  obtain ⟨heap, tag, parts, rfl⟩ : ∃ heap tag parts, v = .agg heap tag parts := by
    cases v with
    | agg heap tag parts => exact ⟨heap, tag, parts, rfl⟩
    | _ => simp [partsOf] at part
  have part : parts.get? index = some (some u) := by
    rw [← partsList_get]
    exact part
  obtain ⟨⟨index', el⟩, isField, eq⟩ := Option.map_eq_some_iff.1 steps
  dsimp only at eq
  subst eq
  have formed : st0.actsFormed (done ++ [.read name o [.field field]]) = true := by
    obtain ⟨after, there⟩ := edge
    exact row.formed _ after there
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have wf := acts_wellFormed row.laws row.wellFormed formed.1
  have reads : (Act.read name o [.field field] : Act (R.setting src)).formedIn (st0.applyAll done) = true := by
    have reads := formed.2
    unfold State.actsFormed at reads
    exact (Bool.and_eq_true_iff.1 reads).1
  have same : st0.applyAll (done ++ [.read name o [.field field]]) =
      (st0.applyAll done).perform (.read name o [.field field]) := by
    rw [State.applyAll_append]
    rfl
  have whole : a.store.get? (Place.binding f.readAct o) = some (.owned (.agg heap tag parts)) := aside.root
  have inner : (Owned.agg heap tag parts).at? [index'] = some u := by simp [Owned.at?, part]
  have got : a.store.get? ⟨.binding f.readAct o, [index']⟩ = some (.owned u) := by
    simp only [Store.get?, aside.root, inner, Option.map_some]
  have place : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      placeUnder (R.setting src) (st0.applyAll done) w o [.field field] =
        some ⟨.binding f.readAct o, [index']⟩ := fun w _ covers =>
    field_place covers aside.own aside.now aside.typed aside.at_ whole isField part
  have taken := taken_one (σ := R.setting src) (st := st0.applyAll done)
    (act := .read name o [.field field]) (a := a) (b := a) (prior := held) fun w holds covers =>
      ⟨[], fun _ _ => rfl, (read_taken row.laws wf reads covers aside.own (place w holds covers) got).1⟩
  have quiet := (Extend.perform_quiet row.laws (Extend.wellFormed_iff.1 wf) _ reads rfl).1
  refine ⟨_, taken, ⟨aside.at_, aside.root, ?_, ?_, ?_, fun r mem => ?_⟩, fun w from_ _ => ?_⟩
  · rw [same, quiet.formal? o]
    exact aside.own
  · rw [same, quiet.rootVer o]
    exact aside.now
  · rw [same]
    obtain ⟨n, found, is⟩ := Extend.node?_of_tyOf aside.typed
    rw [← is]
    exact Extend.tyOf_of_node? (quiet.adds.kept _ n found)
  · rw [same, quiet.roots] at mem
    exact aside.valid r mem
  · rw [same]
    exact read_value row.laws wf reads aside.own place got from_

/-- Another binding's declaration leaves the state such a binding as it was. -/
theorem declare_beside {σ : StateSetting} (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true)
    {y root x ver' o ver : String} {ty : σ.Ty}
    (formed : (Act.declare y root x ver' : Act σ).formedIn st = true) {t : σ.Ty} (typed : st.tyOf (st.canon x) = some t)
    (ne : root ≠ o) (own : st.formal? o = none) (now : st.rootVer o = some ver) (type : st.tyOf ver = some ty) :
    (st.perform (.declare y root x ver')).formal? o = none ∧
      (st.perform (.declare y root x ver')).rootVer o = some ver ∧
        (st.perform (.declare y root x ver')).tyOf ver = some ty := by
  have adds := (Extend.perform_addsWF laws (Extend.wellFormed_iff.1 wf) _ formed).1
  have eq : st.perform (.declare y root x ver') =
      { (st.addNode ver' (.ver (.value (st.canon x))) t).setRoot root ver' with names := (y, root) :: st.names } :=
    ExitProof.declare_eq st y root x ver' typed
  refine ⟨?_, ?_, ?_⟩
  · have off : (root == o) = false := beq_eq_false_iff_ne.2 ne
    rw [formal?_eq] at own
    have known : (st.perform (.declare y root x ver')).known = st.known := by
      rw [eq]
      exact Extend.addNode_known st ver' _ t
    have names : (st.perform (.declare y root x ver')).names = (y, root) :: st.names := by rw [eq]
    rw [formal?_eq, known, names, List.any_cons]
    dsimp only
    rw [off, Bool.false_or]
    exact own
  · rw [eq]
    exact (setRoot_rootVer_ne _ _ ne.symm).trans ((addNode_rootVer st ver' _ t o).trans now)
  · obtain ⟨n, found, is⟩ := Extend.node?_of_tyOf type
    rw [← is]
    exact Extend.tyOf_of_node? (adds.kept _ n found)

/-- One result: its read below the binding `o`, and the binder it goes to. -/
structure ListedAt (o : String) (ty : (R.setting src).Ty) (v : Owned)
    (z : PartTaken (R.setting src) × PartBinding) : Prop where
  reads : ∃ field, z.1.act = .read z.1.name o [.field field] ∧
    ((R.setting src).field ty field).map (·.1) = some z.1.index
  name : z.2.name = z.1.name
  part : ∃ u, (partsOf v)[z.1.index]? = some (some u) ∧ z.2.value = .owned u

/-- The acts of one result. -/
def listedActs {σ : StateSetting} (z : PartTaken σ × PartBinding) : List (Act σ) := [z.1.act, z.2.act]

/-- The results are read there and declared one after the other, as the row
writes the binders in order. The row's store differs from the arrival's at the
bindings `aside`, of which `o` is one. -/
theorem does_listed (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written) {o ver : String}
    {v : Owned} {ty : (R.setting src).Ty} {aside : List String} (inside : o ∈ aside) (free : referentBinding o = none)
    {next : Row SourcePt} {Post : Store → List RowEvent → Control SourcePt → Prop} :
    ∀ (zs : List (PartTaken (R.setting src) × PartBinding)) {done : List (Act (R.setting src))}
      {a : ArrivalAt (R.setting src)} {held : SValuation → Prop} {t : Store} {acc : List RowEvent},
      Along R src m prior s f st0 inputs done a held → OnEdge R src f st0 (done ++ zs.flatMap listedActs) →
      (∀ r, a.place r = (R.reading src m prior s f).place r) →
      (∀ z ∈ zs, referentBinding z.2.root = none ∧ z.2.root ∉ aside) → (∀ z ∈ zs, ListedAt o ty v z) →
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
        (writeAll (zs.map fun z => PartBinding.write f.readAct z.2) next) t acc →
      Beside f.readAct aside a.store t →
      (∀ z ∈ aside, z ≠ o → ∀ r ∈ (st0.applyAll done).roots, r.1 ≠ z) →
      Aside R src m s f st0 acc done a o ver v ty →
      (∀ b out t acc, Along R src m prior s f st0 inputs (done ++ zs.flatMap listedActs) b out →
        (∀ r, b.place r = (R.reading src m prior s f).place r) →
        RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store next t acc →
        Beside f.readAct aside b.store t →
        (∀ z ∈ aside, z ≠ o → ∀ r ∈ (st0.applyAll (done ++ zs.flatMap listedActs)).roots, r.1 ≠ z) →
        Aside R src m s f st0 acc (done ++ zs.flatMap listedActs) b o ver v ty →
        Does strand.reach Post (R.SiteReached src) next t acc) →
      Does strand.reach Post (R.SiteReached src)
        (writeAll (zs.map fun z => PartBinding.write f.readAct z.2) next) t acc
  | [], done, a, held, t, acc, along, _, places, _, _, path, beside, off, holds, rest => by
    have same : done ++ ([] : List (PartTaken (R.setting src) × PartBinding)).flatMap listedActs = done :=
      List.append_nil _
    rw [same] at rest
    exact rest a held t acc along places path beside off holds
  | z :: zs, done, a, held, t, acc, along, edge, places, own, each, path, beside, off, holds, rest => by
    obtain ⟨⟨step, index, name, act⟩, y⟩ := z
    obtain ⟨⟨field, reads, steps⟩, named, u, part, value⟩ := each _ List.mem_cons_self
    obtain ⟨free1, apart1⟩ := own _ List.mem_cons_self
    dsimp only at reads steps named part value free1 apart1
    subst reads
    have all_ : done ++ ((⟨step, index, name, .read name o [.field field]⟩, y) :: zs :
          List (PartTaken (R.setting src) × PartBinding)).flatMap listedActs =
        done ++ [.read name o [.field field]] ++ [y].map PartBinding.act ++ zs.flatMap listedActs := by
      simp [listedActs]
    rw [all_] at edge rest
    have edgeD := edge.before
    obtain ⟨out, taken, aside1, says⟩ := aside_field (held := held) row edgeD.before holds steps part
    have roots : ∀ x ∈ aside, x ≠ o →
        ∀ r ∈ (st0.applyAll (done ++ [.read name o [.field field]])).roots, r.1 ≠ x := by
      intro x mem ne r there
      rw [State.applyAll_append] at there
      obtain ⟨r', there', is⟩ := rootless_roots (rootless_one (a := .read name o [.field field]) rfl) _ r there
      rw [← is]
      exact off x mem ne r' there'
    have path' : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
        (writeAll ([y].map (PartBinding.write f.readAct))
          (writeAll (zs.map fun z => PartBinding.write f.readAct z.2) next)) t acc := path
    refine does_binds_beside row (aside := aside) [y] (t := t) (acc := acc)
      (next := writeAll (zs.map fun z => PartBinding.write f.readAct z.2) next) (along.step taken fun _ => rfl) edgeD
      places (fun x mem => ?_) (fun x mem w from_ covers => ?_) path' beside (fun x mem => ?_) aside1.valid
      fun b last t' acc' along' places' path' beside' valid' kept => ?_
    · rw [List.mem_singleton.1 mem]
      exact ⟨free1, apart1⟩
    · rw [List.mem_singleton.1 mem, named, value]
      exact says w from_ covers
    · by_cases is : x = o
      · subst is
        refine .inr fun h got => ?_
        rw [aside1.root] at got
        cases got
        rfl
      · exact .inl (roots x mem is)
    · have ne : y.root ≠ o := fun is => apart1 (is ▸ inside)
      have after : st0.applyAll (done ++ [.read name o [.field field]] ++ [y].map PartBinding.act) =
          (st0.applyAll (done ++ [.read name o [.field field]])).perform (.declare y.source y.root y.name y.ver) := by
        rw [State.applyAll_append]
        rfl
      have state : (st0.applyAll (done ++ [.read name o [.field field]] ++ [y].map PartBinding.act)).formal? o = none ∧
          (st0.applyAll (done ++ [.read name o [.field field]] ++ [y].map PartBinding.act)).rootVer o = some ver ∧
            (st0.applyAll (done ++ [.read name o [.field field]] ++ [y].map PartBinding.act)).tyOf ver = some ty := by
        obtain ⟨more, listed⟩ := edgeD
        have formed := row.formed _ more listed
        rw [actsFormed_append, Bool.and_eq_true] at formed
        have wf := acts_wellFormed row.laws row.wellFormed formed.1
        have declares : (Act.declare y.source y.root y.name y.ver : Act (R.setting src)).formedIn
            (st0.applyAll (done ++ [.read name o [.field field]])) = true := by
          have declares := formed.2
          unfold State.actsFormed at declares
          exact (Bool.and_eq_true_iff.1 declares).1
        have known : (st0.applyAll (done ++ [.read name o [.field field]])).isVal
            ((st0.applyAll (done ++ [.read name o [.field field]])).canon y.name) = true := by
          simp only [Act.formedIn, Bool.and_eq_true] at declares
          exact declares.2
        obtain ⟨n, there, is, _⟩ := isVal_mem known
        obtain ⟨_, type⟩ := tyOf_of_node ⟨n, there, is⟩
        rw [after]
        exact declare_beside row.laws wf declares type ne aside1.own aside1.now aside1.typed
      refine does_listed row inside free zs along' edge places' (fun x mem => own x (List.mem_cons_of_mem _ mem))
        (fun x mem => each x (List.mem_cons_of_mem _ mem)) path' beside' (fun x mem is r there => ?_) {
          at_ := (places' o).trans (reading_place free)
          root := (kept o inside).trans aside1.root
          own := state.1
          now := state.2.1
          typed := state.2.2
          valid := valid' } rest
      rw [after] at there
      rcases declare_roots _ _ _ _ _ r there with new | old
      · rw [new]
        exact fun same => apart1 (same ▸ mem)
      · exact roots x mem is r old

end Listed

/-! ## The statement -/

section Shape

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn} {name : String}
  {pos : SPos} {caller : Option SiteCaller} {rd : ActReads σ} {fuel : Nat} {act : ActId} {pi : PosInfo}

/-- The acts that read the results and declare the binders. -/
def listedBinds (σ : StateSetting) (pos : SPos) (rs names : List String) : List (Act σ) :=
  (rs.zip names).flatMap fun (r, x) =>
    [Act.read (σ := σ) s!"{pos}.{1} {s!"result {x}"}" (resultsName pos) [.field r],
      .declare x (binderName x pos) s!"{pos}.{1} {s!"result {x}"}" s!"{pos}.{1} {s!"version {x}"}"]

/-- The edges of a result list at its phase 1, where a library or host function
returned the results as one value. -/
theorem tuple_edges {s c : Tree} {t : CallTarget} {dc : DeclaredCall σ} {rs : List String}
    (kind : s.prod = "let_stmt") {k : String} (form : formOf s = some (k, "tuple")) (value : valueForm? s = none)
    (passes : propagated? s = none) (find : s.kids.find? (·.prod == "call") = some c)
    (decl : declaredCall? prm sp src fn.name (.node "expr" [c]) = some dc) (way : dc.way = .target t)
    (results : listResults prm sp src fn.name (.node "expr" [c]) = some rs) :
    stmtEdges prm sp src fn ⟨name, pos, 1, caller⟩ s rd fuel =
      if (bindsAfter s).length = rs.length then
        mkEdge fn ⟨name, pos, 1, caller⟩ [] 0 (followingWith fn.body pos)
          (.declare (resultsName pos) (resultsName pos) s!"{pos}.0 {"result"}" s!"{pos}.{1} {"results"}" ::
            listedBinds σ pos rs (bindsAfter s) ++ [.leave (resultsName pos)]) none []
      else [] := by
  have test : testKind? s = none := by simp [testKind?, value, kind]
  have named : (formOf s).any (·.2 == "tuple") = true := by rw [form]; rfl
  by_cases same : (bindsAfter s).length = rs.length
  · have same' : ((bindsAfter s).length == rs.length) = true := beq_iff_eq.2 same
    rw [ite_eq_left same]
    simp only [stmtEdges, early1, test, kind, passes, named, find, decl, way, results, same', Option.getD_none,
      Option.isSome_none, Option.bind_some, Option.bind_eq_bind, Bool.false_eq_true, ↓reduceIte]
    rfl
  · have same' : ((bindsAfter s).length == rs.length) = false := beq_eq_false_iff_ne.2 same
    rw [ite_eq_right same]
    simp only [stmtEdges, early1, test, kind, passes, named, find, decl, way, results, same', Option.getD_none,
      Option.isSome_none, Option.bind_some, Option.bind_eq_bind, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- What the row does with the value it took. -/
def listParts (prm : RowParams) (act : ActId) (fn : SourceFn) (pt : SourcePt) (taken : List String)
    (names : List String) (next : Option Arrival) (h : Held) : Row SourcePt :=
  match h with
  | .owned v =>
    if (names.map fun x => Place.binding act (binderName x pt.pos)).length != ((partsOf v).filterMap id).length then
      .outside "a result list of another length"
    else writeAll ((names.map fun x => Place.binding act (binderName x pt.pos)).zip
      (((partsOf v).filterMap id).map Held.owned))
        (edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase taken next)
  | _ => .outside "a result list that is a reference"

/-- The row of such a list at its phase 1. -/
theorem tuple_row (kind : pi.stmt.prod = "let_stmt") {k : String} (form : formOf pi.stmt = some (k, "tuple"))
    {c : Tree} (find : pi.stmt.kids.find? (·.prod == "call") = some c) {t : CallTarget} {as : List Tree}
    (inst : instanceOf? prm src name none (.node "expr" [c]) = some (t, as)) :
    ∃ copy, stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 1, caller⟩ act fn pi =
      takeOne (Place.binding act (hiddenName "result" pos)) copy
        (listParts prm act fn ⟨name, pos, 1, caller⟩ (takenNames prm src name pi.stmt pos) (bindsAfter pi.stmt)
          pi.next) := by
  refine ⟨?_, ?_⟩
  rotate_left
  · simp only [stmtRow, early1, kind, form, find, Option.bind_some, inst, Option.isSome_some, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte]
    rfl

end Shape

section Resumed

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {caller : Option SiteCaller} {acc : List RowEvent}

/-- A result list whose results a library or host function returned as one value
goes on by its edge.

- `free`, `unnamed`, `slot`, `typed`: as for `match_after_takes`.
- `ordered`: each result is the field of its index in the value's type.
- `spares`: no reference selects a place of the binding the acts put it in.
- `fresh`: no binder is that binding or the slot. -/
theorem tuple_after_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 1, caller⟩ pi rd fuel written)
    (history : ReadsTrace (R.setting src) (R.history src))
    (kind : pi.stmt.prod = "let_stmt") {k : String} (form : formOf pi.stmt = some (k, "tuple"))
    (value : valueForm? pi.stmt = none) (passes : propagated? pi.stmt = none) {c : Tree}
    (find : pi.stmt.kids.find? (·.prod == "call") = some c) {t : CallTarget} {as : List Tree} {dc : DeclaredCall (R.setting src)}
    (inst : instanceOf? (R.params src) (R.source src) name none (.node "expr" [c]) = some (t, as))
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) name (.node "expr" [c]) = some dc)
    (way : dc.way = .target t) {rs : List String}
    (results : listResults (R.params src) (R.stateParams src) (R.source src) name (.node "expr" [c]) = some rs)
    {ty : (R.setting src).Ty} (type : st0.tyOf (st0.canon s!"{pos}.0 {"result"}") = some ty)
    (ordered : (bindsAfter pi.stmt).length = rs.length → ∀ (k : Nat) (r : String), rs[k]? = some r →
      ((R.setting src).field ty r).map (·.1) = some k)
    (free : SlotFree R src m f strand (hiddenName "result" pos))
    (owned : ∀ h, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some h → h.targets = none)
    (unnamed : ∀ r ∈ st0.roots, r.1 ≠ hiddenName "result" pos)
    (slot : ∀ h, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some h → ∀ w, held w →
      CoversUnder (R.setting src) st0 a w →
        contentIn (evalAll (R.setting src) w st0) (st0.canon s!"{pos}.0 {"result"}") = some h)
    (typed : ∀ v, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some (.owned v) →
      (R.setting src).typed v ty = true)
    (spares : Spares st0 f.readAct a (resultsName pos))
    (fresh : ∀ x ∈ bindsAfter pi.stmt, binderName x pos ∉ [resultsName pos, hiddenName "result" pos])
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi rd fuel a.store acc := by
  have next : pi.next = followingWith fn.body pos := row.next
  have named : fn.name = name := row.named.symm
  have edges := tuple_edges (prm := R.params src) (sp := R.stateParams src) (src := R.source src) (fn := fn)
    (name := name) (pos := pos) (caller := caller) (rd := rd) (fuel := fuel) kind form value passes find
    (by rw [named]; exact decl) way (by rw [named]; exact results)
  by_cases same : (bindsAfter pi.stmt).length = rs.length
  rotate_left
  · rw [ite_eq_right same] at edges
    exact absurd edges row.some_
  rw [ite_eq_left same] at edges
  have ordered := ordered same
  obtain ⟨copy, steps⟩ := tuple_row (prm := R.params src) (src := R.source src) (name := name) (pos := pos)
    (caller := caller) (act := f.readAct) (fn := fn) kind form find inst
  have stood := begun.stood
  unfold Takes
  rw [steps] at stood ⊢
  refine does_take row.plain free owned stood fun h t0 acc got past => ?_
  cases h with
  | ref target => exact does_outside fun owner => absurd owner (by decide +kernel)
  | range base elems selectors => exact does_outside fun owner => absurd owner (by decide +kernel)
  | owned v =>
    have path := past.path
    by_cases long : (bindsAfter pi.stmt).length = ((partsOf v).filterMap id).length
    rotate_left
    · have stops : listParts (R.params src) f.readAct fn ⟨name, pos, 1, caller⟩
          (takenNames (R.params src) (R.source src) name pi.stmt pos) (bindsAfter pi.stmt) pi.next (.owned v) =
            .outside "a result list of another length" := by
        unfold listParts
        dsimp only
        rw [List.length_map]
        exact ite_eq_left (bne_iff_ne.2 long)
      rw [stops]
      exact does_outside fun owner => absurd owner (by decide +kernel)
    have fitting := typed v got
    -- Each result is a part the value has.
    have full : ∀ k, k < rs.length → ∃ u, (partsOf v)[k]? = some (some u) := by
      intro k lt
      cases v with
      | agg heap tag parts =>
        exact value_full row.laws _ fitting heap tag parts rfl (.field rs[k]) k
          (ordered k _ (List.getElem?_eq_getElem lt))
      | _ =>
        have none_ : (bindsAfter pi.stmt).length = 0 := long
        omega
    obtain ⟨get, isGet⟩ : ∃ get : Nat → Owned, get = fun k => (((partsOf v)[k]?).bind id).getD v := ⟨_, rfl⟩
    have gets : ∀ k u, (partsOf v)[k]? = some (some u) → get k = u := by
      intro k u at_
      rw [isGet]
      dsimp only
      rw [at_]
      rfl
    obtain ⟨entry, isEntry⟩ : ∃ entry : (String × String) × Nat → PartTaken (R.setting src) × PartBinding,
        entry = fun y => (⟨.field y.1.1, y.2, s!"{pos}.{1} {s!"result {y.1.2}"}",
            .read s!"{pos}.{1} {s!"result {y.1.2}"}" (resultsName pos) [.field y.1.1]⟩,
          ⟨y.1.2, binderName y.1.2 pos, s!"{pos}.{1} {s!"result {y.1.2}"}", s!"{pos}.{1} {s!"version {y.1.2}"}",
            .owned (get y.2)⟩) := ⟨_, rfl⟩
    obtain ⟨zs, isZs⟩ : ∃ zs, zs = ((rs.zip (bindsAfter pi.stmt)).zipIdx).map entry := ⟨_, rfl⟩
    have acts : zs.flatMap listedActs = listedBinds (R.setting src) pos rs (bindsAfter pi.stmt) := by
      rw [isZs, List.flatMap_map, isEntry]
      unfold listedBinds
      refine Eq.trans ?_ (flatMap_zipIdx (rs.zip (bindsAfter pi.stmt)) 0)
      rfl
    have onward : listParts (R.params src) f.readAct fn ⟨name, pos, 1, caller⟩
        (takenNames (R.params src) (R.source src) name pi.stmt pos) (bindsAfter pi.stmt) pi.next (.owned v) =
          writeAll (zs.map fun z => PartBinding.write f.readAct z.2)
            (edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos 1
              (takenNames (R.params src) (R.source src) name pi.stmt pos ++ []) (followingWith fn.body pos) []) := by
      have writes := listed_writes (act := f.readAct) (pos := pos) (get := get) rs (bindsAfter pi.stmt)
        ((partsOf v).filterMap id) 0 same long fun k u at_ => by
          have lt : k < ((partsOf v).filterMap id).length := (List.getElem?_eq_some_iff.1 at_).1
          rw [Nat.zero_add]
          exact gets k u (full_parts (partsOf v) rs.length full k (by omega) u at_)
      have short : ((bindsAfter pi.stmt).length != ((partsOf v).filterMap id).length) = false := by
        rw [long]
        exact bne_self_eq_false _
      unfold listParts
      dsimp only
      rw [List.length_map, short, writes, isZs, List.map_map, isEntry, List.append_nil, next]
      rfl
    rw [onward] at path ⊢
    have member : ∀ e ∈ mkEdge fn ⟨name, pos, 1, caller⟩ [] 0 (followingWith fn.body pos)
        ([] ++ [.declare (resultsName pos) (resultsName pos) s!"{pos}.0 {"result"}" s!"{pos}.{1} {"results"}"] ++
          zs.flatMap listedActs ++ [.leave (resultsName pos)]) none [],
        e ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 1, caller⟩ pi.stmt rd fuel := by
      intro e mem
      rw [edges, ← acts]
      exact mem
    have some_ : mkEdge (σ := R.setting src) fn ⟨name, pos, 1, caller⟩ [] 0 (followingWith fn.body pos)
        ([] ++ [.declare (resultsName pos) (resultsName pos) s!"{pos}.0 {"result"}" s!"{pos}.{1} {"results"}"] ++
          zs.flatMap listedActs ++ [.leave (resultsName pos)]) none [] ≠ [] := by
      intro nil
      refine row.some_ ?_
      rw [edges, ← acts]
      exact nil
    have kinds : ∀ act ∈ zs.flatMap listedActs, lets act = false ∧ crosses act = false := by
      intro act mem
      obtain ⟨z, inside, mem⟩ := List.mem_flatMap.1 mem
      rw [isZs] at inside
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 inside
      rw [isEntry] at mem
      simp only [listedActs, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact ⟨rfl, rfl⟩
    have edgeD := onEdge_upto (fun e mem => row.listed e (member e mem)) some_
      (plain_append (plain_cons rfl plain_nil) fun act mem => (kinds act mem).1)
    have places0 : ∀ r, a.place r = (R.reading src m prior s f).place r := fun r => by rw [begun.along.begins]
    have at_ : a.place (resultsName pos) = some (Place.binding f.readAct (resultsName pos)) :=
      (places0 _).trans (reading_place (binder_own _ _))
    -- The acts put the value into their own binding.
    obtain ⟨b, out, along1, placed, store, trace, _, own, now, typed1⟩ := aside_declared row.atReads history edgeD.before
      begun.along type (slot _ got) (holds_typed row.laws fitting) (binder_own _ _) at_ spares past.valid
    have holds : Aside R src m s f st0 acc
        ([] ++ [.declare (resultsName pos) (resultsName pos) s!"{pos}.0 {"result"}" s!"{pos}.{1} {"results"}"]) b
        (resultsName pos) s!"{pos}.{1} {"results"}" v ty := {
      at_ := by rw [placed]; exact at_
      root := by rw [store]; exact Store.root?_setRoot_self _ _ _
      own, now
      typed := typed1
      valid := (valid_of_trace history trace f.readAct _).1 }
    have beside : Beside f.readAct [hiddenName "result" pos] a.store t0 := (past.leaves free.reserved unnamed).beside
    refine does_listed row.atReads (aside := [resultsName pos, hiddenName "result" pos]) List.mem_cons_self
      (binder_own _ _) zs along1 edgeD (fun r => (congrFun placed r).trans (places0 r)) (fun z mem => ?_)
      (fun z mem => ?_) path ?_ (fun z mem ne r there => ?_) holds
      fun d last t' acc' along2 places2 _ beside2 off2 holds2 => ?_
    · rw [isZs] at mem
      obtain ⟨y, there, rfl⟩ := List.mem_map.1 mem
      rw [isEntry]
      have inside : y.1 ∈ rs.zip (bindsAfter pi.stmt) := by
        obtain ⟨y, n⟩ := y
        exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 there)
      exact ⟨binder_own _ _, fresh _ (List.of_mem_zip (a := y.1.1) (b := y.1.2) inside).2⟩
    · rw [isZs] at mem
      obtain ⟨⟨⟨r, x⟩, n⟩, there, rfl⟩ := List.mem_map.1 mem
      have found := List.mem_zipIdx_iff_getElem?.1 there
      have first : rs[n]? = some r := (List.getElem?_zip_eq_some.1 found).1
      obtain ⟨u, part⟩ := full n (List.getElem?_eq_some_iff.1 first).1
      rw [isEntry]
      exact ⟨⟨r, rfl, ordered n r first⟩, rfl, u, part, congrArg Held.owned (gets n u part)⟩
    · rw [store]
      refine ⟨fun r off => ?_, fun n x off => ?_⟩
      · rw [Store.root?_setRoot_other _ _ (off _ List.mem_cons_self)]
        exact beside.root r fun x mem => off x (List.mem_cons_of_mem _ mem)
      · have acts : (a.store.setRoot (.binding f.readAct (resultsName pos)) (some (.owned v))).acts = a.store.acts := rfl
        rw [acts]
        exact beside.act n x fun y mem => off y (List.mem_cons_of_mem _ mem)
    · rcases List.mem_cons.1 mem with is | mem
      · exact absurd is ne
      rw [List.mem_singleton.1 mem]
      rw [State.applyAll_append] at there
      rcases declare_roots _ _ _ _ _ r there with new | old
      · rw [new]
        exact (slot_results pos).symm
      · exact unnamed r old
    · have left : RowLeaves m s f.readAct acc' t' (st0.applyAll
          ([] ++ [.declare (resultsName pos) (resultsName pos) s!"{pos}.0 {"result"}" s!"{pos}.{1} {"results"}"] ++
            zs.flatMap listedActs)) d [resultsName pos] [resultsName pos, hiddenName "result" pos] [] := by
        refine ⟨?_, beside2, fun z mem => ?_, fun z _ mem h got => ?_⟩
        · rw [List.append_nil]
          exact holds2.valid
        · rcases List.mem_cons.1 mem with rfl | mem
          · exact .inl ⟨⟨pos, .inr (.inr rfl)⟩, List.mem_singleton.2 rfl⟩
          · obtain rfl := List.mem_singleton.1 mem
            exact .inr ⟨free.reserved, off2 _ (List.mem_cons_of_mem _ List.mem_cons_self) (slot_results pos)⟩
        · rw [List.mem_singleton.1 mem, holds2.root] at got
          cases got
          rfl
      refine does_edge (hidden := takenNames (R.params src) (R.source src) name pi.stmt pos) (established := [])
        (extra := [resultsName pos]) (aside := [resultsName pos, hiddenName "result" pos]) (first := []) (k := 0)
        (owns := []) (pt := ⟨name, pos, 1, caller⟩) row.named rfl row.released (fun x mem => ?_)
        (fun _ mem => nomatch mem) (fun q ph x mem => (row.bindings q ph x mem).1) (fun x mem => ?_) ?_ places2 along2
        left member
      · rw [taken_slot mem]
        exact ⟨free.reserved, off2 _ (List.mem_cons_of_mem _ List.mem_cons_self) (slot_results pos)⟩
      · rw [List.mem_singleton.1 mem]
        exact ⟨pos, .inr (.inr rfl)⟩
      · exact within_append (within_one rfl) fun act mem => (kinds act mem).2

end Resumed

section Reached

open DescribeProof.RootTypes

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- The source's statement binds the same list as the row's. -/
theorem list_back {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {bound : List (String × Owned)} {pos : SPos} (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns) (hs : stmtAt fn.body pos = some s0)
    (kind : s0.stmt.prod = "let_stmt") {c : Tree} (find : (RootTypes.rowStmt fn pos s0).kids.find? (·.prod == "call") = some c) :
    ∃ pm, Back s0 pm (RootTypes.rowStmt fn pos s0) := by
  cases move : partMove? (scopeAt fn pos) s0.stmt with
  | none =>
    rw [rowStmt_none move]
    have same := written_none (m := noMove) rfl
    exact ⟨noMove, (fun _ mem => by cases mem), rfl, (map_same fun k _ => same k).symm, .inl same⟩
  | some pm =>
    rw [rowStmt_some move] at find ⊢
    have root := root_of (stmt_derived reads hf hs)
    have mem : pm ∈ heldMoves prm source fn pos 1 := by simp [heldMoves, hs, unstaged_one, statementMove?, stagedList?, kind, move]
    have held := held_reads (body_derived reads hf) hs mem
    refine ⟨pm, second_back root (fun x hx => ⟨(held x hx).1, (held x hx).2.1⟩) move fun is k hk place => ?_⟩
    obtain ⟨v0, there, prod⟩ := RootTypes.let_kids root move is c (List.mem_of_find?_eq_some find)
    have call : v0.prod = "call" := prod.trans (found_prod find)
    have none_ := let_alone root.derived.self is there (by rw [call]; decide) (q := "place") (by decide)
      (by rw [call]; decide)
    exact List.find?_eq_none.1 none_ k hk (by rw [place]; rfl)

/-- A result list whose results a library or host function returned goes on by
its edge. -/
theorem Here.resumed_list (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) (plain : m.Plain)
    (others : OthersKeep R src env m prior)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (source : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (is : pi.stmt = RootTypes.rowStmt fn f.point.pos s0) (one : f.point.phase = 1)
    (row : AtRow R src env entryStart m prior s f st0 strand fn f.point pi rd fuel written)
    (kind : pi.stmt.prod = "let_stmt") {k : String} (form : formOf pi.stmt = some (k, "tuple"))
    (value : valueForm? pi.stmt = none) (passes : propagated? pi.stmt = none) {c : Tree}
    (find : pi.stmt.kids.find? (·.prod == "call") = some c) {t : CallTarget} {as : List Tree}
    (inst : instanceOf? (R.params src) (R.source src) fn.name none (.node "expr" [c]) = some (t, as)) :
    Takes R src m prior s f st0 inputs strand fn f.point pi rd fuel (R.reading src m prior s f).store [] := by
  have begun := h.begun premises.validity source read
  have actual := source.trans (read.row f.act)
  have point := h.point_one one
  have tuple : (formOf pi.stmt).any (·.2 == "tuple") = true := by rw [form]; rfl
  have test : (testKind? pi.stmt).getD pi.stmt.prod = "let_stmt" := by simp [testKind?, value, kind]
  have taking : RootTypes.Taking (RootTypes.rowStmt fn f.point.pos s0) := by
    rw [← is]
    exact .inl ⟨test, .inr tuple⟩
  -- The state has the result the call declares.
  have returned : Returned (R.params src) (R.stateParams src) (R.source src) fn.name
      (RootTypes.rowStmt fn f.point.pos s0) f.point.pos st0 := by
    obtain ⟨_, sig, entry, counts, P, _⟩ := part_placed R src premises.accepts premises.reads premises.laws h.mem
    obtain ⟨_, _, map⟩ := RootTypes.map_read premises.reads h.mem
    have walk := walk_ok (c := R.symbolic src) (derives := R.derives src) premises.reads premises.laws h.mem map entry
      (entry_formed P entry) counts
    have state := h.state
    rw [SPt.of_plain h.caller] at state
    have at_ := (base_all premises.laws P entry walk _ st0 state h.named).1 (.inl Formed.tagClass_empty) st0 state
    exact at_.res.result one s0 h.stands taking
  rw [← is] at returned
  have called := returned.named test tuple
  rw [find] at called
  obtain ⟨dc, decl⟩ := Option.isSome_iff_exists.1 called
  have decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name (.node "expr" [c]) = some dc := decl
  have cases_ : ∃ d, (R.stateParams src).declared t.name = some d ∧ dc.decl = d ∧ dc.way = .target t ∧
      listResults (R.params src) (R.stateParams src) (R.source src) fn.name (.node "expr" [c]) =
        some (d.ctx.results.map (·.1)) := by
    have direct := premises.reads.direct fn.name (.node "expr" [c])
    rcases DescribeProof.declared_direct direct decl with
      ⟨g, bs, d, called, declared, rfl⟩ | ⟨t', bs, d, called, inst', declared, rfl⟩ | ⟨_, _, _, _, _, no, _⟩
    · rw [callOf_instance called] at inst
      cases inst
    · cases inst.symm.trans inst'
      refine ⟨d, declared, rfl, rfl, ?_⟩
      unfold listResults
      rw [called, inst]
      dsimp only
      rw [Option.bind_some, declared, Option.map_some]
    · rw [inst] at no
      cases no
  obtain ⟨d, declared, rfl, way, results⟩ := cases_
  have type : valueTy st0 (takenName f.point.pos) = some dc.decl.resultTy :=
    returned.listed test tuple dc (by rw [find]; exact decl) t way
  obtain ⟨pm, back⟩ : ∃ pm, Back s0 pm pi.stmt := by
    have find0 := find
    rw [is] at find0 ⊢
    exact list_back premises.reads h.mem h.stands (read.kind.symm.trans kind) find0
  have binds : ∀ x ∈ bindsAfter pi.stmt, Word x := by
    rw [tuple_binds back kind tuple]
    exact after_word premises.reads h.mem h.stands
  have fresh : ∀ x ∈ bindsAfter pi.stmt,
      binderName x f.point.pos ∉ [resultsName f.point.pos, hiddenName "result" f.point.pos] := by
    intro x inside mem
    have word := binds x inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with eq | eq
    · have name : x = "%results" := binder_name eq
      exact word.2 (by rw [name]; decide)
    · have name : x = "#" ++ "result" := binder_name eq
      exact word.1 (by rw [name]; decide +kernel)
  have reserved : ¬ OpenName (resultsName f.point.pos) :=
    acting_reserved (w := "%results") (by decide +kernel) f.point.pos
  have spares : Spares st0 f.readAct (R.reading src m prior s f) (resultsName f.point.pos) := by
    intro r mem q at_ value got refers
    have placed := others.placed s f h.ready st0 h.state r mem q at_ (.inr ⟨value, got, refers⟩)
    exact ⟨congrArg Place.root placed, fun p inside => open_root reserved
      (plain.store.get (p := q) got p (List.mem_append.2 inside))⟩
  obtain ⟨copy, steps⟩ := tuple_row (prm := R.params src) (src := R.source src) (name := fn.name) (pos := f.point.pos)
    (caller := none) (act := f.readAct) (fn := fn) kind form find inst
  have same : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo f.point f.readAct fn pi =
      stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨fn.name, f.point.pos, 1, none⟩ f.readAct fn pi :=
    congrArg (fun q => stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo q f.readAct fn pi) point
  cases copy with
  | none =>
    unfold Takes
    rw [same, steps]
    exact does_outside fun owner => absurd owner (by decide +kernel)
  | some copy =>
    have mem := h.slot_listed (copy := copy) (by rw [actual, ← h.own]; exact same.trans steps)
    have free := slot_free (f := f) (strand := strand) premises plain (x := hiddenName "result" f.point.pos)
      (hidden_reserved (w := "#result") (by decide +kernel) (by decide +kernel) f.point.pos)
    have unnamed : ∀ r ∈ st0.roots, r.1 ≠ hiddenName "result" f.point.pos := fun r there =>
      (slots_apart h premises.accepts premises.reads premises.laws r there).2 f.point.pos
    have owned := fun found got => h.taken_owned premises.accepts premises.reads premises.laws one taking mem
      (value := found) got
    have content := fun found got => h.slot_content mem (value := found) got
    have typed : ∀ v, (R.reading src m prior s f).store.get? (Place.binding f.readAct (hiddenName "result" f.point.pos)) =
        some (.owned v) → (R.setting src).typed v dc.decl.resultTy = true := fun v got => by
      have held := h.slot_typed mem
        (h.slot_value_typed premises.accepts premises.reads premises.laws one (.inl taking) mem got) type got
      unfold typedHeld at held
      exact (Bool.and_eq_true_iff.1 held).2
    rw [point] at row begun ⊢
    exact tuple_after_takes row premises.validity kind form value passes find inst decl way results type
      (fun long => results_in_order premises.reads h.mem h.stands back kind tuple find inst declared
        (long.trans (List.length_map _))) free owned unnamed content typed spares fresh
      begun

end Reached

end FormsProof

end Kernel
