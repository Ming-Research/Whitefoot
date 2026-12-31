module

public import Whitefoot.StateProof.CallWrites
public import Whitefoot.StateProof.DomainAtom
public import Whitefoot.StateProof.Edges

/-!
# The actual inputs and results of window updates

Compare a successful operand list at the pre-call versions. A table can
fail to give an operand, in which case the stored node keeps its previous
input. The frame comparison follows physical places, including vacancies.
-/

@[expose] public section


namespace Kernel.StateProof

open CallWrites CallReads Growing Extend Writes

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

def operandFor (st : State σ) (info : CallInfo σ) (x : String) : Option TableOperand :=
  match info.refs.lookup x with
  | some r =>
    let r := st.canon r
    some (.ref ((st.targetsOf st.nodes.length r).filterMap fun t =>
      (st.rootVer t.root).map fun before => { target := t, src := st.writeSource (st.locationsOf t) t.root r, before }))
  | none => (info.values.lookup x).map fun y => .value (st.canon y)

/-- A reference that actually selects a complete window cannot lose its
operand in the pre-call version. -/
private theorem target_operand_eq {t : TableTarget} {e : RootEntry σ.toRelSetting} {s : Store}
    {p : Place} {q : Path}
    (held : contentIn (evalAll σ v st) t.src.ref = some e.held)
    (type : st.tyOf t.src.ref = some e.ty)
    (place : t.place v (evalAll σ v st) = some (p, q))
    (whole : (contentValue (evalAll σ v st) t.before).bind (·.at? q) = ownedAt s p) :
    t.operand σ v (evalAll σ v st) st.tyOf = storeOperand σ s e := by
  have ref : ∃ ks, e.held = .ref p ks := by
    unfold TableTarget.place at place
    rw [held] at place
    split at place
    · cases h : e.held with
      | ref z ks =>
        rw [h] at place
        obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 place
        cases eq
        exact ⟨ks, rfl⟩
      | owned => rw [h] at place; cases place
      | range => rw [h] at place; cases place
    · cases place
  obtain ⟨ks, ref⟩ := ref
  unfold TableTarget.operand
  rw [place, type, Option.bind_some]
  unfold storeOperand
  rw [ref]
  cases r : σ.referent e.ty with
  | none => rfl
  | some ty =>
    change _ = (ownedAt s p).map (fun w => (ty, w))
    rw [← whole]
    cases contentValue (evalAll σ v st) t.before <;> rfl

/-- Presence is a separate obligation. An empty target list cannot
supply a window merely because all its alternatives agree. -/
def Located (v : SValuation) (memo : List (String × Option Held)) : TableOperand → Prop
  | .value _ => True
  | .ref ts => ∃ t ∈ ts, ∃ p q, t.place v memo = some (p, q)

private theorem operand_value (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params) {e : RootEntry σ.toRelSetting} (he : e ∈ params)
    {s : Store} {op : String}
    (windows : ∀ target ∈ (tableCall st info op).targets, ∀ p q,
      target.place v (evalAll σ v st) = some (p, q) →
      (contentValue (evalAll σ v st) target.before).bind (·.at? q) = ownedAt s p) :
    ∃ o, operandFor st info e.name = some o ∧
      (∀ x, o.operand σ v (evalAll σ v st) st.tyOf = some x → storeOperand σ s e = some x) ∧
      (Located v (evalAll σ v st) o →
        o.operand σ v (evalAll σ v st) st.tyOf = storeOperand σ s e) := by
  have fm := formed_of formed
  obtain ⟨_, passed | passed⟩ := args.2.2 e he
  · obtain ⟨y, w, bound, held, content, type⟩ := passed
    have no : info.refs.lookup e.name = none := by
      cases h : info.refs.lookup e.name with
      | none => rfl
      | some r =>
        exact absurd (List.mem_map.2 ⟨_, mem_of_lookup _ h, rfl⟩)
          (nodup_apart fm.keys e.name (List.mem_map.2 ⟨_, mem_of_lookup _ bound, rfl⟩))
    have same : (TableOperand.value (st.canon y)).operand σ v (evalAll σ v st) st.tyOf =
        storeOperand σ s e := by
      simp only [TableOperand.operand, type, contentValue, content, held, storeOperand]
    exact ⟨.value (st.canon y), by rw [operandFor, no, bound]; rfl,
      fun _ hit => same.symm.trans hit, fun _ => same⟩
  · obtain ⟨r, _, bound, content, type, _⟩ := passed
    let ts := (st.targetsOf st.nodes.length (st.canon r)).filterMap fun tg =>
      (st.rootVer tg.root).map fun ver =>
        (⟨tg, st.writeSource (st.locationsOf tg) tg.root (st.canon r), ver⟩ : TableTarget)
    have same : ∀ t ∈ ts, ∀ p q, t.place v (evalAll σ v st) = some (p, q) →
        t.operand σ v (evalAll σ v st) st.tyOf = storeOperand σ s e := by
      intro t mem p q place
      have member : t ∈ (tableCall st info op).targets := by
        have name : e.name ∈ info.contract.params := by
          rw [← fm.params, ← args.1]
          exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩
        apply List.mem_flatMap.2
        refine ⟨.ref ts, List.mem_filterMap.2 ⟨e.name, name, ?_⟩, mem⟩
        rw [bound]
      have canon : t.src.ref = st.canon r := by
        obtain ⟨tg, _, mk⟩ := List.mem_filterMap.1 mem
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 mk
        exact canon_of_has wf (has_of_tyOf type)
      exact target_operand_eq (v := v) (t := t) (e := e) (by rw [canon]; exact content)
        (by rw [canon]; exact type) place (windows t member p q place)
    have one : ∀ x, ts.findSome? (TableTarget.operand σ v (evalAll σ v st) st.tyOf) = some x →
        storeOperand σ s e = some x := by
      intro x hit
      obtain ⟨t, mem, selected⟩ := List.exists_of_findSome?_eq_some hit
      cases place : t.place v (evalAll σ v st) with
      | none => simp [TableTarget.operand, place] at selected
      | some pq => exact (same t mem pq.1 pq.2 place).symm.trans selected
    refine ⟨.ref ts, by rw [operandFor, bound], one, ?_⟩
    rintro ⟨t, mem, p, q, place⟩
    rw [TableOperand.operand]
    cases found : ts.findSome? (TableTarget.operand σ v (evalAll σ v st) st.tyOf) with
    | some x => exact (one x found).symm
    | none => exact (List.findSome?_eq_none_iff.mp found t mem).symm.trans (same t mem p q place)

/-- At a call with a selected place per reference and agreement on the
entire selected window, the two evaluations use identical operand lists.
The induction follows the declaration order, before filtering any names. -/
theorem table_gives_eq {op : String} (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params) {s : Store}
    (located : ∀ ts, TableOperand.ref ts ∈ (tableCall st info op).operands →
      ∃ t ∈ ts, ∃ p q, t.place v (evalAll σ v st) = some (p, q))
    (windows : ∀ target ∈ (tableCall st info op).targets, ∀ p q,
      target.place v (evalAll σ v st) = some (p, q) →
      (contentValue (evalAll σ v st) target.before).bind (·.at? q) = ownedAt s p) :
    (tableCall st info op).gives σ v (evalAll σ v st) st.tyOf = storeGives σ op s params := by
  have names : params.map (·.name) = info.contract.params := by
    rw [← (formed_of formed).params, ← args.1, List.map_map]
    rfl
  have same : ∀ ps : List (RootEntry σ.toRelSetting), ps ⊆ params →
      ((ps.map (·.name)).filterMap (operandFor st info)).mapM
        (TableOperand.operand σ v (evalAll σ v st) st.tyOf) = ps.mapM (storeOperand σ s) := by
    intro ps
    induction ps with
    | nil => intro; rfl
    | cons e ps ih =>
      intro sub
      have he := sub List.mem_cons_self
      obtain ⟨o, eq, _, agree⟩ := operand_value wf formed args he windows
      have present : Located v (evalAll σ v st) o := by
        cases o with
        | value => trivial
        | ref ts =>
          apply located ts
          have name : e.name ∈ info.contract.params := by
            rw [← names]
            exact List.mem_map.2 ⟨e, he, rfl⟩
          exact List.mem_filterMap.2 ⟨e.name, name, eq⟩
      simp only [List.map_cons, List.filterMap_cons, eq]
      rw [List.mapM_cons, List.mapM_cons, agree present, ih (fun _ m => sub (List.mem_cons_of_mem _ m))]
  have inputs := same params (fun _ h => h)
  rw [names] at inputs
  exact congrArg (fun os : Option (List (σ.Ty × Owned)) => os.bind (σ.rowStored op)) inputs

theorem table_gives_at {op : String} (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params) {s : Store}
    (windows : ∀ target ∈ (tableCall st info op).targets, ∀ p q,
      target.place v (evalAll σ v st) = some (p, q) →
      (contentValue (evalAll σ v st) target.before).bind (·.at? q) = ownedAt s p)
    {g : List Owned × Owned} (hit : (tableCall st info op).gives σ v (evalAll σ v st) st.tyOf = some g) :
    storeGives σ op s params = some g := by
  have same : ∀ ps : List (RootEntry σ.toRelSetting), ps ⊆ params → ∀ xs,
      ((ps.map (·.name)).filterMap (operandFor st info)).mapM
        (TableOperand.operand σ v (evalAll σ v st) st.tyOf) = some xs →
      ps.mapM (storeOperand σ s) = some xs := by
    intro ps
    induction ps with
    | nil => exact fun _ _ h => h
    | cons e ps ih =>
      intro sub xs h
      obtain ⟨o, eq, one, _⟩ := operand_value wf formed args (sub List.mem_cons_self) windows
      simp only [List.map_cons, List.filterMap_cons, eq] at h
      obtain ⟨x, rest, rfl, hx, tail⟩ := DomainAtom.mapM_cons_some h
      rw [List.mapM_cons, one x hx, ih (fun _ m => sub (List.mem_cons_of_mem _ m)) rest tail]
      rfl
  have names : params.map (·.name) = info.contract.params := by
    rw [← (formed_of formed).params, ← args.1, List.map_map]
    rfl
  obtain ⟨xs, mapped, ran⟩ := Option.bind_eq_some_iff.1 hit
  have actual := same params (fun _ h => h) xs (by rw [names]; exact mapped)
  unfold storeGives
  rw [actual]
  exact ran

theorem stored_window_at {op : String} {k : Nat} {t : TableTarget} {old new : Owned}
    (wf : st.WellFormed = true) (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (returned : CallReturned σ st info v a b params result) (row : σ.rowOp info.callee = some op)
    (windows : ∀ target ∈ (tableCall st info op).targets, ∀ p q,
      target.place v (evalAll σ v st) = some (p, q) →
      (contentValue (evalAll σ v st) target.before).bind (·.at? q) = ownedAt a.store p)
    (member : (k, t) ∈ (tableCall st info op).windows)
    (put : (tableCall st info op).puts σ v (evalAll σ v st) st.tyOf k t old = some new) :
    ∃ p q, t.place v (evalAll σ v st) = some (p, q) ∧ (windowPlaces params)[k]? = some p ∧
      new.at? q = ownedAt b.store p ∧ ∀ r, ¬ q <+: r → ¬ r <+: q → new.at? r = old.at? r := by
  have agree := returned.2.2.2.2.2.2.2.2.2.2
  have ran := returned.2.2.2.2.2.2.2.2.2.1
  unfold TableCall.puts at put
  cases gives : (tableCall st info op).gives σ v (evalAll σ v st) st.tyOf with
  | none => rw [gives] at put; cases put
  | some pair =>
    obtain ⟨ws, res⟩ := pair
    cases place : t.place v (evalAll σ v st) with
    | none => rw [gives, place] at put; cases put
    | some here =>
      obtain ⟨p, q⟩ := here
      rw [gives, place] at put
      obtain ⟨w, atK, wrote⟩ := Option.bind_eq_some_iff.1 put
      have actual := table_gives_at wf formed args windows gives
      unfold rowAgrees at agree
      rw [row, Option.all_some] at agree
      replace agree := (Bool.and_eq_true_iff.1 agree).2
      rw [gives, Option.all_some] at agree
      dsimp only at agree
      obtain ⟨⟨ws', res'⟩, store, agree⟩ := any_some agree
      rw [actual] at store
      cases store
      have atPlace := List.all_eq_true.1 (Bool.and_eq_true_iff.1 agree).2 (k, t) member
      dsimp only at atPlace
      rw [place, Option.all_some] at atPlace
      dsimp only at atPlace
      rw [atK, Option.all_some, Bool.and_eq_true] at atPlace
      have pos : (windowPlaces params)[k]? = some p := of_decide_eq_true atPlace.1
      unfold rowExecuted at ran
      rw [row, Option.all_some, actual, Option.all_some] at ran
      have zipped : (p, w) ∈ (windowPlaces params).zip ws :=
        List.mem_of_getElem? (i := k) (List.getElem?_zip_eq_some.2 ⟨pos, atK⟩)
      have after : ownedAt b.store p = some w :=
        of_decide_eq_true (List.all_eq_true.1 (Bool.and_eq_true_iff.1 ran).2 (p, w) zipped)
      refine ⟨p, q, rfl, pos, ?_⟩
      rw [after]
      by_cases unchanged : old.at? q = some w
      · unfold Owned.putPart at wrote
        rw [ite_eq_left unchanged] at wrote
        cases wrote
        exact ⟨unchanged, fun _ _ _ => rfl⟩
      · have parts := putPart_reads wrote unchanged
        exact ⟨by simpa [Owned.at?] using parts.1 [], parts.2.2.1⟩

theorem stored_content_at {op : String} {k : Nat} {t : TableTarget} {before name : String} {ty : σ.Ty}
    {u : SValuation} (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (returned : CallReturned σ st info v a b params result) (row : σ.rowOp info.callee = some op)
    (member : (k, t) ∈ (tableCall st info op).windows)
    (supply : u = v.supply (CallWrites.newInputs st (callWritten σ st info) (rootContent st b)))
    (node : (callValued σ st info).node? name =
      some ⟨name, .ver (.stored before (tableCall st info op) k t), ty⟩) :
    let memo := evalAll σ u (callValued σ st info)
    contentIn memo name = match (contentValue memo before).bind
        ((tableCall st info op).puts σ v (evalAll σ v st) st.tyOf k t) with
      | some x => some (.owned x)
      | none => contentIn memo before := by
  subst u
  let u := v.supply (newInputs st (callWritten σ st info) (rootContent st b))
  let S := callValued σ st info
  let c := tableCall st info op
  have w := wellFormed_iff.1 wf
  have cf := callFormed_of formed
  have inv := callValued_inv laws w cf
  have C := Same.of_kept wf inv.wf.wellFormed inv.rooted.adds.nodes u
  have reads := tableCall_has w cf op
  have old : ∀ y ∈ c.reads, contentIn (evalAll σ u S) y = contentIn (evalAll σ v st) y := by
    intro y hy
    rw [C.content y (reads y hy)]
    unfold u
    rw [evalAll_supply v st _ newInputs_fresh]
  have types : ∀ y ∈ c.reads, S.tyOf y = st.tyOf y := fun y hy => C.types y (reads y hy)
  have sub := table_target_reads (windows_targets member)
  have puts : c.puts σ u (evalAll σ u S) S.tyOf k t = c.puts σ v (evalAll σ v st) st.tyOf k t :=
    tablePuts_congr c k t old types (fun _ _ => rfl) (fun _ _ => rfl)
      (fun y hy => old y (sub y hy)) rfl rfl
  have lacks : c.lacks σ u (evalAll σ u S) S.tyOf k t = false := by
    have eq : c.lacks σ u (evalAll σ u S) S.tyOf k t = c.lacks σ v (evalAll σ v st) st.tyOf k t :=
      tableLacks_congr c k t old types (fun _ _ => rfl) (fun _ _ => rfl)
        (fun y hy => old y (sub y hy)) (fun y hy => types y (sub y hy)) rfl rfl
    rw [eq]
    have agree := returned.2.2.2.2.2.2.2.2.2.2
    unfold rowAgrees at agree
    rw [row, Option.all_some] at agree
    simpa using List.all_eq_true.1 (Bool.and_eq_true_iff.1 agree).1 (k, t) member
  dsimp only
  rw [content_node inv.wf u node rfl]
  change (if c.lacks σ u (evalAll σ u S) S.tyOf k t = true then none
    else match (contentValue (evalAll σ u S) before).bind (c.puts σ u (evalAll σ u S) S.tyOf k t) with
      | some x => some (Held.owned x)
      | none => contentIn (evalAll σ u S) before) = _
  rw [puts, lacks]
  rfl

theorem call_cut_frame {r : String} {h : Held} {cut : Path} {z : Place}
    (returned : CallReturned σ st info v a b params result)
    (capture : Captured st v a b r h) (path : placeOf h cut = some z)
    (apart : ∀ p, OtherAt st info v a.store r p → p.overlaps z = false) :
    ∀ tail, (∀ q, PathAt st info v a.store r q → ¬ q <+: (cut ++ tail) ∧ ¬ (cut ++ tail) <+: q) →
      ownedAt a.store (z.below tail) = ownedAt b.store (z.below tail) := by
  intro tail off
  have R := returned_of (u := v) rfl rfl rfl returned
  apply Eq.symm
  apply R.changed.value
  intro p written
  rcases written_split r written with ⟨e, he, q, paths, eq⟩ | other
  · have atP := capture.path e.1 p q eq
    have below : placeOf h (cut ++ tail) = some (z.below tail) := placeOf_append path tail
    obtain ⟨left, right⟩ := off q ⟨e, he, paths⟩
    apply Bool.eq_false_iff.2
    intro overlap
    rcases Bool.or_eq_true_iff.1 overlap with first | second
    · exact left (placeOf_order capture.apart atP below first)
    · exact right (placeOf_order capture.apart below atP second)
  · have reverse : z.overlaps p = false := by
      rw [Place.overlaps, Bool.or_comm]
      exact apart p other
    exact apart_of_covers reverse (covers_append z tail)

end Kernel.StateProof
