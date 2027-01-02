module

public import Whitefoot.FormedRows.Flow
public import Whitefoot.FormedRows.PartMove

/-! # A return evaluated one result at a time -/

@[expose] public section


namespace Kernel.FormedRows

variable {prm : RowParams} {src : Source} {pt : SourcePt} {act : ActId} {pi : PosInfo}
  {tail : Prop} {next : SourcePt → Prop} {scope : List (String × String)}
  {es : List Tree} {i : Nat} {second : Bool} {m : PartMove} {fuel : Nat}

theorem hold_ends (saved : Saved pi.fuel m.held) {phase : Nat}
    (ok : next { pt with phase }) :
    Flows src tail next (holdRow (fun q _ => q) prm src pt act pi m phase) := by
  unfold holdRow
  split
  · exact .outside _ (by decide +kernel)
  · exact saved.ends (.finish _ ok)

theorem Expression.prod {e : Tree} (h : Expression fuel e) : e.prod = "expr" := by
  cases h <;> rfl

private theorem listed_move {e : Tree} (orig : Original fuel e)
    (move : partMove? scope (.node "return_stmt" [e]) = some m) :
    Saved fuel m.held ∧ Expression fuel ((rowExprs m.stmt).headD e) := by
  have each : ∀ x ∈ [e].filter (·.prod == "expr"), Original fuel x := by
    intro x mem
    cases List.mem_singleton.mp (List.mem_filter.mp mem).1
    exact orig
  obtain ⟨saved, xs, good, _, eq⟩ := part_move (s := .node "return_stmt" [e]) each move
  refine ⟨saved, ?_⟩
  have all : ∀ x ∈ rowExprs m.stmt, Expression fuel x := by
    rw [eq]
    change ∀ x ∈ (refill (·.prod == "expr") [e] xs).filter (·.prod == "expr"), Expression fuel x
    exact filled (fun x hx => (each x hx).1) good
  cases ls : rowExprs m.stmt with
  | nil => exact orig.1
  | cons x rest => exact all x (by rw [ls]; exact List.mem_cons_self)

def listedValue (prm : RowParams) (src : Source) (act : ActId) (caller : String)
    (fuel i : Nat) (q : SourcePt) (scope : List (String × String)) (e : Tree) : Row SourcePt :=
  match callOf prm src e with
  | some (g, as) => callRow (fun p _ => p) prm src act scope fuel g as [listSlot act i] (some q)
  | none =>
    match instanceOf? prm src caller none e with
    | some (t, as) => targetRow (fun p _ => p) prm src act scope fuel t as (listSlot act i) (some q)
    | none =>
      match objectOf prm src e with
      | some (op, [a]) => withAtom prm src act scope fuel a fun h => op.apply h (listSlot act i) q
      | some _ => .outside "an object's creation or share with other than one argument"
      | none => withExpr prm src act scope fuel e fun h => .write (listSlot act i) h (.finish (.goto q))

private theorem value_ends {caller : String} {q : SourcePt} {e : Tree} (formed : SourceFormed prm src)
    (h : Expression fuel e) (ok : next q) :
    Flows src tail next (listedValue prm src act caller fuel i q scope e) := by
  unfold listedValue
  split
  · next g as found => exact (h.call_of found).ends fun _ eq => by cases eq; exact ok
  split
  · next t as found =>
    obtain ⟨atoms, supplied⟩ := h.instance_of formed found
    exact supplied.ends atoms fun _ eq => by cases eq; exact ok
  split
  · next op a found => exact (h.object_of found a List.mem_cons_self).ends fun _ => object_ends ok
  · exact .outside _ (by decide +kernel)
  · exact h.ends formed fun _ => .write _ _ _ (.finish _ ok)

theorem list_ends (formed : SourceFormed prm src) (orig : ∀ e ∈ es, Original pi.fuel e)
    (lt : i < es.length) (after : next { pt with phase := afterListed es.length i })
    (held : next { pt with phase := 20 + 2 * i + 1 }) :
    Flows src tail next (listRow (fun q _ => q) prm src pt act pi es i second) := by
  unfold listRow
  rw [List.getElem?_eq_getElem lt]
  have h := orig es[i] (List.getElem_mem lt)
  let value := listedValue prm src act pt.fn pi.fuel i { pt with phase := afterListed es.length i }
  let item := listedItem pi.scope i es[i]
  change Flows src tail next (match partMove? pi.scope (.node "return_stmt" [es[i]]) with
    | none => value pi.scope es[i]
    | some mov =>
      if second then value (item.names pt.pos mov ++ pi.scope) ((rowExprs mov.stmt).headD es[i])
      else holdRow (fun q _ => q) prm src pt act pi (item.saving mov) (20 + 2 * i + 1))
  split
  · exact value_ends formed h.1 after
  · next mov found =>
    obtain ⟨saved, ready⟩ := listed_move h found
    split
    · exact value_ends formed ready after
    · refine hold_ends ?_ held
      intro x hx
      obtain ⟨orig, mem, rfl⟩ := List.mem_map.mp hx
      exact saved orig mem

/-- Only a return can interpret a phase of 20 or above as a result index. -/
def InBounds (s : Tree) (phase : Nat) : Prop :=
  s.prod = "return_stmt" → 20 ≤ phase → (phase - 20) / 2 < (s.kids.filter (·.prod == "expr")).length

theorem list_stage {s : Tree} {phase : Nat} {caller : String} (bound : InBounds s phase)
    (stage : listStage? prm src caller s phase = some (es, i, second)) :
    s.prod = "return_stmt" ∧ es = s.kids.filter (·.prod == "expr") ∧ i < es.length ∧
    InBounds s (afterListed es.length i) ∧ InBounds s (20 + 2 * i + 1) := by
  simp only [listStage_eq, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at stage
  split at stage
  · next ret =>
    split at stage
    · next test =>
      have enough := test.1
      have index := bound ret
      split at stage
      · cases stage
        refine ⟨ret, rfl, by omega, ?_, ?_⟩
        · unfold InBounds afterListed; split <;> intros <;> omega
        · unfold InBounds; intros; omega
      split at stage
      · cases stage
        refine ⟨ret, rfl, by omega, ?_, ?_⟩
        · unfold InBounds afterListed; split <;> intros <;> omega
        · unfold InBounds; intros; omega
      · cases stage
    · cases stage
  · cases stage

end Kernel.FormedRows
