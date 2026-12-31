module

public import Whitefoot.FormedRows.Phases

/-! # Resuming, dispatching and propagating a statement's value -/

@[expose] public section


namespace Kernel.FormedRows

variable {P : Type} {K : Control P → Prop} {prm : RowParams} {src : Source}
  {fuel : Nat} {act : ActId} {scope : List (String × String)}

theorem one_ends {p : Place} {copy : Option Bool} {k : Held → Row P}
    (ok : ∀ v, RowEnds K Other (k v)) : RowEnds K Other (takeOne p copy k) := by
  unfold takeOne
  split
  · exact .read _ _ ok
  · exact .consume _ _ ok
  · exact .outside _ (by decide +kernel)

theorem take_ends {xs : List (Place × Option Bool)} {k : List Held → Row P}
    (ok : ∀ vs, RowEnds K Other (k vs)) : RowEnds K Other (takeHeld xs k) := by
  induction xs generalizing k with
  | nil => exact ok []
  | cons pair _ ih =>
    cases pair
    rw [takeHeld]
    exact one_ends fun _ => ih fun _ => ok _

theorem propagate_ends (formed : SourceFormed prm src) {yes : Owned → Row P} {no : Held → Row P}
    (success : ∀ v, RowEnds K Other (yes v)) (failure : ∀ v, RowEnds K Other (no v)) (v : Held) :
    RowEnds K Other (propagateCont (prm.outcome src) yes no v) := by
  unfold propagateCont
  split
  · split
    · exact success _
    · exact failure _
    · exact .outside _ (formed.outcome _ _ (by assumption))
  · exact .outside _ (by decide +kernel)

theorem select_other {arms : List Tree} {v : Owned} {why : String}
    (h : selectArm prm src arms v = .error why) : Other why := by
  unfold selectArm at h
  dsimp only at h
  split at h
  · rename_i r hit
    subst h
    obtain ⟨⟨i, a⟩, _, given⟩ := List.exists_of_findSome?_eq_some hit
    dsimp only at given
    repeat' split at given
    all_goals first | (cases given; done) | (cases given; decide +kernel)
  · split at h
    · cases h
    · cases h; decide +kernel

def Path (fuel : Nat) (p : Tree) := PlaceShape p ∧ 2 * p.tokens.length + 2 ≤ fuel

theorem Path.ends {p : Tree} (h : Path fuel p) {k : KeyedPlace → Row P}
    (ok : ∀ q, RowEnds K Other (k q)) : RowEnds K Other (withPlace prm src act scope fuel p k) :=
  (evaluation K prm src act scope fuel).place h.1 h.2 ok

theorem Expression.through_operand {e p : Tree} (h : Expression fuel e) (found : scrutineeThrough? e = some p) :
    PlaceShape p ∧ 2 * p.tokens.length + 4 ≤ fuel := by
  cases h with
  | atom atom =>
    obtain ⟨shape, le⟩ := atom
    cases shape with
    | literal => cases found
    | move => cases found
    | borrow t _ place =>
      cases found
      refine ⟨place, ?_⟩
      simp only [Tree.tokens, Tree.tokensList, List.length_append, List.length_cons, List.length_nil] at le
      omega
    | read place =>
      have shape := place
      obtain ⟨x, ss, steps⟩ := place
      change (if (Tree.node "place" (.node "pbase" [.leaf x] :: ss)).prod == "place" &&
          ss.any isReferentStep then some (Tree.node "place" (.node "pbase" [.leaf x] :: ss)) else none) = some p at found
      split at found
      · cases found
        refine ⟨shape, ?_⟩
        simpa only [Tree.tokens, Tree.tokensList, List.append_nil] using le
      · cases found
  | infixOp =>
    unfold scrutineeThrough? at found
    split at found
    · next _ _ kids => simp [Tree.kids] at kids
    · next _ _ kids => simp [Tree.kids] at kids
    · cases found
  | _ => cases found

theorem Expression.through {e p : Tree} (h : Expression fuel e) (found : scrutineeThrough? e = some p) :
    Path fuel p := by
  obtain ⟨place, le⟩ := h.through_operand found
  exact ⟨place, by omega⟩

/-- A measured scrutinee evaluates the named place as a value, even when
the source borrowed it. Removing the borrow leaves enough fuel for the read. -/
theorem Expression.dispatched {e : Tree} (h : Expression fuel e) : Expression fuel (dispatchedExpr e) := by
  unfold dispatchedExpr
  split
  · next p found =>
    obtain ⟨place, le⟩ := h.through_operand found
    refine .atom ⟨.read place, ?_⟩
    simpa only [Tree.tokens, Tree.tokensList, List.append_nil] using le
  · exact h

variable {f : SourceFn} {p : SPos} {ph : Nat} {pi : PosInfo} {t : Tree}

theorem effective_prod : (effective pi).prod = pi.stmt.prod := by
  unfold effective partMove?
  split <;> rfl

theorem Phase.discard_at (h : Phase prm src f p ph) (eq : ph = 3)
    (info : posInfo f p = some pi) (eff : effective pi = t) (kind : t.prod = "expr_stmt")
    (fail : (t.kids.head?.bind fun c => callOf prm src (.node "expr" [c])) = none) : False := by
  have test := h.discard eq pi info (effective_prod.symm.trans (eff ▸ kind))
  rw [eff] at test
  cases head : t.kids.head? <;> simp [firstExpr, head] at fail test
  simp [fail] at test

theorem Phase.release_at (h : Phase prm src f p ph) (eq : ph = 15)
    (info : posInfo f p = some pi) (eff : effective pi = t) (kind : t.prod = "expr_stmt")
    (obj : (t.kids.head?.bind fun c => objectOf prm src (.node "expr" [c])) = none)
    (ext : (t.kids.head?.bind fun c => instanceOf? prm src f.name none (.node "expr" [c])) = none) :
    False := by
  have test := h.release eq pi info (effective_prod.symm.trans (eff ▸ kind))
  rw [eff] at test
  cases head : t.kids.head? <;> simp [firstExpr, head] at obj ext test
  simp [obj, ext] at test

end Kernel.FormedRows
