module

public import Whitefoot.ResultProgress

/-! # Branch conditions, forwarding and updates -/

@[expose] public section


namespace Kernel.RowProgress
variable {T : Type} [Journal T] {tc : TypeCells T} {x : SourceTypes T} {prm : RowParams} {src : Source}
  {R : WalkState T → Row SourcePt → Prop} {s : WalkState T} {after : Unit → WalkState T → Prop}
  {scope : List (String × String)} {fuel : Nat} {act : ActId}

theorem Ends.stop (r : Ends tc R) {why} (ok : Check (.outside why) s after) :
    R s (.outside why) := r.out ((outside ..).mp ok).1

theorem Ends.propagate (r : Ends tc R) (sound : x.Sound tc prm src)
    {yes : Owned → Row SourcePt} {no : Held → Row SourcePt} {v t}
    (success : ∀ w, R t (yes w)) (failure : ∀ w, R t (no w)) :
    R t (propagateCont (prm.outcome src) yes no v) := by
  unfold propagateCont
  split
  · split
    · exact success _
    · exact failure _
    · exact r.out (sound.outcome _ _ (by assumption))
  · exact r.out (by decide +kernel)

variable [DecidableEq T]

variable (final : Bounded after)

include final in
omit [DecidableEq T] in
theorem resumed (r : Ends tc R) {caller stmt p} {w : Kind T → Walk T Unit} {k : Held → Row SourcePt}
    (ok : Check (Walk.resumed prm src caller stmt w) s after)
    (cont : ∀ a t, Check (w a) t after → ∀ v, a.admits tc v → R t (k v))
    (g : ∀ a, Grows (w a) := by intro; boundPost) :
    R s (takeOne p (resultCopy prm src caller stmt) k) := by
  rw [Walk.resumed,bind] at ok
  exact (take r.toRules p _).use (bound := bounded final g) ok cont

theorem branch (_r : Ends tc R) (sound : x.Sound tc prm src) {a : Kind T} {v : Held} {yes no}
    (ok : Check (Walk.branch x a) s after) (fit : a.admits tc v)
    (left : R s yes) (right : R s no) :
    R s (match (generalizing := false) v with
      | .owned (.agg false 1 .nil) => yes
      | .owned (.agg false 0 .nil) => no
      | _ => .outside "a condition that is no Bool") := by
  unfold Walk.branch at ok
  split at ok
  · subst a
    obtain ⟨v,rfl,f⟩ := Kind.admits_value fit
    rcases sound.truth _ f with rfl | rfl
    · exact right
    · exact left
  · exact absurd (by decide +kernel) ((outside ..).mp ok).1

omit [DecidableEq T] in
theorem dispatch {a : Kind T} {v : Held}
    (ok : Check (Walk.dispatch a) s after) (fit : a.admits tc v) :
    ∃ w, v = .owned w := by
  cases a <;> simp only [Walk.dispatch] at ok <;> try exact absurd (by decide +kernel) ((outside ..).mp ok).1
  obtain ⟨w,rfl,_⟩ := Kind.admits_value fit
  exact ⟨w,rfl⟩

theorem keptMap {A B C : Type} (ps : List A) (f : A → B) (g : A → C) :
    (((ps.map f).zip ps).map fun (p,i) => (p,g i)).map Prod.snd = ps.map g := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,List.zip_cons_cons,ih]

include final in
theorem update (r : Ends tc R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {u : UpdateCall} {mk resume}
    (ok : Check (do Walk.place x tc prm src scope fuel u.place
                    Walk.skip
                    discard (Walk.args x tc prm src scope fuel u.rest)) s after) :
    R s (updateRow mk prm src act scope fuel u resume) := by
  simp only [bind] at ok
  unfold updateRow takeUpdated
  apply ((operands r.toRules sound law act scope fuel).2.1 _).use ok
  intro _ t good q _
  split <;> first | apply r.moved good | apply r.skipped good
  all_goals
    intro _ h _
    change Check (Walk.args x tc prm src scope fuel u.rest >>= fun _ => pure ()) _ _ at h
    rw [bind] at h
    apply (takeArgs r sound law act scope fuel _).use h
    intro _ _ _ _ _
    split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)

include final in
theorem targetUpdate (r : Ends tc R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {u : TargetUpdate} {mk resume}
    (ok : Check (do Walk.place x tc prm src scope fuel u.place
                    let a ← Walk.next
                    let as ← Walk.atoms x tc prm src scope fuel u.rest
                    Walk.enter u.target (a :: as)) s after) :
    R s (targetUpdateRow mk prm src act scope fuel u resume) := by
  simp only [bind] at ok
  unfold targetUpdateRow takeUpdated
  apply ((operands r.toRules sound law act scope fuel).2.1 _).use ok
  intro _ t good q _
  split <;> first | apply (Gives.read r.toRules q.place).use good | apply (Gives.consume r.toRules q.place true).use good
  all_goals
    intro _ _ h _ fit
    apply (atoms r.toRules sound law act scope fuel _).use h
    intro _ _ yes _ rest
    exact enter r (.cons fit rest) yes

theorem wordRow (r : Ends tc R) (sound : x.Sound tc prm src)
    {why : String} (h : Check (Walk.word tc why) s after) (owner : stuckOwner why = some .typing)
    {p} {k : Held → Row SourcePt} (cont : ∀ t, after () t → ∀ z, R t (k (.owned (.int 64 false z)))) :
    R s (.read p k) := readWord r.toRules sound h owner p (fun v _ => k v) cont

end Kernel.RowProgress
