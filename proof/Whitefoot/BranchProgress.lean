module

public import Whitefoot.ResultProgress

/-! # Branch conditions, forwarding and updates -/

@[expose] public section


namespace Kernel.RowProgress
variable {T : Type} [Journal T] {tc : TypeCells T} {x : SourceTypes T} {prm : RowParams} {src : Source}
  {R : WalkState T → List Held → Row SourcePt → Prop} {Q : List Held → Prop} {s : WalkState T} {after : Unit → WalkState T → Prop}
  {scope : List (String × String)} {fuel : Nat} {act : ActId}

theorem Ends.stop (r : Ends tc act R) {why} (ok : Check (.outside why) s after) :
    Holds R Q s (.outside why) := r.out ((outside ..).mp ok).1

theorem Ends.propagate (r : Ends tc act R) (sound : x.Sound tc prm src)
    {yes : Owned → Row SourcePt} {no : Held → Row SourcePt} {v t}
    (success : ∀ w, Holds R Q t (yes w)) (failure : ∀ w, Holds R Q t (no w)) :
    Holds R Q t (propagateCont (prm.outcome src) yes no v) := by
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
theorem resumed (r : Ends tc act R) {caller stmt p} {w : Sofar Unit → Kind T → Walk T Unit} {k : Held → Row SourcePt}
    (ok : Check (Walk.resumed prm src caller stmt w) s after)
    (cont : ∀ a t, Check (w .taken a) t after → ∀ v, a.admits tc v →
      Holds R (After Fresh (fun _ k => takeOne p (resultCopy prm src caller stmt) k) v) t (k v))
    (g : ∀ a, Grows (w .taken a) := by intro; boundPost) :
    Holds R Fresh s (takeOne p (resultCopy prm src caller stmt) k) := by
  rw [Walk.resumed,bind] at ok
  exact (take r.toRules p _).use (bound := bounded final g) ok cont

theorem branch (_r : Ends tc act R) (sound : x.Sound tc prm src) {a : Kind T} {v : Held} {yes no}
    (ok : Check (Walk.branch x a) s after) (fit : a.admits tc v)
    (left : Holds R Q s yes) (right : Holds R Q s no) :
    Holds R Q s (match (generalizing := false) v with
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

/-- What an in-place update has read once it has its target's value. -/
theorem updatedAt {q : KeyedPlace} {v : Held} {target : Tree} {ev : Cps Held}
    (one : ∀ taken, Ran ev v taken → Ran (fun _ k => .read q.place k) v taken) :
    Knows act (Walk.updated prm src scope fuel target) ()
      (After (After Fresh (fun _ k => withPlace prm src act scope fuel target k) q) ev v) := by
  unfold Walk.updated
  refine Knows.drop (a := v) (Knows.and (a := q) (Knows.start.and fun _ ran => ran) ?_)
  exact fun taken ran => one taken ran

/-- A replay does not ask how a value was taken. -/
theorem Ran.moved {p q : Place} {mark : Bool} {v : Held} {taken : List Held}
    (h : Ran (fun _ k => .consume p k mark) v taken) : Ran (fun _ k => .read q k) v taken := by
  have back := h (fun v => .finish (.goto v)) []
  cases taken with
  | nil => cases back
  | cons a taken => exact fun k ys => h k ys

include final in
theorem update (r : Ends tc act R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {u : UpdateCall} {mk resume}
    (ok : Check (do Walk.place x tc prm src scope .start fuel u.place
                    Walk.skip
                    discard (Walk.args x tc prm src scope (Walk.updated prm src scope fuel u.place) fuel u.rest)) s after) :
    Holds R Fresh s (updateRow mk prm src act scope fuel u resume) := by
  simp only [bind] at ok
  unfold updateRow takeUpdated
  apply ((operands r.toRules sound law scope fuel).2.1 _ _ Knows.start _).use ok
  intro _ t good q _
  split <;> first
    | apply (Gives.move r.toRules q.place true).use good
    | apply (Gives.skip r.toRules q.place).use good
  all_goals
    intro _ _ h _ _
    change Check (Walk.args x tc prm src scope _ fuel u.rest >>= fun _ => pure ()) _ _ at h
    rw [bind] at h
    refine Gives.use (takeArgs r sound law ?_ scope fuel _) h ?_
  any_goals first
    | exact updatedAt fun _ ran => ran.moved
    | exact updatedAt fun _ ran => ran
  all_goals
    intro _ _ _ _ _
    split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)

include final in
theorem targetUpdate (r : Ends tc act R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {u : TargetUpdate} {mk resume}
    (ok : Check (do Walk.place x tc prm src scope .start fuel u.place
                    let a ← Walk.next
                    let as ← Walk.atoms x tc prm src scope (Walk.updated prm src scope fuel u.place) fuel u.rest
                    Walk.enter u.target (a :: as)) s after) :
    Holds R Fresh s (targetUpdateRow mk prm src act scope fuel u resume) := by
  simp only [bind] at ok
  unfold targetUpdateRow takeUpdated
  apply ((operands r.toRules sound law scope fuel).2.1 _ _ Knows.start _).use ok
  intro _ t good q _
  split <;> first
    | apply (Gives.consume r.toRules q.place true).use good
    | apply (Gives.read r.toRules q.place).use good
  all_goals
    intro _ _ h _ fit
    refine Gives.use (atoms r.toRules sound law ?_ scope fuel _) h ?_
  any_goals first
    | exact updatedAt fun _ ran => ran.moved
    | exact updatedAt fun _ ran => ran
  all_goals
    intro _ _ yes _ rest
    exact enter r (.cons (by assumption) rest) yes

omit [DecidableEq T] in
theorem wordRow (r : Ends tc act R) (sound : x.Sound tc prm src)
    {why : String} (h : Check (Walk.word tc why) s after) (owner : stuckOwner why = some .typing)
    {p} {k : Held → Row SourcePt} (cont : ∀ t, after () t → ∀ z, Holds R Any t (k (.owned (.int 64 false z)))) :
    Holds R Q s (.read p k) := by
  rw [Walk.word,bind] at h
  obtain ⟨a,t,e,ne,ok⟩ := next h
  obtain ⟨rest,o,ss⟩ := s
  change rest = _ at e
  subst rest
  refine fun used _ => r.read _ _ _ _ used p (fun v _ => k v) (by simpa using ne) fun v fit => ?_
  split at ok
  · rename_i eq
    subst a
    obtain ⟨z,rfl,_⟩ := word sound fit
    exact cont _ ok z _ trivial
  · exact absurd owner ((outside ..).mp ok).1

end Kernel.RowProgress
