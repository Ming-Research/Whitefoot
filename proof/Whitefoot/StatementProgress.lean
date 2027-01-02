module

public import Whitefoot.ExpressionProgress
public import Whitefoot.RowTypeTables

/-! # Handle reads, object operations and call arguments -/

@[expose] public section


namespace Kernel.RowProgress
variable {T A B : Type} [Journal T] {tc : TypeCells T} {x : SourceTypes T} {prm : RowParams} {src : Source}
  {R : WalkState T → Row SourcePt → Prop} {s : WalkState T} {post : A → WalkState T → Prop}

abbrev UnitRows (R : WalkState T → Row SourcePt → Prop) (t : WalkState T) (ev : Unit → Row SourcePt) := R t (ev ())

structure Ends (tc : TypeCells T) (R : WalkState T → Row SourcePt → Prop) extends Rules tc (UnitRows R) where
  finish : ∀ t ctl, R t (.finish ctl)
  copies : ∀ t home names read (ctl : List (String × Held) → Control SourcePt),
    R t (readRefs home names read fun vs => .finish (ctl vs))

omit [Journal T] in
theorem growsHandles (x : SourceTypes T) (tc : TypeCells T) (prm src sc fuel ps) [DecidableEq T] :
    Grows (Walk.handles x tc prm src sc fuel ps) := by
  induction ps with
  | nil => rw [Walk.handles]; growWalk
  | cons p ps ih =>
    rw [Walk.handles]
    refine Grows.bind (growPlace _ _ _ _ _ _ _) fun _ => Grows.bind Grows.next fun _ => ?_
    split
    · split
      · exact ih
      · exact Grows.out _
    · exact Grows.out _

omit [Journal T] in
theorem growsPass (ps : List (String × PassMode)) (as : List (Kind T)) : Grows (Walk.pass ps as) := by
  induction ps generalizing as with
  | nil => cases as <;> simp only [Walk.pass] <;> growWalk
  | cons p ps ih =>
    cases as with
    | nil => simp only [Walk.pass]; growWalk
    | cons a as =>
      obtain ⟨_,_⟩ := p
      simp only [Walk.pass]
      refine Grows.bind (ih as) (fun _ => ?_)
      growWalk

theorem nested {w : A → Walk T B} {k : A → B → WalkState T → Prop}
    (endOk : ∀ a, Bounded (k a)) (g : ∀ a, Grows (w a)) :
    Bounded (fun a t => Check (w a) t (k a)) :=
  fun a => bounded (w := fun _ : A => w a) (endOk a) (fun _ => g a) a

macro "boundPost" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | (exact fun _ _ h => h)
    | (with_reducible refine nested (fun _ => ?_) (fun a => ?_))
    | with_reducible exact growsHandles _ _ _ _ _ _ _
    | with_reducible exact growsPass _ _
    | (with_reducible refine Grows.bind ?_ (fun a => ?_))
    | (solve | growSuffix)
    | (unfold Walk.enter)
    | (unfold Walk.apply)
    | (unfold Walk.args)
    | (unfold Walk.returns)
    | (unfold Walk.assign)
    | (unfold Walk.dispatch)
    | (unfold Walk.spread)
    | (unfold Walk.branch)
    | (unfold discard; change Grows (_ >>= fun _ => pure ()))
    | split))

theorem Gives.use {rel : A → B → Prop} {w : Walk T A} {ev : (B → Row SourcePt) → Row SourcePt}
    (g : Gives (UnitRows R) rel w ev) (ok : Check w s post) {k : B → Row SourcePt}
    (cont : ∀ a t, post a t → ∀ v, rel a v → R t (k v))
    (bound : Bounded post := by boundPost) : R s (ev k) :=
  g bound ok (fun v _ => k v) cont

theorem Ends.out (r : Ends tc R) {t why} (h : stuckOwner why ≠ some .typing) : R t (.outside why) :=
  r.outside t why h

theorem Ends.put (r : Ends tc R) {t p v n} (h : R t n) : R t (.write p v n) :=
  r.write t p v (fun _ => n) h

theorem Ends.writes (r : Ends tc R) {t ps n} (h : R t n) : R t (writeAll ps n) := by
  induction ps with
  | nil => exact h
  | cons p ps ih => exact r.put ih

theorem Ends.jump (r : Ends tc R) {t mk info f act pos phase est target first own} :
    R t (edge mk prm info f act pos phase est target first own) := by
  unfold edge
  split
  · exact r.out (by decide +kernel)
  · dsimp only; split <;> exact r.finish _ _

theorem Ends.skipped (r : Ends tc R) {after : Unit → WalkState T → Prop}
    (h : Check Walk.skip s after) {p k} (cont : ∀ t, after () t → ∀ v, R t (k v)) :
    R s (.read p k) := by
  obtain ⟨a,t,e,ne,ok⟩ := skip h
  obtain ⟨rest,o,ss⟩ := s
  change rest = _ at e
  subst rest
  exact r.read a t o ss p (fun v _ => k v) ne (fun v _ => cont _ ok v)

theorem Ends.moved (r : Ends tc R) {after : Unit → WalkState T → Prop}
    (h : Check Walk.skip s after) {p k mark} (cont : ∀ t, after () t → ∀ v, R t (k v)) :
    R s (.consume p k mark) := by
  obtain ⟨a,t,e,ne,ok⟩ := skip h
  obtain ⟨rest,o,ss⟩ := s
  change rest = _ at e
  subst rest
  exact r.consume a t o ss p mark (fun v _ => k v) ne (fun v _ => cont _ ok v)

variable [DecidableEq T]

variable {after : Unit → WalkState T → Prop} (final : Bounded after)
include final in

theorem handles (r : Ends tc R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {scope fuel ps act}
    (ok : Check (Walk.handles x tc prm src scope fuel ps) s after) {k : List ObjId → Row SourcePt}
    (cont : ∀ t, after () t → ∀ os, R t (k os)) :
    R s (withHandles prm src act scope fuel ps k) := by
  induction ps generalizing s k with
  | nil => exact cont _ ok []
  | cons p ps ih =>
    simp only [Walk.handles,bind] at ok
    rw [withHandles]
    apply ((operands r.toRules sound law act scope fuel).2.1 p).use ok
    intro _ t h q _
    apply (Gives.read r.toRules q.place).use h
    intro a u good v fit
    cases a <;> simp only at good <;> try exact absurd (by decide +kernel) ((outside ..).mp good).1
    split at good
    · obtain ⟨v,rfl,hv⟩ := Kind.admits_value fit
      obtain ⟨o,rfl⟩ := law.handle (by assumption) hv
      exact ih good fun t h os => cont t h (o :: os)
    · exact absurd (by decide +kernel) ((outside ..).mp good).1

include final in
theorem objectApply (r : Ends tc R) (law : RowTypeTables x tc prm src)
    {op : ObjectOp} {a : Kind T} {v : Held} {dest n}
    (ok : Check (Walk.apply tc op a) s after) (fit : a.admits tc v) :
    R s (op.apply v dest n) := by
  cases op <;> cases a <;> simp only [Walk.apply] at ok <;>
    try exact absurd (by decide +kernel) ((outside ..).mp ok).1
  · obtain ⟨v,rfl,_⟩ := Kind.admits_value fit
    exact r.finish _ _
  · cases v <;> try cases fit
    rw [bind] at ok
    rw [ObjectOp.apply]
    apply (Gives.read r.toRules _).use ok
    intro b t good h admits
    cases b <;> simp only at good <;> try exact absurd (by decide +kernel) ((outside ..).mp good).1
    split at good
    · obtain ⟨w,rfl,hw⟩ := Kind.admits_value admits
      obtain ⟨o,rfl⟩ := law.handle (by assumption) hw
      exact r.finish _ _
    · exact absurd (by decide +kernel) ((outside ..).mp good).1

variable {as : List (Kind T)} {vs : List Held}
omit [DecidableEq T] [Journal T] in
theorem Many.length (h : Many tc as vs) : as.length = vs.length := by
  induction h <;> simp_all

omit [DecidableEq T] in
theorem pass {ps : List (String × PassMode)} (h : Many tc as vs)
    (ok : Check (Walk.pass ps as) s after) :
    after () s ∧ (∃ args, passArgs ps vs = .ok args ∧ args.map Prod.snd = vs) ∧
    (vs.filterMap fun | .owned v => some v | _ => none).length =
      (as.filter fun | .value _ => true | _ => false).length := by
  induction h generalizing ps after with
  | nil =>
    cases ps
    · exact ⟨ok,⟨[],rfl,rfl⟩,rfl⟩
    · exact absurd (by decide +kernel) ((outside ..).mp ok).1
  | @cons a v as vs hv _ ih =>
    cases ps with
    | nil => exact absurd (by decide +kernel) ((outside ..).mp ok).1
    | cons p ps =>
      obtain ⟨name,mode⟩ := p
      simp only [Walk.pass,bind] at ok
      obtain ⟨good,⟨args,eq,vals⟩,len⟩ := ih ok
      cases mode <;> cases a <;>
        try exact absurd (by decide +kernel) ((outside ..).mp good).1
      all_goals
        cases v <;> try contradiction
        exact ⟨good, ⟨_,by simp only [passArgs,eq]; rfl, by simp [vals]⟩, by simp [len]⟩

omit [DecidableEq T] in
theorem enter (r : Ends tc R) {target : CallTarget} {mk dest resume}
    (h : Many tc as vs) (ok : Check (Walk.enter target as) s after) :
    R s (enterTarget mk target vs dest resume) := by
  rw [Walk.enter,bind] at ok
  obtain ⟨good,⟨args,eq,_⟩,len⟩ := pass h ok
  simp only [enterTarget,withPassed,eq]
  cases resume with
  | none => exact r.out (by decide +kernel)
  | some n =>
    cases e : target.kind with
    | supplied => exact r.finish _ _
    | host fn writes ends =>
      cases ends
      · exact r.finish _ _
      rw [e] at good
      simp only at good
      split at good
      · rename_i count
        have len := len.trans count
        obtain ⟨v,one⟩ := List.length_eq_one_iff.mp len
        simp only [↓reduceIte]
        split
        · exact r.finish _ _
        · rename_i no; exact (no v one).elim
      · exact absurd (by decide +kernel) ((outside ..).mp good).1

omit [DecidableEq T] [Journal T] in
theorem allBound {args : List (String × Held)} {refs} {vals}
    (eq : ownedAll (args.map Prod.snd) = some vals) :
    (ownedAll ((boundArgs refs args).map Prod.snd)).isSome = true := by
  have all : ∀ l : List Held, (ownedAll l).isSome = true ↔ ∀ v ∈ l, ∃ w, v = .owned w := by
    intro l
    induction l with
    | nil => simp [ownedAll]
    | cons v l ih => cases v <;> simp [ownedAll,ih]
  have ok := (all _).mp (by rw [eq]; rfl)
  apply (all _).mpr
  intro v mem
  simp only [boundArgs,List.map_append,List.mem_append,List.mem_map,List.mem_filter] at mem
  rcases mem with ⟨a,ha,rfl⟩ | ⟨_,⟨a,⟨ha,_⟩,rfl⟩,rfl⟩ <;>
    exact ok _ (List.mem_map.mpr ⟨a,ha,rfl⟩)

include final in
theorem targetCall (r : Ends tc R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {scope fuel t args act mk dest resume}
    (ok : Check (Walk.target x tc prm src scope fuel t args) s after) :
    R s (targetRow mk prm src act scope fuel t args dest resume) := by
  rw [Walk.target,bind] at ok
  unfold targetRow
  exact (atoms r.toRules sound law act scope fuel args).use ok fun _ _ good _ h => enter r h good

include final in
theorem startTarget (r : Ends tc R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {scope fuel t args act mk dest resume}
    (ok : Check (Walk.startTarget x tc prm src scope fuel t args) s after) :
    R s (startTargetRow mk prm src act scope fuel t args dest resume) := by
  simp only [Walk.startTarget,bind] at ok
  unfold startTargetRow
  apply (atoms r.toRules sound law act scope fuel args).use ok
  intro as u good vs h
  obtain ⟨cond,⟨pairs,eq,vals⟩,_⟩ := pass h good
  split at cond
  · exact absurd (by decide +kernel) ((outside ..).mp cond).1
  rename_i notNone
  have has : (Walk.valueTypes as).isSome = true := by cases e : Walk.valueTypes as <;> simp_all
  obtain ⟨ts,e⟩ := Option.isSome_iff_exists.mp has
  obtain ⟨values,owned,_⟩ := h.owned e
  rw [← vals] at owned
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp (allBound (refs := referencesOf t.params) owned)
  simp only [withPassed,eq,ok]
  split <;> first | exact r.finish _ _ | exact r.out (by decide +kernel)

end Kernel.RowProgress
