module

public import Whitefoot.StatementProgress

/-! # Result lists, tuple binding and returned values -/

@[expose] public section


namespace Kernel.RowProgress
variable {T : Type} [Journal T] {tc : TypeCells T} {x : SourceTypes T} {prm : RowParams} {src : Source}
  {R : WalkState T → List Held → Row SourcePt → Prop} {Q : List Held → Prop} {s : WalkState T} {after : Unit → WalkState T → Prop}
  {scope : List (String × String)} {fuel : Nat} {act : ActId}

theorem select {arms : List Tree} {v : Owned} {why : String}
    (h : selectArm prm src arms v = .error why) : stuckOwner why ≠ some .typing := by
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

omit [Journal T] in
theorem growsTake (prm : RowParams) (f : SourceFn) (is : List Nat) :
    Grows (T := T) (Walk.takeHeld prm f is) := by
  induction is with
  | nil => rw [Walk.takeHeld]; growWalk
  | cons i is ih =>
    rw [Walk.takeHeld]
    refine Grows.bind ?_ (fun _ => ih)
    unfold Walk.takeOne
    growWalk

variable (final : Bounded after)

include final in
theorem takeList (r : Ends tc act R) {f : SourceFn} {is : List Nat} {k : List Held → Row SourcePt}
    {ps : List (Place × Option Bool)} (eq : ps.map Prod.snd = is.map (prm.copyResult f))
    (h : Check (Walk.takeHeld prm f is) s after)
    (cont : ∀ t, after () t → ∀ vs, vs.length = is.length → Holds R Any t (k vs)) :
    Holds R Q s (takeHeld ps k) := by
  induction is generalizing s ps k Q with
  | nil =>
    cases ps <;> try cases eq
    exact (cont _ h [] rfl).any
  | cons i is ih =>
    cases ps with
    | nil => cases eq
    | cons p ps =>
      obtain ⟨p,b⟩ := p
      simp only [List.map_cons,List.cons.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      rw [Walk.takeHeld,bind] at h
      rw [takeHeld]
      apply (take r.toRules p _).use (bound := bounded final (fun _ => growsTake _ _ _)) h
      intro _ t good v _
      exact ih eq good fun u ok vs len => cont u ok (v :: vs) (by simp [len])

omit [Journal T] in
private theorem fullLength {F : T → Owned → List Path → Bool} {ts : List T} {i ps}
    (h : partsFitF F [] i ts ps = true) :
    ((partsOf (.agg false 0 ps)).filterMap id).length = ts.length := by
  induction ts generalizing ps i with
  | nil => cases ps <;> first | rfl | cases h
  | cons t ts ih =>
    cases ps with
    | nil => cases h
    | vacant => simp [partsFitF,pathsUnder] at h
    | full v ps =>
      simp only [partsFitF,Bool.and_eq_true] at h
      simpa [partsOf,partsOf.partsList] using congrArg Nat.succ (ih h.2)

omit [Journal T] in
theorem fieldCount {t : T} {v : Owned} {ts}
    (h : fitsTy tc t v = true) (nil : tc.variants t = []) (e : fieldTypes tc t 0 = some ts) :
    ((partsOf v).filterMap id).length = ts.length := by
  unfold fieldTypes at e
  split at e
  · cases e
  rename_i no
  simp only [Bool.or_eq_true,not_or,Bool.not_eq_true,Option.isSome_eq_false_iff] at no
  obtain ⟨⟨⟨np,nh⟩,_⟩,ne⟩ := no
  have none : tc.elem t = Option.none := by simpa using ne
  simp only [nil] at e
  split at e
  · cases e
  rename_i key
  cases e
  obtain ⟨hp,tag,ps,rfl⟩ := FitEdit.agg_of_fit (tc := tc) np nh (m := v.size + 1) h
  simp only [fitsTy,fitsF,show ([] : List Path).contains [] = false from rfl,Bool.false_eq_true,
    ↓reduceIte,np,nh,none,nil,key,Bool.and_eq_true] at h
  exact fullLength h.2

theorem spread {a : Kind T} {v : Held} {n}
    (h : Check (Walk.spread tc n a) s after) (fit : a.admits tc v) :
    ∃ w, v = .owned w ∧ ((partsOf w).filterMap id).length = n := by
  cases a <;> simp only [Walk.spread] at h <;> try exact absurd (by decide +kernel) ((outside ..).mp h).1
  obtain ⟨w,rfl,f⟩ := Kind.admits_value fit
  split at h
  · rename_i ts nil e
    split at h
    · exact ⟨w,rfl,(fieldCount f nil e).trans (Eq.symm (by assumption))⟩
    · exact absurd (by decide +kernel) ((outside ..).mp h).1
  · exact (untyped _ _ h).elim

variable [DecidableEq T]

theorem exprs (r : Ends tc act R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {before : Sofar Unit} (here : Knows act before () Q) (scope : List (String × String)) (fuel : Nat) (es : List Tree) :
    Gives (UnitRows R) Q (Many tc) (Walk.exprs x tc prm src scope before fuel es)
      (fun _ k => withExprs prm src act scope fuel es k) := by
  induction es generalizing before Q with
  | nil => simp only [Walk.exprs]; exact Gives.pure .nil
  | cons a es ih =>
    simp only [Walk.exprs]
    exact (expr r.toRules sound law here scope fuel a).bind fun _ _ fit =>
      (ih (by exact Knows.drop (here.and fun _ ran => ran))).bind fun _ _ tail => Gives.pure (.cons fit tail)

include final in
theorem held (r : Ends tc act R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {ps : List (String × Tree)} {pos n} {before : Sofar Unit} (here : Knows act before () Q)
    (ok : Check (Walk.args x tc prm src scope before fuel ps) s (fun _ t => after () t))
    (cont : ∀ t, after () t → Holds R Any t n) :
    Holds R Q s (holdAll prm src act scope fuel pos ps n) := by
  unfold Walk.args at ok
  induction ps generalizing s before Q with
  | nil => exact (cont s ok).any
  | cons p ps ih =>
    obtain ⟨name,a⟩ := p
    simp only [List.map_cons,Walk.atoms,bind,pureCheck] at ok
    rw [holdAll]
    refine Gives.use (bound := bounded (post := fun _ => after ()) (fun _ => final ()) (fun _ => growAtoms _ _ _ _ _ _ _ _))
      ((operands r.toRules sound law scope fuel).1 _ _ here a) ok ?_
    intro _ _ good _ _
    refine r.put (ih ?_ good)
    exact Knows.drop (here.and fun _ ran => ran)

theorem takeArgs (r : Ends tc act R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {before : Sofar Unit} (here : Knows act before () Q) (scope : List (String × String)) (fuel : Nat)
    (ps : List (String × Tree)) :
    Gives (UnitRows R) Q (fun as (args : List (String × Held)) => Many tc as (args.map Prod.snd))
      (Walk.args x tc prm src scope before fuel ps) (fun _ k => withArgs prm src act scope fuel ps k) := by
  unfold Walk.args withArgs
  induction ps generalizing before Q with
  | nil => simp only [List.map_nil,Walk.atoms]; exact Gives.pure .nil
  | cons p ps ih =>
    obtain ⟨name,a⟩ := p
    simp only [List.map_cons,Walk.atoms]
    refine Gives.bind (j := fun v _ k => withAtoms prm src act scope fuel (ps.map Prod.snd)
      fun vs => k ((name,v) :: (ps.map Prod.fst).zip vs)) ((operands r.toRules sound law scope fuel).1 _ _ here a) ?_
    intro κ v fit
    refine Gives.bind (j := fun args _ k => k ((name,v) :: args)) (ih ?_) ?_
    · exact Knows.drop (here.and fun _ ran => ran)
    · intro _ _ rest
      exact Gives.pure (.cons fit rest)

include final in
theorem hold (r : Ends tc act R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {pi m mk pt second}
    (ok : Check (Walk.hold x tc prm src pi m) s after) :
    Holds R Fresh s (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact r.out (by decide +kernel)
  · change Check (Walk.args x tc prm src pi.scope .start pi.fuel m.held >>= fun _ => pure ()) s after at ok
    simp only [bind,pureCheck] at ok
    exact held final r sound law (after := after) Knows.start ok fun _ _ => r.finish _ _

include final in
theorem call (r : Ends tc act R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {ps mk g dest resume}
    (ok : Check (discard (Walk.args x tc prm src scope .start fuel ps)) s after) :
    Holds R Fresh s (callRow mk prm src act scope fuel g ps dest resume) := by
  change Check (Walk.args x tc prm src scope .start fuel ps >>= fun _ => pure ()) s after at ok
  rw [bind] at ok
  unfold callRow
  apply (takeArgs r sound law Knows.start scope fuel ps).use ok
  intro _ _ _ _ _
  split
  · exact r.finish _ _
  · exact r.out (by decide +kernel)

include final in
theorem tail (r : Ends tc act R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    {ps mk pt f}
    (ok : Check (do let as ← Walk.atoms x tc prm src scope .start fuel ps; Walk.pass f.modes as) s after) :
    Holds R Fresh s (tailRow mk prm src posInfo pt act scope fuel f ps) := by
  rw [bind] at ok
  unfold tailRow
  apply (atoms r.toRules sound law Knows.start scope fuel ps).use ok
  intro _ _ good _ fit
  obtain ⟨_,⟨_,eq,_⟩,_⟩ := pass fit good
  simp only [withPassed,eq]
  exact r.finish _ _

end Kernel.RowProgress
