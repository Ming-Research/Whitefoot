module

public import Whitefoot.KeyCursor

/-! # Consuming the bytes of a reached key -/

@[expose] public section


namespace Kernel.RowProgress
variable {T I P : Type} {K L : List Held → (I → Row P) → Prop}
  {xs : List Held} {ev : I → Row P}

theorem Follows.map (h : Follows K xs ev) (f : ∀ vs e, K vs e → L vs e) : Follows L xs ev := by
  induction h with
  | done d => exact .done (f _ _ d)
  | read _ ih => exact .read ih
  | consume _ ih => exact .consume ih
  | write _ ih => exact .write ih
  | outside ne => exact .outside ne

variable [Journal T] {tc : TypeCells T} {input : Input T} {s : WalkState T} {prior : Prior}

def Returned (tc : TypeCells T) (input : Input T) (i : Nat) (ps : Prior)
    (post : WalkState T → Held → Prop) (rest : List Held) (v : Held) :=
  ∃ t qs, Cursor tc input t rest qs ∧ Later i ps t.offset qs ∧ post t v

theorem earlier {i j ps qs post} {row : Unit → Row Held} (le : Later i ps j qs)
    (h : Follows (Back (Returned tc input j qs post)) xs row) :
    Follows (Back (Returned tc input i ps post)) xs row := by
  apply h.map
  rintro vs e ⟨v,eq,t,rs,c,d,p⟩
  exact ⟨v,eq,t,rs,c,le.trans d,p⟩

theorem keyStep {prm : RowParams} {src act scope fuel operand}
    {J : WalkState T → List Place → Prop} (k : Prelude.MapKey → List Place → I → Row P)
    (cur : Cursor tc input s xs prior)
    (run : Follows (Back (Returned tc input s.offset prior
      (fun t v => ∃ b ps ds, v = .range b ps ds ∧ J t ps))) xs
        (fun _ : Unit => withAtom prm src act scope fuel operand Operand.back))
    (next : ∀ t ps, J t ps → ∃ tail, t.rest = some .keyByte :: tail ∧
      let u := addSite t tail ⟨operand,s.offset,t.offset,fun a => withAtom prm src a scope fuel operand Operand.back⟩
      Listed u ∧ ∀ key : Prelude.MapKey, key.length = ps.length → ∀ left after,
        Cursor tc input u left after → Later s.offset prior u.offset after → Follows K left (k key ps)) :
    Follows K xs (fun i => withAtom prm src act scope fuel operand fun v =>
      match v with
      | .range _ ps _ => Row.readKeyBytes ps fun key => k key ps i
      | _ => .outside "a map subscript needs a map and a byte range") := by
  let cont : Held → I → Row P := fun v i => match v with
    | .range _ ps _ => Row.readKeyBytes ps fun key => k key ps i
    | _ => .outside "a map subscript needs a map and a byte range"
  change Follows K xs (fun i => withAtom prm src act scope fuel operand (fun v => cont v i))
  conv => arg 3; ext i; rw [Operand.withAtom_graft]
  apply graft run cont
  rintro taken rest v eq replay ⟨t,qs,c,later,b,ps,ds,rfl,j⟩
  subst xs
  obtain ⟨size,slice⟩ := cur.slice c later
  obtain ⟨q,places,via,found,len⟩ := Replay.width replay input.actor
  let site : KeySite := ⟨operand,s.offset,t.offset,fun a => withAtom prm src a scope fuel operand Operand.back⟩
  obtain ⟨tail,e,listed,more⟩ := next t ps j
  rw [← slice] at found
  obtain ⟨flat,ok,advance⟩ := c.block (site := site) e listed rfl size found
  rw [← len] at ok advance
  apply bytes ps (fun key => k key ps) ok
  intro used left split length accept key keyLen
  obtain ⟨after,cc,d⟩ := advance used left split length accept
  exact more key keyLen left after cc (later.trans d)

theorem Capture.follows {post row} (cap : Capture tc post s row) (cur : Cursor tc input s xs prior) :
    Follows (Back (Returned tc input s.offset prior post)) xs (fun _ : Unit => row) := by
  induction cap generalizing xs prior with
  | done h => exact .done ⟨_,rfl,_,_,cur,⟨Nat.le_refl _,fun _ _ => rfl⟩,h⟩
  | read ne _ ih =>
    apply Follows.read
    intro v rest eq
    subst xs
    obtain ⟨fit,c⟩ := cur.next ne
    exact earlier ⟨Nat.le_succ _,fun _ _ => rfl⟩ (ih v fit c)
  | consume ne _ ih =>
    apply Follows.consume
    intro v rest eq
    subst xs
    obtain ⟨fit,c⟩ := cur.next ne
    exact earlier ⟨Nat.le_succ _,fun _ _ => rfl⟩ (ih v fit c)
  | write _ ih => exact .write (ih cur)
  | outside ne => exact .outside ne
  | @key _ _ _ _ _ _ _ _ _ k _ shape _ inner ih =>
    apply keyStep (fun key ps _ => k key ps) cur (inner cur)
    intro t ps j
    obtain ⟨tail,e,listed⟩ := shape t ps j
    exact ⟨tail,e,listed,fun key len _ _ c le => earlier le (ih t ps j tail e key len c)⟩

def Ready (tc : TypeCells T) (input : Input T) (K : List Held → (I → Row P) → Prop)
    (s : WalkState T) (ev : I → Row P) :=
  ∀ xs prior, Cursor tc input s xs prior → Follows K xs ev

theorem rules : Rules tc (Ready tc input K) where
  read _ _ _ _ _ _ ne next _ _ cur := .read fun v rest eq => by
    subst_vars
    obtain ⟨fit,c⟩ := cur.next ne
    exact next v fit _ _ c
  consume _ _ _ _ _ _ _ ne next _ _ cur := .consume fun v rest eq => by
    subst_vars
    obtain ⟨fit,c⟩ := cur.next ne
    exact next v fit _ _ c
  write _ _ _ _ h _ _ cur := .write (h _ _ cur)
  outside _ _ ne _ _ _ := .outside ne
  key _ _ _ _ _ _ _ _ k cap next _ _ cur := by
    apply keyStep k cur (cap.follows cur)
    intro t ps j
    obtain ⟨tail,e,listed,more⟩ := next t ps j
    exact ⟨tail,e,listed,fun key len _ _ c _ => more key len _ _ c⟩

end Kernel.RowProgress
