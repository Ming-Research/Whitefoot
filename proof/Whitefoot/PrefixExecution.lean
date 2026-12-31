module

public import Whitefoot.ByteProgress

/-! # Following the actual answers of one continuation -/

@[expose] public section


namespace Kernel.RowProgress
variable {I P : Type} {K : List Held → (I → Row P) → Prop}
  {xs : List Held} {ev : I → Row P}

theorem Follows.exec (h : Follows K xs ev) (k₀ : I) :
    ∀ reach s acc, xs = ((ev k₀).keyInputs reach s).map Prod.snd →
    (∃ rest endRow, K rest endRow ∧ ∃ middle events,
      ∀ k, execRow reach (ev k) s acc = execRow reach (endRow k) middle events) ∨
    ∃ why, stuckOwner why ≠ some .typing ∧ ∀ k, execRow reach (ev k) s acc = .stuck why := by
  induction h with
  | done d => exact fun _ _ _ _ => .inl ⟨_,_,d,_,_,fun _ => rfl⟩
  | @read vs p ev _ ih =>
    intro reach s acc ans
    cases defined : Access.defined { kind := .read, place := p.redirectBy reach.redirect } s reach.holding with
    | false =>
      exact .inr ⟨"a read of a place that does not exist, holds no value or does not admit it", by decide +kernel,
        fun k => by simp only [execRow, defined]⟩
    | true =>
      cases got : s.get? (p.redirectBy reach.redirect) with
      | none => exact .inr ⟨"a read of a place that does not exist, holds no value or does not admit it", by decide +kernel,
        fun k => by simp only [execRow, defined, got]⟩
      | some h =>
        simp only [Row.keyInputs,defined,got,List.map_cons] at ans
        have run : ∀ k, execRow reach (.read p fun h => ev h k) s acc = execRow reach (ev h k) s
            (acc ++ [.access { kind := .read, place := p.redirectBy reach.redirect } none]) := fun k => by
          simp only [execRow, defined, got]
        rcases ih h _ ans reach s (acc ++ [.access { kind := .read, place := p.redirectBy reach.redirect } none]) rfl with ⟨rest, endRow, good, middle, events, eq⟩ | ⟨why, ne, eq⟩
        · exact .inl ⟨rest, endRow, good, middle, events, fun k => (run k).trans (eq k)⟩
        · exact .inr ⟨why, ne, fun k => (run k).trans (eq k)⟩
  | @consume vs p mark ev _ ih =>
    intro reach s acc ans
    cases defined : Access.defined
        { kind := .consume, place := p.redirectBy reach.redirect, updateTarget := mark } s reach.writeHolding with
    | false =>
      exact .inr ⟨"a consumption of a place that does not exist, holds no value or does not admit it", by decide +kernel,
        fun k => by simp only [execRow, defined]⟩
    | true =>
      cases got : s.get? (p.redirectBy reach.redirect) with
      | none => exact .inr ⟨"a consumption of a place that does not exist, holds no value or does not admit it", by decide +kernel,
        fun k => by simp only [execRow, defined, got]⟩
      | some h =>
        cases put : s.put (p.redirectBy reach.redirect) none with
        | none => exact .inr ⟨"a consumption of a place that does not exist, holds no value or does not admit it", by decide +kernel,
        fun k => by simp only [execRow, defined, got, put]⟩
        | some s' =>
          simp only [Row.keyInputs,defined,got,put,List.map_cons] at ans
          have run : ∀ k, execRow reach (.consume p (fun h => ev h k) mark) s acc = execRow reach (ev h k) s'
              (acc ++ [.access { kind := .consume, place := p.redirectBy reach.redirect, updateTarget := mark }
                (if mark then some h else none)]) := fun k => by
            simp only [execRow, defined, got, put]
          rcases ih h _ ans reach s' (acc ++ [.access { kind := .consume, place := p.redirectBy reach.redirect, updateTarget := mark }
                (if mark then some h else none)]) rfl with ⟨rest, endRow, good, middle, events, eq⟩ | ⟨why, ne, eq⟩
          · exact .inl ⟨rest, endRow, good, middle, events, fun k => (run k).trans (eq k)⟩
          · exact .inr ⟨why, ne, fun k => (run k).trans (eq k)⟩
  | @write vs p v ev _ ih =>
    intro reach s acc ans
    cases defined : Access.defined { kind := .write, place := p.redirectBy reach.redirect } s
        reach.writeHolding with
    | false =>
      exact .inr ⟨whyWriteUndefined, by decide +kernel,
        fun k => by simp only [execRow, defined]⟩
    | true =>
      cases put : s.put (p.redirectBy reach.redirect) (some v) with
      | none => exact .inr ⟨whyWriteUndefined, by decide +kernel,
        fun k => by simp only [execRow, defined, put]⟩
      | some s' =>
        have run : ∀ k, execRow reach (.write p v (ev k)) s acc = execRow reach (ev k) s'
            (acc ++ RowEvent.ofWrite { kind := .write, place := p.redirectBy reach.redirect }
              (p.redirectBy reach.redirect) v) := fun k => by
          simp only [execRow, defined, put]
        simp only [Row.keyInputs,defined,put] at ans
        rcases ih reach s' (acc ++ RowEvent.ofWrite { kind := .write, place := p.redirectBy reach.redirect }
              (p.redirectBy reach.redirect) v) ans with ⟨rest, endRow, good, middle, events, eq⟩ | ⟨why, ne, eq⟩
        · exact .inl ⟨rest, endRow, good, middle, events, fun k => (run k).trans (eq k)⟩
        · exact .inr ⟨why, ne, fun k => (run k).trans (eq k)⟩
  | outside ne => exact fun _ _ _ _ => .inr ⟨_,ne,fun _ => rfl⟩



inductive TestFollows : List Held → Test → Prop where
  | read {vs p k} : (∀ v rest, vs = v :: rest → TestFollows rest (k v)) →
      TestFollows vs (.read p k)
  | outside {vs why} : stuckOwner why ≠ some .typing → TestFollows vs (.outside why)
  | result {vs b} : TestFollows vs (.result b)

theorem TestFollows.member {test} (h : TestFollows xs test) (w : MemberAt) (act : ActId) :
    TestFollows xs (w.test act test) := by
  induction h with
  | read _ ih => exact .read ih
  | outside ne => exact .outside ne
  | result => exact .result

theorem TestFollows.stuck {test} (h : TestFollows xs test) :
    ∀ holding s acc why, xs = (Test.keyInputs holding test s).map Prod.snd →
      evalTest holding test s acc = .error why → stuckOwner why ≠ some .typing := by
  induction h with
  | @read _ p k _ ih =>
    intro holding s acc why ans stopped
    simp only [evalTest] at stopped
    simp only [Test.keyInputs] at ans
    split at stopped
    · cases stopped; decide +kernel
    · rename_i v defined got other
      rw [defined,got] at ans
      cases e : p.root <;> first
        | exact absurd e (other _)
        | rw [e] at ans; exact ih v _ ans _ _ _ _ rfl stopped
    · cases stopped; decide +kernel
  | outside ne =>
    intro _ _ _ _ _ stopped
    cases stopped
    exact ne
  | result =>
    intro _ _ _ _ _ stopped
    cases stopped

def testEnd (xs : List Held) (ev : Unit → Row Bool) := TestFollows xs (rowTest (ev ()))

theorem Follows.test {ev : Unit → Row Bool} (h : Follows testEnd xs ev) : testEnd xs ev := by
  induction h with
  | done d => exact d
  | read _ ih => exact TestFollows.read ih
  | consume | write => exact TestFollows.outside (by decide +kernel)
  | outside ne => exact TestFollows.outside ne

def finished (_ : List Held) (ev : Unit → Row SourcePt) := ∃ ctl, ev () = .finish ctl

theorem Follows.member {ev : Unit → Row SourcePt} (h : Follows finished xs ev)
    (w : MemberAt) (act : ActId) : Follows finished xs (fun _ => w.row act (ev ())) := by
  induction h with
  | done d =>
    obtain ⟨ctl,e⟩ := d
    rw [e]
    cases ctl <;> simp only [MemberAt.row] <;>
      first | exact .done ⟨_,rfl⟩ | exact .outside (by decide +kernel)
  | read _ ih => simp only [MemberAt.row]; exact .read ih
  | consume _ ih => simp only [MemberAt.row]; exact .consume ih
  | write _ ih => simp only [MemberAt.row]; exact .write ih
  | outside ne => simp only [MemberAt.row]; exact .outside ne

variable {T : Type} [Journal T] {tc : TypeCells T}

theorem startCursor {pt act inputs tape flat widths}
    (exp : KeyExpansion pt act (Journal.sites T) inputs tape flat widths)
    (ok : Accepts tc flat (inputs.map Prod.snd)) :
    Cursor tc ⟨pt,act,inputs.map Prod.snd,widths,exp.reached⟩ {rest := tape} (inputs.map Prod.snd) [] :=
  ⟨Nat.le_refl _,by simp,⟨[],rfl,rfl⟩,fun _ => ⟨[],rfl⟩,flat,exp.expands,ok⟩

end Kernel.RowProgress
