module

public import Whitefoot.Safety

/-! # From the entry's received arguments to chapter 7 bindings -/

@[expose] public section


namespace Kernel

/-- The root of a saved selector is outside the new activation even if
the selection is empty. This alone says nothing about writes to it. -/
theorem EntryKey.outside_start {C P T : Type} [Code C P] {c : C} {b : Body T}
    {q : Place} (key : EntryKey (Machine.start c : Machine P).store b (Code.entryStart c).act q) :
    outsideAct (Code.entryStart (P := P) c).act q = true := by
  obtain ⟨_, _, h, lookup, sel⟩ := key
  have support : q ∈ h.support.places := by
    unfold RefSupport.places
    exact List.mem_append_right _ sel
  obtain ⟨_, _, _, ok⟩ := Machine.start_selects (EntryStart.mem_of_lookup lookup)
    (List.mem_append_right _ support)
  unfold outsideAct
  cases root : q.root <;> try rfl
  rw [root] at ok
  obtain ⟨rfl, mem⟩ := ok
  rw [EntryStart.act_of_caller mem]
  rfl

namespace EntryBindings

variable {T U : Type}

def saved (ps : List (String × U × Bool)) (args : List (String × Held)) :=
  (ps.zip args).filterMap fun x => if x.1.2.2 then some (entryName x.1.1, x.2.2) else none

def wanted (bs : List (String × T × BindMode)) (args : List (String × Held)) :=
  (bs.zip (args.take bs.length)).filterMap fun (p, (_, h)) =>
    if p.2.2 == .ref then some h else none

/-- The two readings agree in order on names and passing modes. Type
translation does not enter this comparison. -/
def sameModes (ps : List (String × U × Bool)) (bs : List (String × T × BindMode)) : Prop :=
  ps.map (fun p => (p.1, p.2.2)) = bs.map (fun p => (p.1, p.2.2 == .ref))

private theorem ordered {ps : List (String × U × Bool)} {bs : List (String × T × BindMode)}
    {args : List (String × Held)} (modes : sameModes ps bs)
    (names : (args.take ps.length).map Prod.fst = ps.map Prod.fst)
    (refs : ∀ x t h, (x, t, BindMode.ref) ∈ bs → (x, h) ∈ args → h.targets.isSome = true) :
    ps.length = bs.length ∧ ps.map Prod.fst = bs.map Prod.fst ∧
    (saved ps args).map Prod.fst = (bs.filter (·.2.2 == .ref)).map (fun p => entryName p.1) ∧
    (saved ps args).map Prod.snd = wanted bs args ∧
    (∀ h ∈ wanted bs args, h.targets.isSome = true) ∧
    (∀ x v, (x, Held.owned v) ∈ args.take ps.length → ∃ t, (x, t, BindMode.own) ∈ bs) := by
  unfold sameModes at modes
  induction ps generalizing bs args with
  | nil =>
    cases bs <;> simp [saved, wanted] at modes ⊢
  | cons p ps ih =>
    obtain ⟨x, u, r⟩ := p
    cases bs with
    | nil => cases modes
    | cons b bs =>
      obtain ⟨y, t, mode⟩ := b
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at modes
      obtain ⟨⟨rfl, rfl⟩, tail⟩ := modes
      cases args with
      | nil => cases names
      | cons a args =>
        obtain ⟨z, h⟩ := a
        simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.cons.injEq] at names
        obtain ⟨rfl, rest⟩ := names
        obtain ⟨len, ns, sn, sv, live, own⟩ := ih tail rest
          (fun i ty v hp ha => refs i ty v (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ ha))
        refine ⟨congrArg Nat.succ len, congrArg _ ns, ?_, ?_, ?_, ?_⟩
        · cases mode <;> simpa [saved] using sn
        · cases mode <;> simpa [saved, wanted] using sv
        · cases mode with
          | own => simpa [wanted] using live
          | ref =>
            have here := refs _ t h List.mem_cons_self List.mem_cons_self
            simpa [wanted, here] using live
        · intro i v mem
          rcases List.mem_cons.mp mem with eq | mem
          · cases eq
            cases mode with
            | own => exact ⟨t, List.mem_cons_self⟩
            | ref =>
              have bad := refs _ t (.owned v) List.mem_cons_self List.mem_cons_self
              cases bad
          · obtain ⟨ty, hp⟩ := own i v mem
            exact ⟨ty, List.mem_cons_of_mem _ hp⟩

private theorem same (xs : List Held) (live : ∀ h ∈ xs, h.targets.isSome = true) :
    ((xs.zip xs).all fun (a, b) => a.sameRef b) = true := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    have tail := ih fun x hx => live x (List.mem_cons_of_mem _ hx)
    simpa [Held.sameRef, live h List.mem_cons_self] using tail

theorem of_received [DecidableEq T] {ps : List (String × U × Bool)} {b : Body T}
    {tc : TypeCells T} {s : EntryStart} {ct : String → T} {ot : Nat → T}
    (modes : sameModes ps b.params) (received : Receives ps s.args)
    {constants : List (String × T × Owned)}
    (typed : StartTyped tc (some b) constants s ct ot) :
    s.args.map Prod.fst = b.boundNames ∧ entriesPaired b s.args = true ∧
    (∀ x v, (x, Held.owned v) ∈ s.args.drop b.params.length → False) ∧
    ∀ x v, (x, Held.owned v) ∈ s.args → ∃ t, (x, t, BindMode.own) ∈ b.params := by
  have refs : ∀ x t h, (x, t, BindMode.ref) ∈ b.params → (x, h) ∈ s.args → h.targets.isSome = true := by
    intro x t h hp ha
    have check := typed.refs b rfl x t hp h ha
    cases h with
    | owned => cases check
    | ref | range => rfl
  obtain ⟨len, ns, sn, sv, live, own⟩ := ordered modes received.1 refs
  have suffix : s.args.drop b.params.length = saved ps s.args := len ▸ received.2
  have noOwned (x : String) (v : Owned) (mem : (x, Held.owned v) ∈ s.args.drop b.params.length) : False := by
    rw [suffix] at mem
    have bad := live (.owned v) (sv ▸ (List.mem_map.mpr ⟨_, mem, rfl⟩ : Held.owned v ∈
      (saved ps s.args).map Prod.snd))
    cases bad
  refine ⟨?_, ?_, noOwned, ?_⟩
  · rw [← List.take_append_drop ps.length s.args, List.map_append, received.1, received.2]
    exact congr (congrArg List.append ns) sn
  · change (((s.args.drop b.params.length).map Prod.snd).length == (wanted b.params s.args).length &&
      ((((s.args.drop b.params.length).map Prod.snd).zip (wanted b.params s.args)).all
        fun (a, b) => a.sameRef b)) = true
    rw [suffix, sv]
    simpa using same _ live
  · intro x v mem
    rw [← List.take_append_drop ps.length s.args] at mem
    rcases List.mem_append.mp mem with front | back
    · exact own x v front
    · exact (noOwned x v (len ▸ back)).elim

end EntryBindings
end Kernel

namespace Kernel.EntryBindings

variable {T U : Type} [DecidableEq T] {ps : List (String × U × Bool)} {b : Body T}
  {tc : TypeCells T} {s : EntryStart} {ct : String → T} {ot : Nat → T}
  {constants : List (String × T × Owned)}

/-- The only two parameter lists of [PROG-3], after resolving Inputs. -/
def processParams (inputs : T) (params : List (String × T × BindMode)) : Prop :=
  params = [] ∨ ∃ x, params = [(x, inputs, .own)]

/-- Reception determines the entire list, including its suffix of saved
references. In the unary case the argument is the very value checked by
the joint caller and object typing. -/
theorem process_args {inputs : T} (shape : processParams inputs b.params)
    (modes : sameModes ps b.params) (received : Receives ps s.args)
    (typed : StartTyped tc (some b) constants s ct ot) :
    (b.params = [] ∧ s.args = []) ∨
    ∃ x v, b.params = [(x, inputs, .own)] ∧ s.args = [(x, .owned v)] ∧
      startValue tc s.objects ot inputs v = true := by
  have names := (of_received modes received typed).1
  rcases shape with empty | ⟨x, single⟩
  · exact .inl ⟨empty, by simpa [Body.boundNames, empty] using names⟩
  obtain ⟨v, mem, ok⟩ := typed.args b rfl x inputs (by simp [single])
  refine .inr ⟨x, v, single, ?_, ok⟩
  have len : s.args.length = 1 := by
    simpa [Body.boundNames, single] using congrArg List.length names
  obtain ⟨a, eq⟩ := List.length_eq_one_iff.mp len
  rw [eq] at mem ⊢
  rw [List.mem_singleton.mp mem]

/-- No hidden selector, range base or target survives on a process
argument, independently of what the caller stores in its slots. -/
theorem process_support {inputs : T} (shape : processParams inputs b.params)
    (modes : sameModes ps b.params) (received : Receives ps s.args)
    (typed : StartTyped tc (some b) constants s ct ot) {x : String} {h : Held}
    (mem : (x, h) ∈ s.args) :
    h.targets = none ∧ h.base = none ∧ h.selectors = [] ∧ h.support.places = [] := by
  rcases process_args shape modes received typed with ⟨_, args⟩ | ⟨_, _, _, args, _⟩
  · rw [args] at mem; cases mem
  · rw [args] at mem
    cases List.mem_singleton.mp mem
    exact ⟨rfl, rfl, rfl, rfl⟩

omit [DecidableEq T] in
theorem process_row {inputs : T} {prog : OwnProgram T} (shape : processParams inputs b.params)
    (rows : rowsOnRefParams prog = true) (member : b ∈ prog) : b.row = [] := by
  have all := List.all_eq_true.mp rows b member
  cases h : b.row with
  | nil => rfl
  | cons e es =>
    rcases shape with empty | ⟨x, single⟩
    · simp [h, empty] at all
    · simp [h, single] at all

end Kernel.EntryBindings
