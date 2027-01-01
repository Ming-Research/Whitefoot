module

public import Whitefoot.DescribeProof.EntryArrivals
public import Whitefoot.DescribeProof.Expressions.Operations
public import Whitefoot.DescribeProof.Expressions.Borrows
public import Whitefoot.OwnProofs.ReferenceNames

/-!
# The arguments of a call (part L8, #2154)

A call's row evaluates its arguments in order, each an atom, and names each
value by its parameter; the acts of its edge do the same, and what the call is
given names what those acts name (`Made`). So each argument's name stands for
the row's value after the acts (`arguments_evaluated`), and the values the call
passes are the entries of its return's frame (`return_args`).

`ReturnArgs` asks that a value parameter gets an owned value and a reference
parameter a reference. Chapter 7 says so of a call's row (`call_kinds`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Arguments

open StateProof
open _root_.Kernel.DescribeProof.Formed (Rootless)

/-! ## What a call is given, argument by argument -/

section Made

variable {σ : StateSetting}

/-- An argument of a call: its parameter, the acts that evaluate it, the name
they give its value, and whether the parameter is a reference. -/
abbrev Part (σ : StateSetting) : Type := String × List (Act σ) × String × Bool

/-- The arguments `as`, each evaluated by `value` under the name `nm` gives it,
at the parameters `params`. -/
inductive Made (value : String → Tree → Option (List (Act σ) × String)) (nm : String → String)
    (params : List (String × σ.Ty)) : List (String × Tree) → List (Part σ) → Prop
  | nil : Made value nm params [] []
  | cons {n x : String} {a : Tree} {ty : σ.Ty} {acts : List (Act σ)} {as : List (String × Tree)} {ps : List (Part σ)} :
      List.lookup n params = some ty → value (nm s!"argument {n}") a = some (acts, x) → Made value nm params as ps →
        Made value nm params ((n, a) :: as) ((n, acts, x, (σ.referent ty).isSome) :: ps)

variable {value : String → Tree → Option (List (Act σ) × String)} {nm : String → String}
  {params : List (String × σ.Ty)}

theorem made_of {g : String × Tree → Option (Part σ)}
    (one : ∀ n a p, g (n, a) = some p → ∃ ty acts x, List.lookup n params = some ty ∧
      value (nm s!"argument {n}") a = some (acts, x) ∧ p = (n, acts, x, (σ.referent ty).isSome)) :
    ∀ (as : List (String × Tree)) (ps : List (Part σ)), as.mapM g = some ps → Made value nm params as ps
  | [], ps, h => by
    rw [List.mapM_nil] at h
    cases h
    exact .nil
  | (n, a) :: as, ps, h => by
    rw [List.mapM_cons] at h
    obtain ⟨p, here, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rest, more, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨ty, acts, x, found, made, rfl⟩ := one n a p here
    exact .cons found made (made_of one as rest more)

/-- What a call is given is made of its arguments. -/
theorem info_made {dc : DeclaredCall σ} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoBy value dc nm result site = some (acts, info)) :
    ∃ ps, Made value nm info.ctx.params dc.args ps ∧ acts = ps.flatMap (·.2.1) ∧
      info.values = (ps.filterMap fun p => if p.2.2.2 then none else some (p.1, p.2.2.1)) ∧
      info.refs = ps.filterMap fun p => if p.2.2.2 then some (p.1, p.2.2.1) else none := by
  unfold callInfoBy at h
  obtain ⟨ps, all, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  refine ⟨ps, made_of (fun n a p here => ?_) _ _ all, rfl, rfl, rfl⟩
  obtain ⟨ty, found, here⟩ := Option.bind_eq_some_iff.1 here
  obtain ⟨⟨acts, x⟩, made, here⟩ := Option.bind_eq_some_iff.1 here
  cases here
  exact ⟨ty, acts, x, found, made, rfl⟩

theorem Made.names {as : List (String × Tree)} {ps : List (Part σ)} (h : Made value nm params as ps) :
    ps.map (·.1) = as.map (·.1) := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg (_ :: ·) ih

/-- Whether an argument is passed as a reference is its parameter's to say. -/
theorem Made.kind {as : List (String × Tree)} {ps : List (Part σ)} (h : Made value nm params as ps) :
    ∀ p ∈ ps, ∃ ty, (p.1, ty) ∈ params ∧ p.2.2.2 = (σ.referent ty).isSome := by
  induction h with
  | nil => exact fun _ mem => by cases mem
  | cons found _ _ ih =>
    intro p mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨_, StateProof.mem_of_lookup _ found, rfl⟩
    · exact ih p mem

/-- Arguments that are evaluated as atoms are operands. -/
theorem Made.parts {rd : ActReads σ} {fuel : Nat} {as : List (String × Tree)} {ps : List (Part σ)}
    (h : Made value nm params as ps)
    (atom : ∀ q ∈ as, ∀ r, value (nm s!"argument {q.1}") q.2 = some r →
      atomActs rd (nm s!"argument {q.1}") fuel q.2 = some r) :
    PartsOf rd fuel (as.map (·.2)) (ps.map fun p => (p.2.1, p.2.2.1)) := by
  induction h with
  | nil => exact .nil
  | cons _ made _ ih =>
    exact .cons _ (atom _ List.mem_cons_self _ made) (ih fun q mem => atom q (List.mem_cons_of_mem _ mem))

end Made

/-! ## The frame the call returns from -/

section Return

variable {σ : StateSetting} {st : State σ} {v : SValuation} {info : CallInfo σ}

/-- What the names of operands stand for, one by one. -/
theorem stands_each {rd : ActReads σ} {ns : List Tree} {xs : List String} {hs : List Held}
    (h : OperandsStand rd st v ns xs hs) : hs.length = xs.length ∧ ∀ x w, (x, w) ∈ xs.zip hs →
      ∃ t, st.tyOf (st.canon x) = some t ∧ contentIn (evalAll σ v st) (st.canon x) = some w ∧
        typedHeld σ w t = true := by
  induction h with
  | nil => exact ⟨rfl, fun _ _ mem => by cases mem⟩
  | cons here _ ih =>
    refine ⟨congrArg (· + 1) ih.1, fun x w mem => ?_⟩
    rw [List.zip_cons_cons] at mem
    rcases List.mem_cons.1 mem with is | mem
    · cases is
      obtain ⟨t, _, node, content, typed⟩ := here
      exact ⟨t, node, content, typed⟩
    · exact ih.2 x w mem

/-- Each argument has a value, which its parameter's name goes with. -/
theorem partner : ∀ {ps : List (Part σ)} {hs : List Held}, hs.length = ps.length → ∀ {p : Part σ}, p ∈ ps →
    ∃ h, (p, h) ∈ ps.zip hs ∧ (p.1, h) ∈ (ps.map (·.1)).zip hs
  | [], _, _, _, mem => by cases mem
  | _ :: _, [], len, _, _ => by simp at len
  | q :: ps, h :: hs, len, p, mem => by
    rw [List.map_cons, List.zip_cons_cons, List.zip_cons_cons]
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨h, List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨w, one, two⟩ := partner (ps := ps) (hs := hs) (by simpa using len) mem
      exact ⟨w, List.mem_cons_of_mem _ one, List.mem_cons_of_mem _ two⟩

/-- Entries of a frame for parameters that each have a value. -/
theorem entries_of {P : String → σ.Ty → Held → Prop} : ∀ l : List (String × σ.Ty), (∀ q ∈ l, ∃ h, P q.1 q.2 h) →
    ∃ es : List (RootEntry σ.toRelSetting), es.map (fun e => (e.name, e.ty)) = l ∧ ∀ e ∈ es, P e.name e.ty e.held
  | [], _ => ⟨[], rfl, fun _ mem => by cases mem⟩
  | q :: l, all => by
    obtain ⟨h, here⟩ := all q List.mem_cons_self
    obtain ⟨es, same, rest⟩ := entries_of l fun q mem => all q (List.mem_cons_of_mem _ mem)
    refine ⟨{ name := q.1, root := .constant "", held := h, ty := q.2 } :: es, ?_, fun e mem => ?_⟩
    · rw [List.map_cons, same]
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact here
      · exact rest e mem

/-- Where each argument's name stands for the row's value, of the kind its
parameter asks, the values passed are the parameters' in the frame of the call's
return. -/
theorem return_args (laws : StateLaws σ) {ps : List (Part σ)} {hs : List Held}
    (values : info.values = ps.filterMap fun p => if p.2.2.2 then none else some (p.1, p.2.2.1))
    (refs : info.refs = ps.filterMap fun p => if p.2.2.2 then some (p.1, p.2.2.1) else none)
    (formed : info.argumentsFormed st = true) (len : hs.length = ps.length)
    (stands : ∀ p h, (p, h) ∈ ps.zip hs → ∃ t, st.tyOf (st.canon p.2.2.1) = some t ∧
      contentIn (evalAll σ v st) (st.canon p.2.2.1) = some h ∧ typedHeld σ h t = true)
    (kinds : ∀ p h, (p, h) ∈ ps.zip hs → h.targets.isSome = p.2.2.2) :
    ∃ params, ReturnArgs σ st info v params ∧ ∀ e ∈ params, (e.name, e.held) ∈ (ps.map (·.1)).zip hs := by
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, named⟩, once⟩, -⟩, -⟩, result⟩, each⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := formed
  have named : info.ctx.params.map (·.1) = info.contract.params := beq_iff_eq.1 named
  have once : info.contract.params.Nodup := of_decide_eq_true once
  have fromValues : ∀ {x y}, info.values.lookup x = some y → ∃ p ∈ ps, p.1 = x ∧ p.2.2.1 = y ∧ p.2.2.2 = false := by
    intro x y found
    have mem := StateProof.mem_of_lookup _ found
    rw [values] at mem
    obtain ⟨p, hp, is⟩ := List.mem_filterMap.1 mem
    cases flag : p.2.2.2 with
    | true =>
      rw [flag] at is
      cases is
    | false =>
      rw [flag] at is
      cases is
      exact ⟨p, hp, rfl, rfl, flag⟩
  have fromRefs : ∀ {x y}, info.refs.lookup x = some y → ∃ p ∈ ps, p.1 = x ∧ p.2.2.1 = y ∧ p.2.2.2 = true := by
    intro x y found
    have mem := StateProof.mem_of_lookup _ found
    rw [refs] at mem
    obtain ⟨p, hp, is⟩ := List.mem_filterMap.1 mem
    cases flag : p.2.2.2 with
    | false =>
      rw [flag] at is
      cases is
    | true =>
      rw [flag] at is
      cases is
      exact ⟨p, hp, rfl, rfl, flag⟩
  have one : ∀ q ∈ info.ctx.params, ∃ h, (typedHeld σ h q.2 = true ∧
      ((∃ x w, info.values.lookup q.1 = some x ∧ h = .owned w ∧
          contentIn (evalAll σ v st) (st.canon x) = some h ∧ st.tyOf (st.canon x) = some q.2) ∨
        ∃ r rty, info.refs.lookup q.1 = some r ∧ contentIn (evalAll σ v st) (st.canon r) = some h ∧
          st.tyOf (st.canon r) = some q.2 ∧ σ.referent q.2 = some rty ∧
          ((∃ p ks, h = .ref p ks) ∨ (∃ b es ks, h = .range b es ks)))) ∧
      (q.1, h) ∈ (ps.map (·.1)).zip hs := by
    rintro ⟨x, ty⟩ mem
    have here : ((if (σ.referent ty).isSome then info.refs else info.values).lookup x).any (fun y =>
      st.readsVal y && (st.tyOf (st.canon y)).any (σ.sameTy ty)) = true := List.all_eq_true.1 each _ mem
    obtain ⟨y, found, here⟩ := (Option.any_eq_true _ _).1 here
    obtain ⟨t, node, same⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 here).2
    obtain rfl := laws.same_ty _ _ same
    cases refers : σ.referent ty with
    | none =>
      rw [refers] at found
      obtain ⟨p, hp, rfl, rfl, flag⟩ := fromValues found
      obtain ⟨h, pair, passed⟩ := partner len hp
      obtain ⟨t', node', content, typed⟩ := stands p h pair
      obtain rfl := Option.some.inj (node.symm.trans node')
      have kind := kinds p h pair
      rw [flag] at kind
      cases h with
      | owned w => exact ⟨_, ⟨typed, .inl ⟨_, w, found, rfl, content, node⟩⟩, passed⟩
      | ref _ _ => cases kind
      | range _ _ _ => cases kind
    | some rty =>
      rw [refers] at found
      obtain ⟨p, hp, rfl, rfl, flag⟩ := fromRefs found
      obtain ⟨h, pair, passed⟩ := partner len hp
      obtain ⟨t', node', content, typed⟩ := stands p h pair
      obtain rfl := Option.some.inj (node.symm.trans node')
      have kind := kinds p h pair
      rw [flag] at kind
      cases h with
      | owned w => cases kind
      | ref q ks => exact ⟨_, ⟨typed, .inr ⟨_, rty, found, content, node, rfl, .inl ⟨q, ks, rfl⟩⟩⟩, passed⟩
      | range b es ks =>
        exact ⟨_, ⟨typed, .inr ⟨_, rty, found, content, node, rfl, .inr ⟨b, es, ks, rfl⟩⟩⟩, passed⟩
  obtain ⟨params, same, all⟩ := entries_of (P := fun x ty h => (typedHeld σ h ty = true ∧
      ((∃ y w, info.values.lookup x = some y ∧ h = .owned w ∧
          contentIn (evalAll σ v st) (st.canon y) = some h ∧ st.tyOf (st.canon y) = some ty) ∨
        ∃ r rty, info.refs.lookup x = some r ∧ contentIn (evalAll σ v st) (st.canon r) = some h ∧
          st.tyOf (st.canon r) = some ty ∧ σ.referent ty = some rty ∧
          ((∃ p ks, h = .ref p ks) ∨ (∃ b es ks, h = .range b es ks)))) ∧
      (x, h) ∈ (ps.map (·.1)).zip hs) info.ctx.params one
  have names : params.map (·.name) = info.contract.params := by
    rw [← named, ← same, List.map_map]
    rfl
  refine ⟨params, ⟨same, ?_, fun e mem => (all e mem).1⟩, fun e mem => (all e mem).2⟩
  rw [names, List.nodup_cons]
  refine ⟨fun mem => ?_, once⟩
  rw [← named] at mem
  obtain ⟨⟨x, ty⟩, mem, is⟩ := List.mem_map.1 mem
  have inKeys : x ∈ info.values.map (·.1) ++ info.refs.map (·.1) := by
    obtain ⟨_, ⟨_, ⟨y, _, found, _⟩ | ⟨y, _, found, _⟩⟩, _⟩ := one _ mem
    · exact List.mem_append_left _ (List.mem_map.2 ⟨_, StateProof.mem_of_lookup _ found, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨_, StateProof.mem_of_lookup _ found, rfl⟩)
  have is : x = info.contract.result := is
  rw [is] at inKeys
  rw [List.contains_iff_mem.2 inKeys] at result
  cases result

end Return

/-! ## The kinds of the values a call passes -/

section Kinds

theorem entry_machine (x : String) : machineName (entryName x) = true := by
  have shape : (entryName x).startsWith "$" = true := by
    show ("$in" ++ x).startsWith "$" = true
    rw [show "$in" = "$" ++ "in" by decide, String.append_assoc, String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  simp [machineName, shape]

theorem entry_once {x y : String} (h : entryName x = entryName y) : x = y :=
  (String.append_right_inj "$in").mp h

/-- A name bound once has one value. -/
theorem value_once {β : Type} : ∀ {l : List (String × β)}, (l.map (·.1)).Nodup → ∀ {x : String} {h h' : β},
    (x, h) ∈ l → (x, h') ∈ l → h = h' := fun once _ _ _ mem mem' =>
  Option.some.inj ((CallReads.lookup_of_mem once mem).symm.trans (CallReads.lookup_of_mem once mem'))

variable {C P Ty : Type} [DecidableEq Ty] [Code C P] {R : SeqRun C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {store : Store} {events : List RowEvent}

/-- A call that binds the arguments `as`, and those of the parameters `refs`
once more at entry, passes a reference to each of these parameters and an owned
value to each other. -/
theorem call_kinds {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    {entry resume : P} {refs : List String} {as : List (String × Held)} {dests : List Place}
    (res : R.result m st f = .ok store events (.call entry (boundArgs refs as) dests resume))
    (names : ∀ b ∈ as, machineName b.1 = false) : ∀ b ∈ as, b.2.targets.isSome = refs.contains b.1 := by
  obtain ⟨callee, cb, body, at_, bound, once, entries⟩ := call_entries reach.1 run res
  obtain ⟨callee', cb', body', at', _, _, only⟩ := ReferenceNames.call_refs reach run res
  have same : callee' = callee := (Prod.mk.inj (Option.some.inj (at'.symm.trans at_))).1
  subst same
  obtain rfl := Option.some.inj (body'.symm.trans body)
  have source : ∀ x : String, x ∈ cb'.params.map (·.1) → machineName x = false := by
    intro x mem
    obtain ⟨_, _, _, _, _, _, _, _, formed, _⟩ := reach.1
    have h := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 formed cb' (List.mem_of_getElem? body))).2 x
      (List.mem_append_left _ (List.mem_append_left _ (by
        rw [List.map_append]
        exact List.mem_append_left _ mem)))
    simpa using h
  rintro ⟨x, h⟩ mem
  have inside : (x, h) ∈ boundArgs refs as := List.mem_append_left _ mem
  have plain := names _ mem
  cases listed : refs.contains x with
  | true =>
    have copy : (entryName x, h) ∈ boundArgs refs as :=
      List.mem_append_right _ (List.mem_map.2 ⟨(x, h), List.mem_filter.2 ⟨mem, listed⟩, rfl⟩)
    have name : entryName x ∈ cb'.boundNames := by
      rw [← bound]
      exact List.mem_map.2 ⟨_, copy, rfl⟩
    rcases List.mem_append.1 name with name | name
    · have no := source _ name
      rw [entry_machine] at no
      cases no
    · obtain ⟨⟨y, t, mode⟩, hy, is⟩ := List.mem_map.1 name
      obtain ⟨hy, ref⟩ := List.mem_filter.1 hy
      obtain rfl := entry_once is
      obtain rfl : mode = .ref := by simpa using ref
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hy
      obtain ⟨a, b, one, _, alike⟩ := entries k _ t hk
      obtain rfl := value_once once inside one
      simp only [Held.sameRef, Bool.and_eq_true, beq_iff_eq] at alike
      show h.targets.isSome = true
      rw [← alike.1.2]
      exact alike.1.1.2
  | false =>
    show h.targets.isSome = false
    cases ref : h.targets.isSome with
    | false => rfl
    | true =>
      rcases only x h inside ref with ⟨t, param⟩ | ⟨⟨y, _⟩, _, is⟩
      · have name : entryName x ∈ (boundArgs refs as).map (·.1) := by
          rw [bound]
          exact List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨param, rfl⟩, rfl⟩)
        obtain ⟨⟨y, w⟩, hy, is⟩ := List.mem_map.1 name
        rcases List.mem_append.1 hy with hy | hy
        · have no := names _ hy
          rw [show (y, w).1 = entryName x from is, entry_machine] at no
          cases no
        · obtain ⟨⟨z, w'⟩, hz, eq⟩ := List.mem_map.1 hy
          have eq : entryName z = y := congrArg Prod.fst eq
          obtain rfl := entry_once (eq.trans is)
          have := (List.mem_filter.1 hz).2
          rw [listed] at this
          cases this
      · rw [show (x, h).1 = entryName y from is, entry_machine] at plain
        cases plain

end Kinds

/-! ## The walk of the arguments -/

section Walk

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop} {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

/-- The arguments of a call, in order: their acts are taken, and after them each
name stands for its argument's value, which the row has at its parameter. -/
theorem arguments_evaluated (given : OperandPremises env start received m prior s f K fn rd q written)
    (atoms : ∀ n, AtomsTo K fn rd q written n) {fuel fuel' : Nat} {as : List (String × Tree)}
    {ps : List (Part (R.setting src))} (made : PartsOf rd fuel' (as.map (·.2)) (ps.map fun p => (p.2.1, p.2.2.1)))
    (typed : ∀ n ∈ as.map (·.2), n.prod = "atom" ∧ (q, written (atomExpr n)) ∈ typedExprs fn)
    (origins : ∀ n ∈ as.map (·.2), RowOrigin R src f fn rd q written n)
    {later : List (Act (R.setting src))} {st : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} {acc : List RowEvent} {k : List (String × Held) → Row Q}
    (edge : K.Edge (ps.flatMap (·.2.1) ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (row : K.Stands (withArgs (R.params src) (R.source src) f.readAct rd.names fuel as k) acc st b)
    (present : OperandsPresent K (R.params src) (R.source src) rd.names fuel (as.map (·.2)) b.store) :
    Evaluated K (withArgs (R.params src) (R.source src) f.readAct rd.names fuel as) k (ps.flatMap (·.2.1))
      (fun st _ v args => ∃ hs, args = (as.map (·.1)).zip hs ∧
        OperandsStand rd st v (as.map (·.2)) (ps.map (·.2.2.1)) hs) (fun _ _ => True) [] acc st b held := by
  have acts : (ps.map fun p => (p.2.1, p.2.2.1)).flatMap (·.1) = ps.flatMap (·.2.1) := by
    rw [List.flatMap_map]
  have names : (ps.map fun p => (p.2.1, p.2.2.1)).map (·.2) = ps.map (·.2.2.1) := by
    rw [List.map_map]
    rfl
  have all := operands_with_borrows given atoms (fuel := fuel) made typed origins (later := later) (st := st) (b := b)
    (held := held) (acc := acc) (k := fun hs : List Held => k ((as.map fun x : String × Tree => x.1).zip hs))
    (by rw [acts]; exact edge) placed row present
  rw [acts, names] at all
  exact all.map (g := fun hs : List Held => (as.map fun x : String × Tree => x.1).zip hs)
    (g' := fun hs : List Held => (as.map fun x : String × Tree => x.1).zip hs) (like' := fun _ _ => True)
    (fun _ _ _ hs stands => ⟨hs, rfl, stands⟩) fun _ _ _ => trivial

end Walk

end Kernel.DescribeProof.Arguments
