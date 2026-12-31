module

public import Whitefoot.DescribeProof.Expressions.ExchangeAtomWords
public import Whitefoot.DescribeProof.Expressions.Borrows
public import Whitefoot.DescriptorShape

/-!
# From a borrowed exchange operand to its actual place walk [OP-11]

A key-set borrow produces a range. Only exclude that last step.
An earlier selection can still supply the reference being indexed.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof

variable {σ : StateSetting} {rd : ActReads σ} {name : String} {p step : Tree}

private theorem exchange_step_key {o c : Tok} {ak : List Tree}
    (shape : step.kids = [.leaf o, .node "atom" ak, .leaf c]) :
    ∀ {steps : List Tree} {fuel j : Nat} {acts : List (Act σ)} {path : SPath},
      stepsActs rd name fuel j steps = some (acts, path) → step ∈ steps → rd.key step = none
  | [], _, _, _, _, _, mem => by cases mem
  | _ :: _, 0, _, _, _, found, _ => by rw [stepsActs] at found; cases found
  | _ :: _, _ + 1, _, _, _, found, mem => by
    rcases steps_cons found with ⟨_, _, _, _, _, _, _, _, _, _, key, _, tail, _⟩ |
      ⟨s, _, wild, plain, tail, _⟩
    · rcases List.mem_cons.1 mem with eq | later
      · rw [eq]; exact key
      · exact exchange_step_key shape tail later
    · rcases List.mem_cons.1 mem with eq | later
      · rw [← eq] at wild
        rcases wild_shape wild plain with ⟨_, _, kids, _⟩ | ⟨_, _, _, _, kids, _⟩ <;>
          rw [shape] at kids <;> cases kids
      · exact exchange_step_key shape tail later

theorem exchange_no_set_borrow {fuel : Nat} {as : List (Act σ)} {at_ : PlaceAt}
    (made : placeActs rd name fuel p = some (as, at_)) : entriesBorrow? rd.key p = none := by
  cases chosen : entriesBorrow? rd.key p with
  | none => rfl
  | some pair =>
    obtain ⟨s, o, ak, c, last, shape, key⟩ := entriesBorrow?_last chosen
    cases fuel with
    | zero => rw [placeActs] at made; cases made
    | succ fuel =>
      obtain ⟨x, _, path, kids, _, ways⟩ := place_cases made
      rw [kids] at last
      have mem : s ∈ path := by
        rcases List.mem_cons.1 (List.mem_of_getLast? last) with eq | later
        · rw [eq] at shape; cases shape
        · exact later
      rcases ways with ⟨_, steps, _⟩ | ⟨_, _, _, _, rfl, first, steps, _⟩ |
        ⟨above, head, rest, _, _, _, _, rfl, _, range, _, _, steps, _⟩
      · rw [exchange_step_key shape steps mem] at key; cases key
      · rcases List.mem_cons.1 mem with eq | later
        · rw [eq, first] at shape; cases shape
        · rw [exchange_step_key shape steps later] at key; cases key
      · change ((Tree.node "pbase" [.leaf x] :: above) ++ head :: rest).getLast? = some s at last
        rw [List.getLast?_append] at last
        cases rest with
        | nil =>
          have eq : some head = some s := last
          cases eq
          rw [shape] at range
          simp [hasNode, Tree.prod] at range
        | cons y ys =>
          rw [List.getLast?_cons_cons] at last
          cases here : (y :: ys).getLast? with
          | none => simp at here
          | some z =>
            rw [here] at last
            have eq : some z = some s := last
            cases eq
            rw [exchange_step_key shape steps (List.mem_of_getLast? here)] at key
            cases key

namespace ExchangeWords

private theorem field_tail {o f : Tok} {ss : List Tree} {fl i : Nat}
    {as : List (Act σ)} {path : SPath} (kids : step.kids = [.leaf o,.leaf f])
    (made : stepsActs rd name fl i (step :: ss) = some (as,path)) :
    ∃ n j tail, stepsActs rd name n j ss = some (as,tail) := by
  cases fl with
  | zero => rw [stepsActs] at made; cases made
  | succ fl =>
    rcases steps_cons made with ⟨_,_,_,_,_,_,_,eq,_⟩ | ⟨_,_,_,_,tail,_⟩
    · rw [kids] at eq; cases eq
    · exact ⟨_,_,_,tail⟩

private theorem last_offset {o c : Tok} {ak : List Tree} {fl i : Nat}
    {as : List (Act σ)} {path : SPath} (kids : step.kids = [.leaf o,.node "atom" ak,.leaf c])
    (made : stepsActs rd name fl i [step] = some (as,path)) :
    ∃ n x y, atomActs rd x n (.node "atom" ak) = some (as,y) := by
  cases fl with
  | zero => rw [stepsActs] at made; cases made
  | succ fl =>
    rcases steps_cons made with ⟨_,_,_,_,_,_,_,eq,_,_,_,one,two,rfl,_⟩ | ⟨_,_,wild,other,_⟩
    · rw [kids] at eq
      cases eq
      cases fl <;> rw [stepsActs] at two <;> cases two
      rw [List.append_nil]
      exact ⟨_,_,_,one⟩
    · rcases wild_shape wild other with ⟨_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩ <;> rw [kids] at eq <;> cases eq

private theorem descriptor_parts {cells : Tree → Option SelectorCells} {d : DescriptorBorrow}
    (desc : descriptorBorrow? cells p = some d) :
    ∃ suffix, p.kids = d.base.kids ++ suffix ∧
      (∀ step ∈ suffix, hasNode step.kids "range_tail" = false ∧ ∀ t, step.kids ≠ [.leaf t]) ∧
      ∀ fl i as path, stepsActs rd name fl i suffix = some (as,path) →
        (d.index = none ∧ as = []) ∨
        ∃ a n x y, d.index = some a ∧ atomActs rd x n a = some (as,y) := by
  obtain ⟨s,last,shape⟩ := descriptor_shape desc
  obtain ⟨front,eq⟩ := List.getLast?_eq_some_iff.1 last
  rcases shape with ⟨o,f,kids,index,base⟩ | ⟨o,a,c,kids,index,base | ⟨u,dot,f,prev,field,base⟩⟩
  · refine ⟨[s], by rw [base,eq]; simp [Tree.kids], by simp [kids,hasNode,Tree.prod], ?_⟩
    intro fl i as path made
    obtain ⟨n,_,_,tail⟩ := field_tail kids made
    cases n <;> rw [stepsActs] at tail <;> cases tail
    exact .inl ⟨index,rfl⟩
  · refine ⟨[s], by rw [base,eq]; simp [Tree.kids], by simp [kids,hasNode,Tree.prod], ?_⟩
    intro fl i as path made
    obtain ⟨_,_,_,atom⟩ := last_offset kids made
    exact .inr ⟨_,_,_,_,index,atom⟩
  · rw [eq,List.dropLast_concat] at prev
    obtain ⟨xs,rfl⟩ := List.getLast?_eq_some_iff.1 prev
    refine ⟨[u,s], by rw [base,eq]; simp [Tree.kids], ?_, ?_⟩
    · intro t mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl <;> simp [field,kids,hasNode,Tree.prod]
    · intro fl i as path made
      obtain ⟨_,_,_,tail⟩ := field_tail field made
      obtain ⟨_,_,_,atom⟩ := last_offset kids tail
      exact .inr ⟨_,_,_,_,index,atom⟩

private theorem descriptor_end {Q : Type} {d : DescriptorBorrow} {q : KeyedPlace}
    {r : StrandReach} {s t : Store} {acc es : List RowEvent} {idx : Held}
    (ok : execRow r (withDescriptor d q idx (fun _ => .finish (.ret []))) s acc =
      .ok t es (Control.ret (P := Q) [])) :
    s = t ∧ ∃ z, idx = .owned (.int 64 false z) := by
  unfold withDescriptor at ok
  split at ok
  · cases ok
  · rename_i i word
    obtain ⟨_,_,next⟩ := read_ran ok
    split at next
    · cases next
    · obtain ⟨_,_,last⟩ := run_ran next
      rw [execRow] at last
      cases last
      refine ⟨rfl,?_⟩
      unfold selectorWord at word
      split at word
      · exact ⟨_,rfl⟩
      · cases word

/-- A descriptor evaluates its base and optional index separately.
The following descriptor and ring reads do not consume another binding. -/
theorem descriptor_words {R : Reader} {program : SourceProgram} {rd : ActReads (R.setting program)}
    {Q : Type} {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
    {fuel depth : Nat} {as : List (Act (R.setting program))} {at_ : PlaceAt}
    {s t : Store} {es : List RowEvent} {d : DescriptorBorrow}
    (keys : rd.key = prm.key src) (measures : rd.measure = measured? prm src) (plain : r.redirect = [])
    (desc : descriptorBorrow? (prm.storage src) p = some d)
    (made : placeActs rd name depth p = some (as, at_))
    (ok : execRow r (descriptorRow prm src act rd.names fuel d (fun _ => .finish (.ret []))) s [] =
      .ok t es (Control.ret (P := Q) [])) : ExchangeWords act s t as := by
  obtain ⟨suffix,cut,quiet,last⟩ := descriptor_parts (rd := rd) (name := name) desc
  unfold descriptorRow descriptorInputs at ok
  cases fuel with
  | zero => rw [withPlace_zero,execRow] at ok; cases ok
  | succ fuel =>
    obtain ⟨as,bs,path,f,i,rfl,tail,u,q,acc,first,next⟩ :=
      place_prefix keys (fun m _ => atoms keys measures plain m) (Nat.le_refl fuel) made cut quiet ok
    dsimp only at next
    rcases last f i bs path tail with ⟨index,rfl⟩ | ⟨a,n,x,y,index,atom⟩
    · rw [index] at next
      obtain ⟨rfl,_⟩ := descriptor_end (d := d) (q := q) (idx := .owned (.int 64 false 0)) next
      simpa using first
    · rw [index] at next
      obtain ⟨v,events,h,walk,done⟩ := atom_ran (rd := rd) next
      obtain ⟨rfl,demand⟩ := descriptor_end (d := d) (q := q) (idx := h) done
      exact first.append (atoms keys measures plain _ _ _ _ _ _ atom _ _ _ _ walk demand)

end ExchangeWords

theorem exchange_borrow_words {R : Reader} {program : SourceProgram} {rd : ActReads (R.setting program)}
    {Q : Type} {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
    {a o : Tree} {fuel depth : Nat} {as : List (Act (R.setting program))} {at_ : PlaceAt}
    {s t : Store} {es : List RowEvent} {h : Held}
    (keys : rd.key = prm.key src) (measures : rd.measure = measured? prm src) (plain : r.redirect = [])
    (kids : a.kids = [.node "borrow_expr" [o, p]]) (single : runBorrow? p = none)
    (measure : ∀ b, measured? prm src p ≠ some (b, .entries))
    (made : placeActs rd name depth p = some (as, at_))
    (walk : Walks (Q := Q) r s (withAtom prm src act rd.names fuel a) (.gives t es h)) :
    ExchangeWords act s t as := by
  have one := exchange_no_set_borrow made
  rw [keys] at one
  have ok : execRow r (withAtom prm src act rd.names fuel a (fun _ => .finish (.ret []))) s [] =
      .ok t es (Control.ret (P := Q) []) := walk (fun _ => .finish (.ret [])) []
  cases fuel with
  | zero => rw [withAtom, execRow] at ok; cases ok
  | succ fuel =>
    cases desc : descriptorBorrow? (prm.storage src) p with
    | some d =>
      rw [withAtom_descriptor kids single one desc measure] at ok
      exact ExchangeWords.descriptor_words keys measures plain desc made ok
    | none =>
      rw [withAtom_borrow kids single one desc measure] at ok
      cases fuel with
      | zero => rw [withPlace_zero, execRow] at ok; cases ok
      | succ fuel =>
        obtain ⟨_, _, _, words, last⟩ := ExchangeWords.place_ran keys
          (fun m _ => ExchangeWords.atoms keys measures plain m) (Nat.le_refl fuel) made ok
        rw [execRow] at last
        cases last
        exact words

/-- Recover the moves of either operand from its own completed atom
walk. A bare name reads the binding once. Only a borrow can consume
bindings while locating the referent. -/
theorem exchange_operand_words {R : Reader} {program : SourceProgram} {rd : ActReads (R.setting program)}
    {Q : Type} {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
    {a : Tree} {fuel depth : Nat} {as : List (Act (R.setting program))} {at_ : PlaceAt}
    {s t : Store} {es : List RowEvent} {h : Held}
    (keys : rd.key = prm.key src) (measures : rd.measure = measured? prm src) (plain : r.redirect = [])
    (atom : a.prod = "atom") (refers : referredPlace? a = some p)
    (ordinary : runBorrow? p = none ∧ ∀ o, a = .node "atom" [.node "borrow_expr" [o, p]] →
      measured? prm src p = none)
    (made : placeActs rd name depth p = some (as, at_))
    (walk : Walks (Q := Q) r s (withAtom prm src act rd.names fuel a) (.gives t es h)) :
    ExchangeWords act s t as := by
  obtain ⟨ks, rfl⟩ := RootTypes.node_of atom (by decide)
  unfold referredPlace? at refers
  split at refers
  · next o target shape =>
    have shape : ks = [.node "borrow_expr" [o, target]] := shape
    subst ks
    cases refers
    exact exchange_borrow_words (o := o) keys measures plain rfl ordinary.1
      (fun b eq => by rw [ordinary.2 o rfl] at eq; cases eq) made walk
  · next base shape =>
    have shape : ks = [.node "place" [base]] := shape
    subst ks
    cases refers
    cases depth with
    | zero => rw [placeActs] at made; cases made
    | succ depth =>
      obtain ⟨x, root, _, kids, scope, _⟩ := place_cases made
      have first : base = .node "pbase" [.leaf x] := (List.cons.inj kids).1
      subst base
      have acts : as = [.read (name ++ " reference") root []] := by
        cases depth <;> simp [placeActs, stepsActs, Tree.kids, scope, isReferentStep,
          wordLeaf, hasNode, Tree.prod] at made
        exact made.1.symm
      subst as
      have ok : execRow r (withAtom prm src act rd.names fuel
          (.node "atom" [.node "place" [.node "pbase" [.leaf x]]]) (fun _ => .finish (.ret [])))
          s [] = .ok t es (Control.ret (P := Q) []) := walk (fun _ => .finish (.ret [])) []
      cases fuel with
      | zero => rw [withAtom, execRow] at ok; cases ok
      | succ fuel =>
        rw [withAtom_place (ps := [.node "pbase" [.leaf x]]) rfl rfl] at ok
        rcases withPlace_bound (prm := prm) (source := src) (act := act) (pr := "place")
            (Q := Q) scope fuel with stop | go
        · rw [stop] at ok; cases ok
        · rw [go] at ok
          obtain ⟨_, _, done⟩ := read_ran ok
          cases done
          exact ⟨Emptied.refl _, fun _ _ mem => (by simp at mem), fun _ _ at_ _ => at_⟩
  · cases refers

end Kernel.DescribeProof
