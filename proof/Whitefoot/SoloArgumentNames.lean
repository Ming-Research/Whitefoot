module

public import Whitefoot.DescribeProof.Forms.Evaluating
public import Whitefoot.StateProof.Growing
public import Whitefoot.SiteStates

/-! # Names introduced while evaluating operands [STATE-2, OP-17]

An operand walk extends the point's name at every recursive call. A dot
in the original name therefore rules out the quotient binder even for
nested offsets and temporary references. -/

@[expose] public section


namespace Kernel.SoloArgumentNames

open DescribeProof.Formed

variable {σ : StateSetting}

def Marked (x : String) : Prop := '.' ∈ x.toList

theorem Marked.more {x : String} (h : Marked x) (tail : String) : Marked (x ++ tail) := by
  unfold Marked
  rw [String.toList_append]
  exact List.mem_append_left _ h

def named : Act σ → Prop
  | .lit n .. | .own n .. | .read n .. | .readThrough n .. | .measureAt n .. | .measureThrough n ..
  | .lengthOf n .. | .form n _ _ _ none | .refPart n .. | .write _ _ _ n => Marked n
  | .formRange n len .. | .slice n len .. | .entries n len .. => Marked n ∧ Marked len
  | _ => False

def Named (acts : List (Act σ)) : Prop := ∀ a ∈ acts, named a

theorem named_nil : Named ([] : List (Act σ)) := fun _ h => by cases h

theorem named_append {xs ys : List (Act σ)} (h : Named xs) (h' : Named ys) : Named (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem named_cons {a : Act σ} {xs : List (Act σ)} (h : named a) (h' : Named xs) :
    Named (a :: xs) :=
  fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (h' b)

theorem named_one {a : Act σ} (h : named a) : Named [a] := named_cons h named_nil

theorem reading_named (q : PlaceAt) (name : String) (hn : Marked name) :
    Gives (q.reading (σ := σ) name) fun a => named a := by
  unfold PlaceAt.reading
  split
  · exact gives_some hn
  · exact gives_map (gives_any _) fun _ _ => hn

theorem forming_named (q : PlaceAt) (name : String) (hn : Marked name) (ty : σ.Ty) (how : Option (Tree × MeasureRead)) :
    Gives (q.forming (σ := σ) name ty how) fun a => named a := by
  unfold PlaceAt.forming
  split
  · exact gives_some hn
  · exact gives_map (gives_any _) fun _ _ => hn

theorem selecting_named (rd : ActReads σ) (name : String) (hn : Marked name) (m set e : Tree) {as bs : List (Act σ)}
    (p q : PlaceAt) (h : Named as) (h' : Named bs) :
    Gives (selectingActs rd name m set e as p bs q) Named := by
  unfold selectingActs
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_named _ _ (hn.more " map") _ _) fun _ one => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_named _ _ (hn.more " set") _ _) fun _ two => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  exact gives_some (named_append (named_append (named_append h (named_one one))
    (named_append h' (named_one two))) (named_cons (hn.more " count") (named_one ⟨hn, hn.more " length"⟩)))

/-- Names assigned by each walk inherit the position separator. -/
structure Walks (rd : ActReads σ) (fuel : Nat) : Prop where
  atom : ∀ name : String, Marked name → ∀ a, Gives (atomActs rd name fuel a) fun x => Named x.1
  run : ∀ name : String, Marked name → ∀ run e, Gives (runActs rd name fuel run e) fun x => Named x.1
  measure : ∀ name : String, Marked name → ∀ p b how, Gives (measureActs rd name fuel p b how) Named
  place : ∀ name : String, Marked name → ∀ p, Gives (placeActs rd name fuel p) fun x => Named x.1
  steps : ∀ name : String, Marked name → ∀ j ss, Gives (stepsActs rd name fuel j ss) fun x => Named x.1

theorem named_walks (rd : ActReads σ) : ∀ fuel, Walks rd fuel
  | 0 => by
    refine ⟨fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_⟩
    · unfold atomActs; exact gives_none
    · unfold runActs; exact gives_none
    · unfold measureActs; exact gives_none
    · unfold placeActs; exact gives_none
    · unfold stepsActs; exact gives_none
  | fuel + 1 => by
    have ih := named_walks rd fuel
    refine ⟨fun name hn a => ?_, fun name hn run e => ?_, fun name hn p b how => ?_, fun name hn p => ?_, fun name hn j ss => ?_⟩
    · unfold atomActs
      split
      · split
        · exact gives_map (gives_any _) fun _ _ => named_one hn
        · exact gives_none
      · split
        · exact gives_map (ih.run _ hn _ _) fun _ h => h
        · split
          · refine gives_bind (ih.place _ (hn.more " map") _) fun ⟨_, _⟩ h => ?_
            refine gives_bind (ih.place _ (hn.more " set") _) fun ⟨_, _⟩ h' => ?_
            exact gives_bind (selecting_named _ _ hn _ _ _ _ _ h h') fun _ all => gives_some all
          refine gives_bind (ih.place _ hn _) fun ⟨_, _⟩ h => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          dsimp only
          split
          · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
            refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
            exact gives_some (named_append h
              (named_cons (hn.more " extent") (named_one ⟨hn, hn.more " length"⟩)))
          · exact gives_bind (forming_named _ _ hn _ _) fun _ h' => gives_some (named_append h (named_one h'))
      · exact gives_none
      · refine gives_bind (ih.place _ hn _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · split
          · exact gives_some (named_append h (named_cons hn (named_one (hn.more " consumed"))))
          · exact gives_none
        · exact gives_none
      · split
        · exact gives_map (ih.measure _ hn _ _ _) fun _ h => h
        · refine gives_bind (ih.place _ hn _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (reading_named _ name hn) fun _ h' => gives_some (named_append h (named_one h'))
      · exact gives_none
    · unfold runActs
      refine gives_bind (ih.place _ hn _) fun ⟨_, _⟩ ha => ?_
      refine gives_bind (ih.atom _ (hn.more " lower") _) fun ⟨_, _⟩ hl => ?_
      refine gives_bind (ih.atom _ (hn.more " upper") _) fun ⟨_, _⟩ hu => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      have all : ∀ form : List (Act σ), Named form → Named (_ ++ form) := fun _ h' =>
        named_append (named_append (named_append ha hl) hu) h'
      dsimp only
      split
      · exact gives_bind (Q := Named) (gives_some (named_one ⟨hn, hn.more " length"⟩)) fun form h' => gives_some (all form h')
      · split
        · exact gives_bind (Q := Named) (gives_some (named_one ⟨hn, hn.more " length"⟩)) fun form h' => gives_some (all form h')
        · exact gives_bind (Q := Named)
            (gives_map (gives_any _) fun _ _ => named_cons (hn.more " base") (named_one ⟨hn, hn.more " length"⟩)) fun form h' => gives_some (all form h')
      · exact gives_bind (Q := Named) gives_none fun form h' => gives_some (all form h')
    · cases how with
      | elements | entries =>
        unfold measureActs
        split
        · exact gives_map (ih.run _ (hn.more " run") _ _) fun _ h => named_append h (named_one hn)
        · refine gives_bind (ih.place _ hn _) fun ⟨_, _⟩ h => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          exact gives_bind (gives_any _) fun _ _ => gives_some (named_append h (named_one hn))
      | _ =>
        unfold measureActs
        refine gives_bind (gives_any _) fun _ _ => ?_
        refine gives_bind (ih.place _ hn _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · exact gives_some (named_append h (named_one hn))
        · exact gives_bind (gives_any _) fun _ _ => gives_some (named_append h (named_one hn))
    · unfold placeActs
      split
      · refine gives_bind (gives_any _) fun _ _ => ?_
        dsimp only
        split
        · refine gives_bind (gives_any _) fun _ _ => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          refine gives_bind (ih.run _ (hn.more " run") _ _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (ih.steps _ hn _ _) fun ⟨_, _⟩ h' => gives_some (named_append h h')
        · split
          · split
            · exact gives_map (ih.steps _ hn _ _) fun _ h => named_cons (hn.more " reference") h
            · exact gives_map (ih.steps _ hn _ _) fun _ h => h
          · exact gives_some named_nil
      · exact gives_none
    · cases ss with
      | nil => unfold stepsActs; exact gives_some named_nil
      | cons s rest =>
        unfold stepsActs
        split
        · split
          · split
            · exact gives_none
            split
            · rename_i one two
              have offset : Marked s!"{name} offset {j}" :=
                (hn.more " offset ").more (toString j)
              exact gives_some (named_append (ih.atom _ offset _ _ one) (ih.steps _ hn _ _ _ two))
            · exact gives_none
          · split
            · exact gives_none
            · exact gives_none
            · exact gives_map (ih.steps _ hn _ _) fun _ h => h
        · exact gives_none


theorem Marked.ne {x : String} (h : Marked x) : x ≠ "%quotient bound" := by
  intro eq
  subst x
  exact (by decide : '.' ∉ "%quotient bound".toList) h

theorem Marked.measured {x : String} (h : Marked x) (st : State σ) :
    Marked (st.measuredName x) := by
  obtain ⟨tail, eq⟩ := StateProof.unused_begins st ("measured " ++ x) [x]
  unfold Marked State.measuredName
  rw [eq, String.toList_append]
  exact List.mem_append_left _ (List.mem_append_right _ h)

def Free (s : State σ) : Prop := s.has "%quotient bound" = false

namespace Free

open StateProof

variable {s : State σ} {x : String}

theorem same (h : Free s) {t : State σ} (eq : t.nodes = s.nodes) : Free t := by
  unfold Free State.has State.node?
  rw [eq]
  exact h

theorem node (h : Free s) (hx : Marked x) (k : NodeKind) (ty : σ.Ty) :
    Free (s.addNode x k ty) := by
  unfold Free State.has
  rw [addNode_node?_ne s x k ty (Ne.symm hx.ne)]
  exact h

theorem value (h : Free s) (hx : Marked x) (sv : SVal) (ty : σ.Ty) :
    Free (s.addValue x sv ty) := by
  unfold State.addValue
  split
  · exact h
  · exact (h.node hx _ _).same (addTypeFacts_nodes _ _ _ _)

theorem alias (h : Free s) (site y : String) (ty : σ.Ty) :
    Free ((s.alias site y).addTypeFacts site y ty) :=
  h.same ((addTypeFacts_nodes _ _ _ _).trans (alias_nodes _ _ _))

theorem readVer (h : Free s) (hx : Marked x) (ver : String) (path : SPath) :
    Free (s.readVer x ver path) := by
  unfold State.readVer
  dsimp only
  split
  · exact h
  · split
    · exact h.alias _ _ _
    · exact h.value hx _ _

theorem readInto (h : Free s) (hx : Marked x) (root : String) (path : SPath) :
    Free (s.readInto x root path) := by
  unfold State.readInto
  repeat' split
  all_goals first | exact h | exact h.readVer hx _ _ | exact h.value hx _ _

theorem place (h : Free s) (hx : Marked x) (root : String) (path : SPath) :
    Free (s.readPlace x root path) := by
  unfold State.readPlace
  repeat' split
  all_goals first | exact h | exact h.readInto hx _ _ | exact h.value hx _ _

theorem through (h : Free s) (hx : Marked x) (ref : String) (path : SPath) :
    Free (s.readThrough x ref path) := by
  unfold State.readThrough
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first | exact h | exact h.readVer hx _ _ | exact h.alias _ _ _ | exact h.value hx _ _

theorem measured (h : Free s) (hx : Marked x) (root : String) (path : SPath) (m : String) :
    Free (s.readMeasured x root path m) := by
  unfold State.readMeasured
  split
  · exact h.place hx _ _
  · split
    · exact h
    · split
      · exact h
      · dsimp only
        split
        · exact h.same (alias_nodes _ _ _)
        · exact h.node hx _ _

theorem measuredThrough (h : Free s) (hx : Marked x) (ref : String) (path : SPath) (m : String) :
    Free (s.readMeasuredThrough x ref path m) := by
  unfold State.readMeasuredThrough
  split
  · exact h.through hx _ _
  · split
    · exact h
    · split
      · exact h.same (alias_nodes _ _ _)
      · exact h.node hx _ _

theorem addSame (h : Free s) (hx : Marked x) (sv : SVal) (ty : σ.Ty) :
    Free (s.addSame x sv ty) := by
  unfold State.addSame
  split
  · exact h.alias _ _ _
  · exact h.value hx _ _

theorem measure (h : Free s) (hx : Marked x) (y m : String) :
    Free (s.measureOf x y m) := by
  unfold State.measureOf
  dsimp only
  split
  · apply (h.addSame hx (.measure (s.canon y) m) (σ.int 64 false)).same
    refine foldl_preserves State.nodes ?_ _ _
    rintro st ⟨_, _⟩
    exact addFact_nodes _ _ _ _ _
  · exact h

theorem range (h : Free s) (hx : Marked x) {len : String} (hl : Marked len)
    (ts : List RefTarget) (ty : σ.Ty) (extent : Term) :
    Free (((s.addValue x (.ref ts) ty).addValue len (.extent x) (σ.int 64 false)).addFact
      s!"{x}:formation" [] (.rel (.cmp .eq (.name len) extent)) .formation) :=
  ((h.value hx (.ref ts) ty).value hl (.extent x) (σ.int 64 false)).same (addFact_nodes _ _ _ _ _)

theorem setRoot (h : Free s) (root ver : String) : Free (s.setRoot root ver) := h

theorem write (h : Free s) (hx : Marked x) (root : String) (path : SPath) (w : WriteKind) :
    Free (s.write root path w x) := by
  unfold State.write
  split
  · split
    · exact (h.node hx _ _).setRoot root x
    · exact h
  · exact h

end Free

theorem step {src : Source} (s : SiteState src) (h : Free s)
    (a : Act (siteStateSetting src)) (ok : named a) : Free (siteAct s a) := by
  cases a with
  | lit => exact h.value ok _ _
  | own => exact h.value ok _ _
  | read => exact h.place ok _ _
  | readThrough => exact h.through ok _ _
  | measureAt n root path m =>
    have hn : Marked n := ok
    exact (h.measured (hn.measured s) root path m).measure hn _ _
  | measureThrough n ref path m =>
    have hn : Marked n := ok
    exact (h.measuredThrough (hn.measured s) ref path m).measure hn _ _
  | lengthOf => exact h.addSame ok _ _
  | form n root path ty extent =>
    cases extent with
    | some => cases ok
    | none =>
      change Free (s.formRef n root path ty none)
      unfold State.formRef
      cases s.rootVer root with
      | some => exact h.value ok _ _
      | none => exact h
  | formRange n len root path ty sel e =>
    change Marked n ∧ Marked len at ok
    change Free (s.formRange n len root path ty sel (s.canonTerm e))
    unfold State.formRange
    cases s.rootVer root with
    | none => exact h
    | some => exact h.range ok.1 ok.2 _ _ _
  | refPart => exact h.value ok _ _
  | slice n len _ _ _ _ _ _ =>
    change Marked n ∧ Marked len at ok
    exact h.range ok.1 ok.2 _ _ _
  | entries n len _ _ _ _ =>
    change Marked n ∧ Marked len at ok
    exact h.range ok.1 ok.2 _ _ _
  | write => exact h.write ok _ _ _
  | _ => cases ok

theorem preserve {src : Source} (s : SiteState src) (h : Free s)
    {acts : List (Act (siteStateSetting src))} (ok : Named acts) : Free (siteActs s acts) := by
  induction acts generalizing s with
  | nil => exact h
  | cons a rest ih =>
    exact ih (siteAct s a) (step s h a (ok a List.mem_cons_self))
      (fun b mem => ok b (List.mem_cons_of_mem _ mem))

end Kernel.SoloArgumentNames
