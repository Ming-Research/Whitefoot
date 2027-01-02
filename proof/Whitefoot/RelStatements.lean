module

public import Whitefoot.Contract

/-!
# The statements of part L7

The sentences of chapter 10 that state a consequence rather than a
definition, each a closed `Prop` that quantifies over every setting of what
other chapters give (`RelSetting`) and every derivation (`Derivation`), so
that the parts that define them later make each an instance. `lake exe theorems`
says which are proved.
-/

@[expose] public section


namespace Kernel

/-- REL-2, last bullet: a relation evaluates nothing. Its truth value in a
frame is fixed by the values and cursors of the reads it forms and by the
roots' types, so two frames that agree on those agree on it. -/
def ReadsDetermineMeaning : Prop :=
  ∀ (σ : RelSetting) (f g : RelFrame σ) (r : Rel),
    (∀ t ∈ r.reads,
      evalVal σ f t = evalVal σ g t ∧ readAt σ f false t = readAt σ g false t ∧
        readAt σ f true t = readAt σ g true t) →
    (∀ x, f.tyOf x = g.tyOf x) →
    evalRel σ f r = evalRel σ g r

/-- REL-4 against the machine: in a frame whose two stores hold only roots
that exist, a binding only while its activation does [EXEC-2], a read that reaches a place of a store and is defined there
names a place that exists and holds a value in the store its version selects,
the store at the function's entry or at the point, so the machine reads it
with no stuck step [EXEC-5]. -/
def DefinedReadIsMachineRead : Prop :=
  ∀ (σ : RelSetting) (f : RelFrame σ) (atEntry : Bool) (t : Term) (s : Store) (p : Place)
    (ty : σ.Ty) (e : Bool),
    (∀ r, (f.entry.root? r).isSome = true → f.entry.rootExists r = true) →
    (∀ r, (f.now.root? r).isSome = true → f.now.rootExists r = true) →
    readAt σ f atEntry t = some (.place s p, ty, e) → (Cursor.place s p).value?.isSome = true →
    (s = f.entry ∨ s = f.now) ∧ s.placeExists p = true ∧ s.holds p = true

/-- No integer value has a measure in the setting, as TYPE-12 gives measures
only to types with parts. A relation reads an integer as its mathematical
value whatever its width and signedness [REL-2], so a root that holds an
integer and a read that gives the same integer agree on every read of a
relation only where no measure tells their widths apart. -/
def RelSetting.IntsHaveNoMeasure (σ : RelSetting) : Prop :=
  ∀ ty m b s z, σ.measure ty m (.int b s z) = none

/-- No integer type has parts in the setting: no field, payload field,
variants, referent, element or measure, as TYPE-12 gives parts only to types
with them. A range clause's bound variable is an integer [REL-3], so formation
then admits no read with a step from it and no variant atom of it. -/
def RelSetting.IntsHaveNoParts (σ : RelSetting) : Prop :=
  ∀ b s, (∀ fl, σ.field (σ.int b s) fl = none) ∧ (∀ v fl, σ.payloadField (σ.int b s) v fl = none) ∧
    σ.variants (σ.int b s) = none ∧ σ.referent (σ.int b s) = none ∧ σ.element (σ.int b s) = none ∧
    ∀ m, σ.hasMeasure (σ.int b s) m = false

/-- REL-3, an instance's substitution: binding a root to the value a read
gives gives a relation the meaning of the relation with that read in place of
the root, for a relation with no entry former and a root that is no bound
variable, in a setting in which no integer value has a measure. -/
def InstanceIsSubstitution : Prop :=
  ∀ (σ : RelSetting) (f : RelFrame σ) (r : Rel) (u : Term) (e : RootEntry σ) (v : Owned),
    σ.IntsHaveNoMeasure → u.isRead = true → e.held = .owned v →
    evalVal σ f u = some (Val.ofOwned v) → typeOf σ f.tyOf u = some e.ty →
    (∀ t ∈ r.reads, t.hasEntry = false) → List.lookup e.name f.bound = none →
    evalRel σ { f with roots := e :: f.roots } r = evalRel σ f (r.substMany [(e.name, u)])

/-- REL-2, first bullet: a constant expression folds to the mathematical
integer it denotes, exactly and with no bound, wherever no root or bound
variable takes a constant's name and the frame's stores hold the named
consts the setting folds. -/
def ConstantsFoldExactly : Prop :=
  ∀ (σ : RelSetting) (f : RelFrame σ) (t : Term) (z : Int),
    (∀ x, (σ.constant x).isSome = true → List.lookup x f.bound = none ∧ f.lookup x = none) →
    ConstantsInStore σ f →
    t.foldConst σ = some z → evalInt σ f t = some z

/-- MSR-3, second bullet: the steps inside the entry former apply before
those after it, so `entry(buf^.len)` and `entry(buf)^.len` are one read. -/
def EntryFormerOneRead : Prop :=
  ∀ (σ : RelSetting) (f : RelFrame σ) (p m : String),
    evalVal σ f (.entry (.measure (.deref (.name p)) m)) =
      evalVal σ f (.measure (.deref (.entry (.name p))) m)

/-- REL-1 and REL-4: deciding a range clause over its finite ranges gives
its meaning, so the decided form the fixtures run is the clause's
meaning. -/
def RangeDecided : Prop :=
  ∀ (σ : RelSetting) (f : RelFrame σ) (c : RangeClause), decideRange σ f c = true ↔ holdsRange σ f c

/-- What a postcondition, as a clause over the result binder `result` with
the variant its route selects (`Ensures.atResult`), says of an exit's frame:
an unrouted one holds; a routed one holds where the result holds its
variant. -/
def ExitHolds (σ : RelSetting) (f : RelFrame σ) (result : String) : Stated × Option String → Prop
  | (s, none) => Holds σ f s
  | (s, some v) => evalRel σ f (.isV (.name result) false v) = some true → Holds σ f s

/-- What the state before a binding's call assumes of a frame: its roots are
the formal's parameters, each holding a value of its type, which `typed` says,
and the formal's requirements hold with the type invariants `carried` its
parameters carry. -/
structure EntersBinding (σ : RelSetting) (typed : RootEntry σ → Prop) (params : List (String × σ.Ty))
    (formal : Contract) (carried : List Stated) (f : RelFrame σ) : Prop where
  roots : f.roots.map (fun e => (e.name, e.ty)) = params
  typed : ∀ e ∈ f.roots, typed e
  required : ∀ r ∈ formal.requires, Holds σ f r
  carried : ∀ r ∈ carried, Holds σ f r

/-- What a call of the actual entered at the frame `g` gives at its exit
`f`, both named by the formal's parameters and result binder: the entry
version is the store before the call, each of the actual's postconditions
holds where its route selects it, so do the type invariants `granted` that REL-3
gives the call, and each read of `unwritten`, which the actual's own row
writes nothing overlapping, has the contents it had. -/
structure LeavesBinding (σ : RelSetting) (formal actual : Contract) (granted : List Stated) (unwritten : List Term)
    (g f : RelFrame σ) : Prop where
  entry : f.entry = g.now
  promised : ∀ e ∈ actual.ensures, ExitHolds σ f formal.result
    ((e.atResult actual.result).1.substMany
        ((actual.result, Term.name formal.result) :: actual.params.zip (formal.params.map Term.name)),
      (e.atResult actual.result).2)
  granted : ∀ s ∈ granted, Holds σ f s
  kept : ∀ t ∈ unwritten, evalRel σ f (.unchanged t) = some true

/-- REL-6, third bullet: a binding is judged as one call. Where a sound
derivation derives what the call owes in a state that assumes no more than
the formal's entry, and what the formal owes at the exit in a state that
assumes no more than that entry before the call, what the call gives, and the
variant the postcondition's route selects, then every call through the formal
that meets its requirements and its parameters' type invariants meets the
actual's, and at every exit such a call has, each of the formal's
postconditions holds where its route selects it, with its reads defined, and
each type invariant it promises holds. `needed` are the type invariants of the
actual's parameters, `promised` those of the formal's results and written
referents. -/
def FormalBindingRefines : Prop :=
  ∀ (σ : RelSetting) (D : Derivation σ) (before : D.State) (after : Option String → D.State)
    (typed : RootEntry σ → Prop) (params : List (String × σ.Ty)) (formal actual : Contract)
    (carried needed granted promised : List Stated) (unwritten : List Term),
    DerivationSound σ D →
    (∀ o ∈ (bindingOwed formal actual needed promised).1, D.derives before o = true) →
    (∀ p ∈ (bindingOwed formal actual needed promised).2, ∀ o ∈ p.2, D.derives (after p.1) o = true) →
    (∀ g, EntersBinding σ typed params formal carried g → D.models before g) →
    (∀ v g f, EntersBinding σ typed params formal carried g → LeavesBinding σ formal actual granted unwritten g f →
      (∀ w, v = some w → evalRel σ f (.isV (.name formal.result) false w) = some true) →
      D.models (after v) f) →
    ∀ g, EntersBinding σ typed params formal carried g →
      (∀ r ∈ actual.requires ++ needed,
        Holds σ g (r.substMany (actual.params.zip (formal.params.map Term.name)))) ∧
        ∀ f, LeavesBinding σ formal actual granted unwritten g f →
          (∀ e ∈ formal.ensures,
            (∀ w, (e.atResult formal.result).2 = some w →
              evalRel σ f (.isV (.name formal.result) false w) = some true) →
            Holds σ f (e.atResult formal.result).1 ∧
              ∀ r ∈ (e.atResult formal.result).1.owedSelections, definedFrom σ r.term f r.binders) ∧
          ∀ s ∈ promised, Holds σ f s

/-- How a callee's entry frame takes its parameters from a call: each
argument is a read of the caller or an integer literal, a parameter passed by value holds the
value the argument gives, a reference parameter the place or ordered range the caller's
reference names, with the same validity; the callee's stores are the
caller's at the call, it has no other root, neither frame has a bound
variable, and no root takes a constant's name. -/
def ArgsBind (σ : RelSetting) (caller callee : RelFrame σ) (params : List String) (args : List Term) :
    Prop :=
  params.length = args.length ∧ callee.bound = [] ∧ caller.bound = [] ∧ callee.now = caller.now ∧
    callee.entry = caller.now ∧
    (∀ x, (callee.lookup x).isSome = true → x ∈ params) ∧
    (∀ x, (σ.constant x).isSome = true → callee.lookup x = none ∧ caller.lookup x = none) ∧
    ∀ x u, (x, u) ∈ params.zip args → u.isOperand = true ∧
      ∃ e, callee.lookup x = some e ∧ typeOf σ caller.tyOf u = some e.ty ∧
        ((∃ v, e.held = .owned v ∧ evalVal σ caller u = some (Val.ofOwned v)) ∨
          ∃ hd y r, u = .name y ∧ caller.lookup y = some r ∧ r.held = hd ∧ e.held = hd ∧
            ((∃ p ks, hd = Held.ref p ks) ∨ (∃ b es ks, hd = Held.range b es ks)) ∧
            σ.refValid caller.history r.root = σ.refValid callee.history e.root)

/-- REL-6 with STATE-1: when a sound derivation derives every obligation a
point owes, each clause owed there holds at every arrival the state
describes, with its owed reads defined; and when it derives every obligation
a call owes in the caller's state, each requirement of the callee, formed at
the requirement place over the callee's parameters [REL-5], holds in the
callee's entry frame, in a setting in which no integer value has a
measure. This is part L7's share of SAFE-2. -/
def OwedInstancesHold : Prop :=
  (∀ (σ : RelSetting) (D : Derivation σ) (st : D.State) (k : PlaceKind) (clauses : List Stated)
      (f : RelFrame σ),
    DerivationSound σ D → (∀ o ∈ owedFrom k 0 clauses, D.derives st o = true) → D.models st f →
    ∀ s ∈ clauses, Holds σ f s ∧ ∀ r ∈ s.owedSelections, definedFrom σ r.term f r.binders) ∧
  ∀ (σ : RelSetting) (D : Derivation σ) (st : D.State) (c : Contract) (args : List Term)
    (caller callee : RelFrame σ) (ctx : PlaceCtx σ),
    σ.IntsHaveNoMeasure → ctx.params.map (·.1) = c.params → (∀ s ∈ c.requires, statedFailure σ ctx .requirement s = none) →
    DerivationSound σ D → (∀ o ∈ owedAtCall c args, D.derives st o = true) →
    D.models st caller → ArgsBind σ caller callee c.params args →
    ∀ s ∈ c.requires, Holds σ callee s

/-- REL-6, second bullet: a routed postcondition is owed only at an exit
whose returned value may hold its variant. -/
def RoutedOwedOnlyOnVariant : Prop :=
  ∀ (c : Contract) (ex : ExitInfo) (variantOf : Route → Option Nat) (i n : Nat) (s : Stated),
    Obligation.routed i n s ∈ owedAtExit c ex false variantOf → ex.selects (some n) = true

end Kernel
