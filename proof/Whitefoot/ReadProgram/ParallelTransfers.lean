module

public import Whitefoot.StateTypesProof
public import Whitefoot.SiteStates

/-! Static information at each action of a transfer. The two state settings
have the same type language. Their states, proofs and derived intervals can
differ, even at a common operation. -/

@[expose] public section


namespace Kernel.ReadProgram

/-- Keep one place in the list per action, including those that have no
operation to judge. Extent proofs are read in the local state. -/
inductive Action where
  | literal (name : String) (value : Owned) (ty : MT)
  | read (name root : String) (path : SPath) (through : Bool)
  | row (name op : String) (args : List String) (ty : MT)
  | construct (name : String) (tag : Nat) (fields : List (SStep × String)) (ty : MT)
  | measure (name root : String) (path : SPath) (m : String) (through : Bool)
  | length (name ref : String)
  | constant (name c : String)
  | own (name : String) (ty : MT)
  | form (name root : String) (path : SPath) (ty : MT)
  | range (name len root : String) (path : SPath) (ty : MT) (selection : Capture)
  | part (name ref : String) (path : SPath) (ty : MT)
  | slice (name len ref : String) (mode : RangeMode) (lo hi : String) (ty : MT)
  | entries (name len map keys : String) (ty : MT)
  | declare (x root v ver : String)
  | write (root : String) (path : SPath) (w : WriteKind) (ver : String) (through : Bool)
  | branch (c : String) (truth : Bool) (site : String)
  | arm (s : String) (k : Nat) (site : String)
  | atomic (root ver : String) (ty : MT) (site : String)
  | binder (x upper : String) (inside : Bool) (site : String)
  | leave (root : String)
  deriving DecidableEq

variable {σ : StateSetting}

def action (ty : σ.Ty → MT) : Act σ → Action
  | .lit n v t => .literal n v (ty t)
  | .read n r p => .read n r p false
  | .readThrough n r p => .read n r p true
  | .row n op args t => .row n op args (ty t)
  | .construct n tag fs t => .construct n tag fs (ty t)
  | .measureAt n r p m => .measure n r p m false
  | .measureThrough n r p m => .measure n r p m true
  | .lengthOf n r => .length n r
  | .constant n c => .constant n c
  | .own n t => .own n (ty t)
  | .form n r p t _ => .form n r p (ty t)
  | .formRange n l r p t sel _ => .range n l r p (ty t) sel
  | .refPart n r p t => .part n r p (ty t)
  | .slice n l r m a b t _ => .slice n l r m a b (ty t)
  | .entries n l r k t _ => .entries n l r k (ty t)
  | .declare x r v ver => .declare x r v ver
  | .write r p w v => .write r p w v false
  | .through r p w v => .write r p w v true
  | .branch x b s => .branch x b s
  | .arm x _ k s => .arm x k s
  | .atomic r v t s => .atomic r v (ty t) s
  | .binder x u b s => .binder x u b s
  | .leave r => .leave r

structure Arguments where
  site : String
  callee : String
  values : List (String × String)
  refs : List (String × String)
  types : List (String × MT)
  result : String
  resultTy : MT
  deriving DecidableEq

def arguments (ty : σ.Ty → MT) (c : CallInfo σ) : Arguments :=
  ⟨c.site, c.callee, c.values, c.refs, c.ctx.params.map (fun (x,t) => (x, ty t)), c.result, ty c.resultTy⟩

structure Transfer where
  dest : SPt
  pred : SPt
  acts : List Action
  call : Option (Arguments × List Action)
  deriving DecidableEq

def transfers (ty : σ.Ty → MT) (q : SPt) (i : Into σ SPt) : List Transfer :=
  let call := match i with
    | .continuation _ _ info after => some (arguments ty info, after.map (action ty))
    | _ => none
  i.edges.map fun (p,acts) => ⟨q, p, acts.map (action ty), call⟩

def memberTransfers (ty : σ.Ty → MT) (fn : String) (m : SoloMember) (c : SrcCode σ) :=
  (c.table.flatMap fun (q,i) => transfers ty q i).filter fun t => m.holds fn t.pred

theorem recordedCall {c : SrcCode σ} {p q : SPt} {before after : List (Act σ)}
    {info : CallInfo σ} {fn : String} {m : SoloMember}
    (row : (q, .continuation p before info after) ∈ c.table)
    (inside : m.holds fn p = true) (ty : σ.Ty → MT) :
    ⟨q, p, before.map (action ty), some (arguments ty info, after.map (action ty))⟩ ∈
      memberTransfers ty fn m c :=
  List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, row, List.mem_cons_self⟩, inside⟩

theorem transferCall {c : SrcCode σ} {p q : SPt} {before after : List Action}
    {args : Arguments} {fn : String} {m : SoloMember} {ty : σ.Ty → MT}
    (read : ⟨q,p,before,some (args,after)⟩ ∈ memberTransfers ty fn m c) :
    ∃ xs info ys, (q, Into.continuation p xs info ys) ∈ c.table ∧
      xs.map (action ty) = before ∧ arguments ty info = args ∧ ys.map (action ty) = after := by
  obtain ⟨⟨dest,i⟩, row, mem⟩ := List.mem_flatMap.mp (List.mem_filter.mp read).1
  cases i <;> simp [transfers, Into.edges] at mem
  all_goals first
    | (obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := mem; exact ⟨_,_,_,row,rfl,rfl,rfl⟩)
    | contradiction

theorem recordedAction {c : SrcCode σ} {p q : SPt} {acts : List (Act σ)}
    {i : Into σ SPt} {fn : String} {m : SoloMember}
    (row : (q,i) ∈ c.table) (edge : (p,acts) ∈ i.edges) (inside : m.holds fn p = true)
    (ty : σ.Ty → MT) :
    ∃ call, ⟨q,p,acts.map (action ty),call⟩ ∈ memberTransfers ty fn m c := by
  exact ⟨_, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, row, List.mem_map.mpr ⟨_, edge, rfl⟩⟩, inside⟩⟩

theorem transferAction {c : SrcCode σ} {p q : SPt} {acts : List Action}
    {call : Option (Arguments × List Action)} {fn : String} {m : SoloMember} {ty : σ.Ty → MT}
    (read : ⟨q,p,acts,call⟩ ∈ memberTransfers ty fn m c) :
    ∃ i xs, (q,i) ∈ c.table ∧ (p,xs) ∈ i.edges ∧ xs.map (action ty) = acts := by
  obtain ⟨⟨dest,i⟩, row, mem⟩ := List.mem_flatMap.mp (List.mem_filter.mp read).1
  obtain ⟨⟨pred,xs⟩, edge, eq⟩ := List.mem_map.mp mem
  cases eq
  exact ⟨i, xs, row, edge, rfl⟩

end Kernel.ReadProgram
