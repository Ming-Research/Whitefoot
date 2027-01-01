module

public import Whitefoot.DescribeProof.Expressions.ExchangeEntryPart
public import Whitefoot.DescribeProof.Expressions.ExchangeOther
public import Whitefoot.StateProof.Beside

/-! # A capture below the version changed by an exchange [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Writes ReferencesSelect

variable {σ : StateSetting} {S : State σ} {base p q : Place} {root : String}
  {path k : Path} {A B y : Owned}

/-- A prefix comparison of logical slots compares the very same
physical slot before comparing the suffixes. -/
theorem exchange_lands {memo : List (String × Option Held)}
    (first : Lands S memo base root p path) (second : Lands S memo base root q k)
    (safe : p.covers q = true → p = q) (pre : path <+: k) : path = k := by
  unfold Lands at first second
  cases h : S.projectionOf root <;> rw [h] at first second
  · subst p q
    exact List.append_cancel_left (congrArg Place.path (safe (covers_iff.2
      ⟨rfl,(List.prefix_append_right_inj base.path).2 pre⟩)))
  obtain ⟨_,_,_,i,e,r,src,slot,rfl,rfl⟩ := first
  obtain ⟨_,_,_,j,f,t,src',slot',rfl,rfl⟩ := second
  cases src.symm.trans src'
  obtain ⟨tail,eq⟩ := pre
  cases eq
  cases slot.symm.trans slot'
  have same := safe (covers_iff.2 ⟨rfl,(List.prefix_append_right_inj e.path).2 (List.prefix_append ..)⟩)
  exact congrArg (List.cons i) (List.append_cancel_left (congrArg Place.path same))

private theorem exchange_room (edit : A.setAt path (some y) = some B)
    (safe : path <+: k → path = k)
    (space : (A.setAt k none).isSome = true) : (B.setAt k none).isSome = true := by
  obtain ⟨V,h⟩ := Option.isSome_iff_exists.1 space
  obtain ⟨r,i,rfl⟩ := snoc_of_ne (setAt_ne_nil h)
  have off : ¬ path <+: (r ++ [i]).dropLast := by
    rw [List.dropLast_concat]
    intro pre
    have eq := safe (pre.trans (List.prefix_append ..))
    have le := pre.length_le
    rw [eq,List.length_append,List.length_singleton] at le
    omega
  obtain ⟨c,hc,hset⟩ := (setAt_isSome ..).1 space
  by_cases keyed : ∃ m, c = .keyed m
  · obtain ⟨m,rfl⟩ := keyed
    rw [List.dropLast_concat] at off
    obtain ⟨n,now,_⟩ := exchange_keyed edit off hc
    exact (setAt_isSome ..).2 ⟨.keyed n,now,by simp [Owned.setAt,Sparse.set?,Sparse.pack]⟩
  have roomA : room A (r ++ [i]) = true := by
    unfold room
    simp only [List.dropLast_concat,hc,Option.any_some,List.getLast?_concat,Option.getD_some,decide_eq_true_eq]
    cases c with
    | keyed => exact (keyed ⟨_,rfl⟩).elim
    | agg => simpa [Owned.setAt, Owned.partCount, set?_isSome] using hset
    | _ => simp [Owned.setAt] at hset
  have now := room_put edit off roomA
  unfold room at now
  rw [List.dropLast_concat,List.getLast?_concat] at now
  obtain ⟨d,hd,lt⟩ := (Option.any_eq_true _ _).1 now
  exact (setAt_isSome ..).2 ⟨d,hd,setAt_lt (of_decide_eq_true lt) none⟩

/-- Identify the exact child that the capture supplies, including
the parent ordinal of an element in a projected version. -/
def ExchangeChildAt (σ : StateSetting) (idx : String → Option Int) (steps : SPath)
    (ty : Option σ.Ty) (src : RangeSource) (loc : Option Place) (parent cap : Option Held)
    (base : Path) (el : σ.Ty) (rest : SPath) : Prop :=
  ∃ p, src.versionPath loc parent p = some base ∧
    (((∃ ks, cap = some (.ref p ks)) ∧ rest = steps ∧ ty.bind σ.referent = some el) ∨
     ∃ x z h, steps = .index x :: rest ∧ idx x = some z ∧ cap = some h ∧
       derefStep h (.index z.toNat) = some (.inl p) ∧ (ty.bind σ.referent).bind σ.element = some el)

/-- Only an edit inside the child walked by a nonempty suffix can
take the suffix its way. An offset alone leaves no suffix. -/
def ExchangeChildTypes (σ : StateSetting) (A : Owned) (path k : Path)
    (idx : String → Option Int) (steps : SPath) (ty : Option σ.Ty)
    (src : RangeSource) (loc : Option Place) (parent cap : Option Held) : Prop :=
  ∀ base tail child el rest tp d, path = base ++ d → k = base ++ tail →
    A.at? base = some child → ExchangeChildAt σ idx steps ty src loc parent cap base el rest →
    walkPath σ idx child el rest = some (tail,tp) → rest ≠ [] → Clear σ idx child el rest d

theorem exchange_index_child {idx : String → Option Int} {x : String} {ty : Option σ.Ty}
    {src : RangeSource} {loc : Option Place} {parent : Option Held} {b : RunBase} {es ks : List Place} :
    ExchangeChildTypes σ A path k idx [.index x] ty src loc parent (some (.range b es ks)) := by
  rintro _ _ _ _ rest _ _ _ _ _ ⟨_,_,⟨⟨_,bad⟩,_⟩ | ⟨_,_,_,eq,_⟩⟩ _ ne
  · cases bad
  cases eq
  exact (ne rfl).elim

private theorem exchange_suffix (laws : StateLaws σ)
    {src : RangeSource} {loc : Option Place} {parent capture : Option Held} {idx : String → Option Int}
    {steps rest : SPath} {ty : Option σ.Ty} {child : Owned} {el tp : σ.Ty} {start tail : Path}
    (edit : A.setAt path (some y) = some B ∨ k = []) (safe : path <+: k → path = k)
    (types : ExchangeChildTypes σ A path k idx steps ty src loc parent capture)
    (at_ : A.at? start = some child) (walk : walkPath σ idx child el rest = some (tail,tp))
    (ne : rest ≠ []) (eq : start ++ tail = k)
    (from_ : ExchangeChildAt σ idx steps ty src loc parent capture start el rest) :
    ∃ C, B.at? start = some C ∧ walkPath σ idx C el rest = some (tail,tp) := by
  rcases edit with edit | nil
  case inr => exact (walk_ne_nil ne walk (List.append_eq_nil_iff.1 (eq.trans nil)).2).elim
  subst k
  by_cases pre : start <+: path
  · obtain ⟨d,rfl⟩ := pre
    have way := types start tail child el rest tp d rfl rfl at_ from_ walk ne
    have sub : d <+: tail → d = tail := fun h =>
      List.append_cancel_left (safe ((List.prefix_append_right_inj start).2 h))
    cases start with
    | nil =>
      rw [at_nil] at at_
      cases at_
      exact ⟨B,at_nil _,walk_put laws rest _ _ el tp d tail (some y) (by simp) way edit walk⟩
    | cons i r =>
      rcases put_child (List.cons_ne_nil i r) edit with ⟨rfl,_⟩ | ⟨_,C,old,now,_,put⟩
      · exact (walk_ne_nil ne walk (sub List.nil_prefix).symm).elim
      cases at_.symm.trans old
      exact ⟨C,now,walk_put laws rest _ _ el tp d tail (some y) (by simp) way put walk⟩
  have off : ¬ path <+: start := by
    intro hit
    exact pre (by rw [safe (hit.trans (List.prefix_append ..))]; exact List.prefix_append ..)
  obtain ⟨i,r,eq⟩ := List.exists_cons_of_ne_nil (setAt_ne_nil edit)
  subst path
  exact ⟨child,((setAt_reads r i A B _ edit).2 start off pre).trans at_,walk⟩

theorem exchange_address_edit (laws : StateLaws σ) {idx : String → Option Int}
    {src : RangeSource} {start : Option Place} {parent capture : Option Held} {ty : Option σ.Ty} {steps : SPath}
    (edit : A.setAt path (some y) = some B ∨ k = []) (safe : path <+: k → path = k)
    (types : ExchangeChildTypes σ A path k idx steps ty src start parent capture)
    (old : src.address σ idx start parent capture ty (some A) steps = some (q,k)) :
    src.address σ idx start parent capture ty (some B) steps = some (q,k) := by
  have room : (A.setAt k none).isSome = true → (B.setAt k none).isSome = true := by
    rcases edit with edit | nil
    · exact exchange_room edit safe
    intro space
    obtain ⟨_,h⟩ := Option.isSome_iff_exists.1 space
    exact (setAt_ne_nil h nil).elim
  unfold RangeSource.address at old ⊢
  split at old
  · unfold RangeSource.placeAddress at old ⊢
    obtain ⟨pos,at_,old⟩ := Option.bind_eq_some_iff.1 old
    obtain ⟨el,type,old⟩ := Option.bind_eq_some_iff.1 old
    obtain ⟨_,h,old⟩ := Option.bind_eq_some_iff.1 old
    cases h
    refine Option.bind_eq_some_iff.2 ⟨_,at_,Option.bind_eq_some_iff.2 ⟨_,type,Option.bind_eq_some_iff.2 ⟨B,rfl,?_⟩⟩⟩
    split at old
    · next nil =>
      obtain ⟨_,ok,last⟩ := Option.bind_eq_some_iff.1 old
      cases last
      rw [ite_eq_left nil]
      by_cases zero : k = []
      · simp [guard,zero]
      simp [guard,zero] at ok
      have fits := room (Option.isSome_iff_ne_none.mpr ok)
      simp [guard,fits]
    · next ne =>
      obtain ⟨child,hc,old⟩ := Option.bind_eq_some_iff.1 old
      obtain ⟨⟨tail,tp⟩,walk,last⟩ := Option.bind_eq_some_iff.1 old
      obtain ⟨C,atC,kept⟩ := exchange_suffix laws edit safe types hc walk
        (fun e => ne (by rw [e]; rfl)) (Prod.mk.inj (Option.some.inj last)).2 ⟨_,at_,.inl ⟨⟨_,rfl⟩,rfl,type⟩⟩
      rw [ite_eq_right ne]
      exact Option.bind_eq_some_iff.2 ⟨_,atC,Option.bind_eq_some_iff.2 ⟨_,kept,last⟩⟩
  · rename_i other
    unfold RangeSource.elementAddress at old ⊢
    split at old
    · next x rest =>
      obtain ⟨z,found,old⟩ := Option.bind_eq_some_iff.1 old
      obtain ⟨_,ok,old⟩ := Option.bind_eq_some_iff.1 old
      obtain ⟨h,val,old⟩ := Option.bind_eq_some_iff.1 old
      refine Option.bind_eq_some_iff.2 ⟨_,found,Option.bind_eq_some_iff.2 ⟨_,ok,Option.bind_eq_some_iff.2 ⟨_,val,?_⟩⟩⟩
      split at old
      · next p step =>
        obtain ⟨pos,at_,old⟩ := Option.bind_eq_some_iff.1 old
        obtain ⟨el,type,old⟩ := Option.bind_eq_some_iff.1 old
        obtain ⟨_,same,old⟩ := Option.bind_eq_some_iff.1 old
        cases same
        refine Option.bind_eq_some_iff.2 ⟨_,at_,Option.bind_eq_some_iff.2 ⟨_,type,Option.bind_eq_some_iff.2 ⟨B,rfl,?_⟩⟩⟩
        split at old
        · next nil =>
          obtain ⟨_,fits,last⟩ := Option.bind_eq_some_iff.1 old
          cases last
          simp [guard] at fits
          have fitsB := room (Option.isSome_iff_ne_none.mpr fits)
          rw [ite_eq_left nil]
          simp [guard,fitsB]
        · next ne =>
          obtain ⟨child,hc,old⟩ := Option.bind_eq_some_iff.1 old
          obtain ⟨⟨tail,tp⟩,walk,last⟩ := Option.bind_eq_some_iff.1 old
          obtain ⟨C,atC,kept⟩ := exchange_suffix laws edit safe types hc walk
            (fun e => ne (by rw [e]; rfl)) (Prod.mk.inj (Option.some.inj last)).2
            ⟨_,at_,.inr ⟨x,z,h,rfl,found,val,step,type⟩⟩
          rw [ite_eq_right ne]
          exact Option.bind_eq_some_iff.2 ⟨_,atC,Option.bind_eq_some_iff.2 ⟨_,kept,last⟩⟩
      · cases old
    · cases old


open StateProof.Growing StateProof.Extend FormsProof

/-- A sparse parent seen after a proper edit was already sparse. The
edit may have inserted or removed a cell, but kept its default. -/
private theorem exchange_parent_before {d : Path} {n : Sparse}
    (edit : A.setAt path (some y) = some B) (off : ¬ path <+: d)
    (now : B.at? d = some (.keyed n)) :
    ∃ m, A.at? d = some (.keyed m) ∧ n.numbers = m.numbers := by
  by_cases pre : d <+: path
  · obtain ⟨tail,rfl⟩ := pre
    cases tail with
    | nil => exact (off (by simp)).elim
    | cons i rest =>
      obtain ⟨_,_,prev,after,sub⟩ := setAt_above d i rest A B _ edit
      cases Option.some.inj (after.symm.trans now)
      rcases setAt_tag sub with ⟨_,_,bad⟩ | ⟨m,_,rfl,_⟩
      · cases bad
      exact ⟨m,prev,setAt_numbers sub⟩
  obtain ⟨i,r,rfl⟩ := List.exists_cons_of_ne_nil (setAt_ne_nil edit)
  exact ⟨n,((setAt_reads r i A B _ edit).2 d off pre).symm.trans now,rfl⟩

/-- Check the physical slot in the store produced by the first write,
then transfer its layout to the updated version of the same root. -/
theorem exchange_same_backed {T : State σ} {a : ArrivalAt σ} {w : SValuation}
    {old ref : String} {ty : σ.Ty} {steps : SPath} {store : Store}
    (write : Wrote S T a w root old ty base p path (some (.owned y)))
    (loc : w.place root = some base) (safe : p.covers q = true → p = q)
    (put : a.store.put p (some (.owned y)) = some store)
    (found : rangeAddress σ S w (S.rangeSource root ref) steps = some (q,k))
    (backed : slotBacked ((S.rootVer root).bind (contentValue (evalAll σ w S))) a.store q k = true)
    (whole : path = [] → y.partAt [] = true) :
    slotBacked ((T.rootVer root).bind (contentValue (evalAll σ w T))) store q k = true := by
  have off := exchange_lands write.lands (rangeAddress_lands loc found) safe
  have actual := exchange_backed put safe found backed
  obtain ⟨new,now⟩ := Option.isSome_iff_exists.1 (write.keeps root (by rw [write.rootVer]; rfl))
  obtain ⟨_,written⟩ := write.mine (root,new) (mem_of_lookup _ now) rfl
  dsimp only at written
  change slotBacked ((S.rootVer root).bind (contentValue (evalAll σ w S))) store q k = true at actual
  rw [write.rootVer,Option.bind_some,contentValue_eq] at actual
  rw [now,Option.bind_some,contentValue_eq]
  rcases written with ⟨nil,value⟩ | ⟨V,B,ne,before,value,edit⟩
  · have eq := (off (by rw [nil]; exact List.nil_prefix)).symm.trans nil
    rw [eq,value]
    have part := whole nil
    cases y <;> first | rfl | cases (Bool.and_eq_true_iff.1 part).1
  have above : ¬ path <+: k.dropLast := by
    intro pre
    have le := pre.length_le
    have same := off (pre.trans (List.dropLast_prefix _))
    rw [same,List.length_dropLast] at le
    exact ne (same.trans (List.length_eq_zero_iff.mp (by omega)))
  rw [before] at actual
  rw [value]
  change slotBacked (some V) store q k = true at actual
  change slotBacked (some B) store q k = true
  unfold slotBacked at actual ⊢
  simp only [Option.bind_some] at actual ⊢
  split
  · next n here =>
    obtain ⟨m,prev,numbers⟩ := exchange_parent_before edit above here
    rw [prev] at actual
    rw [numbers]
    exact actual
  · rfl

theorem exchange_range_same (laws : StateLaws σ) {T : State σ} {a : ArrivalAt σ} {w : SValuation}
    {old ref : String} {ty : σ.Ty} {steps : SPath}
    (wf : S.WellFormed = true)
    (write : Wrote S T a w root old ty base p path (some (.owned y)))
    (loc : w.place root = some base) (safe : p.covers q = true → p = q)
    (has_ : S.has ref = true) (indices : ∀ x ∈ steps.subscripts, S.has x = true)
    (found : rangeAddress σ S w (S.rangeSource root ref) steps = some (q,k))
    (types : ∀ A, contentValue (evalAll σ w S) old = some A →
      ExchangeChildTypes σ A path k (contentIndex (evalAll σ w S)) steps (S.tyOf ref)
        (S.rangeSource root ref) (w.place root) ((S.projectionOf root).bind (contentIn (evalAll σ w S)))
        (contentIn (evalAll σ w S) ref))
    (whole : path = [] → y.partAt [] = true) :
    rangeAddress σ T w (T.rangeSource root ref) steps = some (q,k) := by
  have off := exchange_lands write.lands (rangeAddress_lands loc found) safe
  obtain ⟨addr,part⟩ := rangeAddress_spec found
  obtain ⟨new,now⟩ := Option.isSome_iff_exists.1 (write.keeps root (by rw [write.rootVer]; rfl))
  obtain ⟨_,written⟩ := write.mine (root,new) (mem_of_lookup _ now) rfl
  dsimp only at written
  have parent : (S.projectionOf root).bind (contentIn (evalAll σ w T)) =
      (S.projectionOf root).bind (contentIn (evalAll σ w S)) := by
    cases here : S.projectionOf root with
    | none => rfl
    | some c => exact write.same.content c ((Later.refl wf w).capture here)
  rw [write.rooted.rangeSource]
  unfold rangeAddress
  simp only [State.rangeSource,canon_of_has wf has_,write.rootVer,Option.bind_some,now] at addr part ⊢
  rw [parent,write.same.content _ has_,write.same.types _ has_,
    address_congr _ _ _ _ _ _ steps fun x mem => write.same.index (indices x mem)]
  have sameEntry := FormsProof.entryPart_congr (σ := σ) (idx := contentIndex (evalAll σ w T))
    (idx' := contentIndex (evalAll σ w S)) ⟨root,ref,S.projectionOf root,[]⟩ (w.place root)
    ((S.projectionOf root).bind (contentIn (evalAll σ w S))) (contentIn (evalAll σ w S) ref)
    (S.tyOf ref) steps fun x mem => write.same.index (indices x mem)
  simp only [sameEntry]
  obtain ⟨A,oldV,part⟩ := (Option.any_eq_true _ _).1 part
  rw [oldV] at addr
  obtain ⟨B,value,edit⟩ : ∃ B, contentValue (evalAll σ w T) new = some B ∧
      (A.setAt path (some y) = some B ∨ path = [] ∧ k = [] ∧ B = y) := by
    rcases written with ⟨nil,value⟩ | ⟨V,B,_,before,value,edit⟩
    · have eq := (off (by rw [nil]; exact List.nil_prefix)).symm.trans nil
      exact ⟨y,by rw [contentValue_eq,value]; rfl,.inr ⟨nil,eq,rfl⟩⟩
    rw [contentValue_eq,before] at oldV
    change some V = some A at oldV
    cases oldV
    exact ⟨B,by rw [contentValue_eq,value]; rfl,.inl edit⟩
  have kept := exchange_address_edit laws (edit.imp_right fun h => h.2.1) off (types A oldV) addr
  simp only [State.rangeSource,canon_of_has wf has_] at kept
  rw [value,kept]
  simp only [Option.bind_some,Option.any_some]
  apply ite_eq_left
  rcases edit with edit | ⟨nil,rfl,rfl⟩
  · rcases Bool.or_eq_true_iff.1 part with plain | entry
    · apply Bool.or_eq_true_iff.2
      left
      by_cases empty : k = []
      · subst k
        have shape := shape_put (u := []) edit (fun pre => setAt_ne_nil edit (List.prefix_nil.1 pre))
        rw [CallWrites.shapeAt_some,CallWrites.shapeAt_some,at_nil,at_nil] at shape
        cases A <;> try cases (Bool.and_eq_true_iff.1 plain).1
        cases B <;> first | rfl | cases shape
      exact exchange_part edit off empty plain
    obtain ⟨different,ok⟩ := Bool.and_eq_true_iff.1 entry
    exact Bool.or_eq_true_iff.2 (.inr (Bool.and_eq_true_iff.2 ⟨different,exchange_entry_part edit off ok⟩))
  exact Bool.or_eq_true_iff.2 (.inl (whole nil))

/-- Both checks use the same path and the same intermediate store.
Only a capture with recorded header locations needs a separate proof
that its locations still contain the selection. -/
theorem exchange_range_version (laws : StateLaws σ) {T : State σ} {a : ArrivalAt σ} {w : SValuation}
    {old ref : String} {ty : σ.Ty} {steps : SPath} {t : RefTarget} {store : Store}
    (wf : S.WellFormed = true)
    (write : Wrote S T a w root old ty base p path (some (.owned y)))
    (loc : w.place root = some base) (safe : p.covers q = true → p = q)
    (put : a.store.put p (some (.owned y)) = some store)
    (same : t.root = root) (other : (t.capture == .plain) = false)
    (inside : heldWithin σ S w t (t.capture.source (S.canon ref)) = true)
    (has_ : S.has (t.capture.source (S.canon ref)) = true)
    (indices : ∀ x ∈ SPath.subscripts (t.capture.below ++ steps.canonical S.canon), S.has x = true)
    (found : rangeAddress σ S w (S.rangeSource root (t.capture.source (S.canon ref)))
      (t.capture.below ++ steps.canonical S.canon) = some (q,k))
    (backed : slotBacked ((S.rootVer root).bind (contentValue (evalAll σ w S))) a.store q k = true)
    (types : ∀ A, contentValue (evalAll σ w S) old = some A →
      let name := t.capture.source (S.canon ref)
      ExchangeChildTypes σ A path k (contentIndex (evalAll σ w S)) (t.capture.below ++ steps.canonical S.canon)
        (S.tyOf name) (S.rangeSource root name) (w.place root)
        ((S.projectionOf root).bind (contentIn (evalAll σ w S))) (contentIn (evalAll σ w S) name))
    (whole : path = [] → y.partAt [] = true)
    (within : (T.writeSource (T.locationsOf t) t.root (t.capture.source (T.canon ref))).locs ≠ [] →
      heldWithin σ T w t (t.capture.source (T.canon ref)) = true) :
    ExchangeVersion T w store ref t steps q := by
  refine .inr ⟨other, ?held, k, ?address, ?slot⟩
  case address =>
    rw [same,write.rooted.canon]
    exact exchange_range_same laws wf write loc safe has_ indices found types whole
  case slot =>
    rw [same]
    exact exchange_same_backed write loc safe put found backed whole
  by_cases empty : (T.writeSource (T.locationsOf t) t.root (t.capture.source (T.canon ref))).locs = []
  · obtain ⟨_,now⟩ := Option.isSome_iff_exists.1 (write.keeps t.root (by rw [same,write.rootVer]; rfl))
    unfold heldWithin
    simp only [heldWithin_ordinary inside,now,Option.any_some,RangeSource.within,Bool.not_false]
    exact Bool.and_eq_true_iff.2 ⟨rfl,Bool.or_eq_true_iff.2 (.inl (by rw [empty]; rfl))⟩
  exact within empty

end Kernel.DescribeProof
