module

public import Whitefoot.RowAnswersPrefix
public import Whitefoot.KeyReplayWidth

/-! # Relating a source offset to the answers already used -/

@[expose] public section


namespace Kernel.RowProgress
variable {T : Type} [Journal T] {tc : TypeCells T}

structure Input (T : Type) [Journal T] where
  point : SourcePt
  actor : ActId
  values : List Held
  widths : List Nat
  reached : ∀ n b, (n,b) ∈ KeySite.formations point actor values (Journal.sites T) [] →
    widths[b.ordinal]? = some b.places.length

abbrev Prior := List (Nat × Nat)

structure Cursor (tc : TypeCells T) (input : Input T) (s : WalkState T) (xs : List Held)
    (ps : Prior) : Prop where
  count : ps.length ≤ s.offset
  earlier : ∀ p ∈ ps, p.1 < s.offset
  position : ∃ used, input.values = used ++ xs ∧ used.length = KeySite.offset ps s.offset
  recorded : ∀ rest, ∃ done, KeySite.formations input.point input.actor input.values (s.sites ++ rest) [] =
    done ++ KeySite.formations input.point input.actor input.values rest ps
  typed : ∃ flat, expandBlocks s.rest (input.widths.drop ps.length) = some flat ∧ Accepts tc flat xs

/-- An inner key never changes where the enclosing operand started. -/
structure Later (i : Nat) (ps : Prior) (j : Nat) (qs : Prior) : Prop where
  le : i ≤ j
  same : ∀ n, n ≤ i → KeySite.offset qs n = KeySite.offset ps n

omit [Journal T] in
theorem Later.trans {i j k ps qs rs} (a : Later i ps j qs) (b : Later j qs k rs) :
    Later i ps k rs :=
  ⟨Nat.le_trans a.le b.le,fun n h => (b.same n (Nat.le_trans h a.le)).trans (a.same n h)⟩


private theorem offsets {ps : Prior} {o : Nat} (count : ps.length ≤ o) (lt : ∀ p ∈ ps, p.1 < o) :
    KeySite.offset ps (o+1) = KeySite.offset ps o + 1 ∧ o - ps.length ≤ KeySite.offset ps o := by
  obtain ⟨l,rfl⟩ : ∃ l : Prior, ps = l.reverse := ⟨ps.reverse,by simp⟩
  induction l with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons p l ih =>
    rw [List.reverse_cons] at count lt ⊢
    simp only [List.length_append,List.length_singleton] at count
    have hp := lt p (by simp)
    obtain ⟨eq,le⟩ := ih (by omega) (fun q m => lt q (by simp [m]))
    unfold KeySite.offset at *
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,hp,Nat.lt_succ_of_lt hp,
      ↓reduceIte,List.length_append,List.length_singleton,eq]
    omega

variable {input : Input T} {xs : List Held} {ps : Prior} {s : WalkState T}

theorem Cursor.next {a : Option (Kind T)} {t o ss v}
    (cur : Cursor tc input ⟨a :: t,o,ss⟩ (v :: xs) ps) (ne : a ≠ some .keyByte) :
    Kind.admitsAt tc a v ∧ Cursor tc input ⟨t,o+1,ss⟩ xs ps := by
  obtain ⟨flat,eq,h⟩ := cur.typed
  have split : ∀ ns, expandBlocks (a :: t) ns = (expandBlocks t ns).map (a :: ·) := by
    intro ns
    cases a with
    | none => rfl
    | some k => cases k <;> first | rfl | exact absurd rfl ne
  simp only [split] at eq
  obtain ⟨flat,tailEq,rfl⟩ := Option.map_eq_some_iff.mp eq
  rw [Accepts] at h
  refine ⟨h.1,Nat.le_trans cur.count (Nat.le_succ _),fun p m => Nat.lt_succ_of_lt (cur.earlier p m),
    ?_,cur.recorded,flat,tailEq,h.2⟩
  obtain ⟨used,u,len⟩ := cur.position
  refine ⟨used ++ [v],by simp [u],?_⟩
  simp only [List.length_append,List.length_singleton,len]
  exact (offsets cur.count cur.earlier).1.symm

theorem Cursor.slice {t : WalkState T} {qs : Prior} {taken tail}
    (cur : Cursor tc input s (taken ++ tail) ps) (next : Cursor tc input t tail qs)
    (later : Later s.offset ps t.offset qs) :
    KeySite.offset qs t.offset ≤ input.values.length ∧
    (input.values.take (KeySite.offset qs t.offset)).drop (KeySite.offset qs s.offset) = taken := by
  obtain ⟨pre,e,len⟩ := cur.position
  obtain ⟨all,d,sz⟩ := next.position
  rw [← List.append_assoc] at e
  have eq := List.append_cancel_right (d.symm.trans e)
  rw [later.same _ (Nat.le_refl _),← len,← sz,d,eq]
  constructor
  · simp
  · rw [List.take_left,List.drop_left]

def addSite (s : WalkState T) (tail : Tape T) (site : KeySite) : WalkState T :=
  ⟨tail,s.offset + 1,s.sites ++ [site]⟩

theorem Cursor.block {site : KeySite} {tail : Tape T} {b qs ds}
    (cur : Cursor tc input s xs ps) (rest : s.rest = some .keyByte :: tail)
    (inList : Listed (addSite s tail site)) (stop : site.stop = s.offset)
    (size : KeySite.offset ps site.stop ≤ input.values.length)
    (found : KeySite.replay (site.evaluate input.actor)
      ((input.values.take (KeySite.offset ps site.stop)).drop (KeySite.offset ps site.start)) =
        some (.range b qs ds)) :
    ∃ flat, Accepts tc (List.replicate qs.length (some .keyByte) ++ flat) xs ∧
      ∀ used left, xs = used ++ left → used.length = qs.length → Accepts tc flat left →
      ∃ prior, Cursor tc input (addSite s tail site) left prior ∧
        Later s.offset ps (s.offset+1) prior := by
  let block : KeyFormation := ⟨input.point,ps.length,site.operand,b,qs,ds⟩
  let prior := ps ++ [(site.stop,qs.length)]
  have formation : site.formation input.point input.actor ps input.values = some block := by
    simp [KeySite.formation,guard,size,found,block]
  have record : ∀ more, ∃ done,
      KeySite.formations input.point input.actor input.values ((s.sites ++ [site]) ++ more) [] =
        done ++ (KeySite.offset ps site.stop,block) ::
          KeySite.formations input.point input.actor input.values more prior := by
    intro more
    obtain ⟨done,h⟩ := cur.recorded (site :: more)
    refine ⟨done,?_⟩
    rw [List.append_assoc,List.singleton_append,h,KeySite.formations,formation]
  obtain ⟨more,last⟩ := inList
  obtain ⟨done,d⟩ := record more
  have width : input.widths[ps.length]? = some qs.length := input.reached (KeySite.offset ps site.stop) block (by
    rw [← last]; simp only [addSite,d]; simp)
  obtain ⟨flat,eq,ok⟩ := cur.typed
  obtain ⟨lt,atWidth⟩ := List.getElem?_eq_some_iff.mp width
  rw [rest,List.drop_eq_getElem_cons lt,atWidth,expandBlocks] at eq
  obtain ⟨flat,e,rfl⟩ := Option.map_eq_some_iff.mp eq
  refine ⟨flat,ok,?_⟩
  intro used left split len accept
  have plen : prior.length = ps.length + 1 := by simp [prior]
  refine ⟨prior,⟨?_,?_,?_,?_,?_⟩,Nat.le_succ _,?_⟩
  · rw [plen]; exact Nat.succ_le_succ cur.count
  · intro p m
    simp only [prior,List.mem_append,List.mem_singleton] at m
    rcases m with m | rfl
    · exact Nat.lt_succ_of_lt (cur.earlier p m)
    · exact Nat.lt_succ_of_le (Nat.le_of_eq stop)
  · obtain ⟨pre,h,count⟩ := cur.position
    refine ⟨pre ++ used,by rw [h,split,List.append_assoc],?_⟩
    have step := (offsets cur.count cur.earlier).1
    simp only [addSite,List.length_append,count,len,prior,KeySite.offset,List.foldl_append,
      List.foldl_cons,List.foldl_nil,stop,Nat.lt_succ_self,↓reduceIte]
    unfold KeySite.offset at step
    exact (congrArg (fun n => n - 1 + qs.length) step).symm
  · intro suffix
    obtain ⟨a,h⟩ := record suffix
    exact ⟨a ++ [(KeySite.offset ps site.stop,block)],by simpa only [addSite,List.append_assoc,List.singleton_append] using h⟩
  · exact ⟨flat,by rw [plen]; exact e,accept⟩
  · intro n le
    simp [KeySite.offset,prior,stop,Nat.not_lt.mpr le]

end Kernel.RowProgress
