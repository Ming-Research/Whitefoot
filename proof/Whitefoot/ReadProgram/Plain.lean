module

public import Whitefoot.ReadProgram.PreludeParams
public import Whitefoot.DescribeProof.Forms.Params

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

private theorem simple_byte : ∀ b, b < 128 → isLowerCont b = true →
    Char.ofNat b ≠ '@' ∧ Char.ofNat b ≠ '$' ∧ Char.ofNat b ≠ '%' ∧ Char.ofNat b ≠ '^' ∧ Char.ofNat b ≠ '!' := by
  decide +kernel

private theorem ident_plain {x : String} (h : L3.SourceRecord.token [.ident] x = true) :
    plainParam x = true := by
  have clean : ∀ c ∈ x.toList, c ≠ '@' ∧ c ≠ '$' ∧ c ≠ '%' ∧ c ≠ '^' ∧ c ≠ '!' := by
    unfold L3.SourceRecord.token at h
    split at h
    · rename_i t form
      obtain ⟨eq,role⟩ := Bool.and_eq_true_iff.mp h
      have low : t.shape = .lower := by simp [satisfies] at role; exact role.1
      obtain ⟨xs,text,chars⟩ := FormsProof.lower_text _ _ _ _ form t List.mem_cons_self low
      intro c mem
      rw [← eq_of_beq eq,text,asciiText,FormsProof.ascii_chars] at mem
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (show c ∈ xs.map Char.ofNat by simpa using mem)
      apply simple_byte _ _ (chars b hb)
      have := chars b hb
      simp [isLowerCont,isLowerByte,isDigitByte] at this
      omega
    · contradiction
  have own := (FormsProof.own_of_chars (x := x)
    (fun c m => ⟨(clean c m).2.2.2.1,(clean c m).2.1,(clean c m).2.2.2.2⟩)).1
  have off : '@' ∉ x.toList := fun m => (clean _ m).1 rfl
  have no : isEntryName x = false := by
    unfold isEntryName
    cases eq : x.toList.take "$in".toList.length == "$in".toList with
    | false => rfl
    | true =>
      have mem : '$' ∈ x.toList.take "$in".toList.length := by rw [eq_of_beq eq]; decide
      exact False.elim ((clean _ (List.mem_of_mem_take mem)).2.1 rfl)
  have mach : machineName x = false := by
    unfold machineName
    simp only [Bool.or_eq_false_iff]
    constructor
    all_goals
      apply Bool.eq_false_iff.mpr
      intro h
      have sub := (String.startsWith_string_iff.mp h).subset
    · exact (clean '$' (sub List.mem_cons_self)).2.1 rfl
    · exact (clean '%' (sub List.mem_cons_self)).2.2.1 rfl
  simp [plainParam,own,declaredInBody,off,no,mach]

theorem callable_plain (ok : (reader g std).Accepts p) {c : Callable}
    (mem : c ∈ (project g p).built.callables) :
    (c.params.map Prod.fst).all plainParam = true := by
  obtain ⟨u,pass,_⟩ := composition ok
  rw [(parallelSource (projected ok).1).1] at mem
  unfold builtOf assembledOf at mem
  obtain ⟨i,inside,read⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨m,f,d⟩,get,found⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,decl⟩ := declaration_mem (instance_declared pass inside) get
  rw [callable_params found]
  obtain ⟨_,_,here⟩ := List.mem_flatMap.mp decl
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp here
  cases eq
  have shape := pass.source.shape _ _ hv
  simp only [L3.SourceRecord.shape,L3.SourceRecord.signature,Bool.and_eq_true] at shape
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact ident_plain (List.all_eq_true.mp shape.1.1.1.1.1.1.1.1.2.1 a (List.mem_append_left _ ha))

end Kernel.ReadProgram
