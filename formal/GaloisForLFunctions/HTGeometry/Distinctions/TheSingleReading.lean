import GaloisForLFunctions.HTGeometry.Distinctions.ReferenceCube

/-!
# Why preserving one answer pins down the reading

If an item's answer continues to occur after inserting
arbitrary reference values, every edge on its reference
cube points along this one answer. The sample of all
reference values then identifies one global reading.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}


theorem lower (h : Available F T) (p : Retains T)
    (l : traceAt T x ∅ = {a}) (n : a ∉ U) :
    traceAt T x U = insert a U := by
  obtain ⟨i,t⟩ := h.along x U
  have m := p x U
  rw [l,Set.singleton_subset_iff,t U rfl] at m
  have q : a = F i x := m.resolve_right n
  exact (t _ rfl).trans (congrArg (fun z => insert z U) q.symm)

theorem along_one (h : Available F T) (p : Retains T)
    (l : traceAt T x ∅ = {a}) (U : Set Z) : traceAt T x U = insert a U := by
  by_cases m : a ∈ U
  · have v : a ∉ U \ {a} := fun q => q.2 rfl
    have s := lower h p l v
    obtain ⟨i,t⟩ := h.along x (U \ {a})
    have d : a ∈ insert (F i x) (U \ {a}) := by
      rw [← t _ rfl,s]
      exact .inl rfl
    have e : a = F i x := d.resolve_right v
    rw [← e] at t
    have r := t U Set.insert_sdiff_singleton.symm
    exact r.trans Set.insert_sdiff_singleton
  exact lower h p l m

theorem Owns.value (q : Owns T f U) (h : Available F T) (p : Retains T)
    (m : f x ∈ U) : traceAt T x ∅ = {f x} := by
  obtain ⟨a,l⟩ := h.answer x
  have k : traceAt T x (U \ {f x}) = U :=
    q _ (by rw [at_item,Set.insert_sdiff_singleton,Set.insert_eq_of_mem m])
  rw [along_one h p l] at k
  have b : f x ∈ insert a (U \ {f x}) := k.symm ▸ m
  have e : f x = a := b.resolve_right fun r => r.2 rfl
  exact l.trans (congrArg singleton e.symm)

theorem Available.global_reading (h : Available F T) (p : Retains T) :
    ∃ i, T = report (F i) := by
  obtain ⟨i,t⟩ := h.owner (reference X Set.univ)
  rw [reference_report] at t
  refine ⟨i,?_⟩
  funext A
  obtain ⟨j,r⟩ := h.owner A
  refine (r _ rfl).trans ?_
  rw [report_parts,report_parts]
  have k : ∀ x ∈ items A, F j x = F i x := by
    intro x a
    have e : F j x ∈ report (F j) A := ⟨Sum.inl x,a,rfl⟩
    exact Set.singleton_eq_singleton_iff.mp
      ((r.value h p e).symm.trans (t.value h p (Set.mem_univ _)))
  have e : F j '' items A = F i '' items A := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,m,rfl⟩
      exact ⟨x,m,(k x m).symm⟩
    rintro _ ⟨x,m,rfl⟩
    exact ⟨x,m,k x m⟩
  rw [e]

theorem report_retains (f : X → Z) : Retains (report f) := by
  intro x U
  simp only [traceAt,at_item]
  exact Set.insert_subset (.inl rfl) (Set.empty_subset _)

theorem global_iff : Available F T ∧ Retains T ↔ ∃ i, T = report (F i) :=
  ⟨fun ⟨h,p⟩ => h.global_reading p,fun ⟨i,e⟩ => e.symm ▸ And.intro (available F i) (report_retains _)⟩

theorem binary_global (b : Binary Z) : Available F T ↔ ∃ i, T = report (F i) :=
  ⟨fun k => k.global_reading (k.binary b),fun h => (global_iff.mpr h).1⟩

theorem known :
    Respects (closure F) (report f) ↔ f ∈ Set.range F := by
  refine ⟨fun r => ?_,?_⟩
  · obtain ⟨i,l⟩ := global_iff.mp ⟨⟨reference_report _,r⟩,report_retains _⟩
    exact ⟨i,report_injective l.symm⟩
  rintro ⟨i,rfl⟩
  exact (available _ _).2

#print axioms lower
#print axioms along_one
#print axioms Owns.value
#print axioms Available.global_reading
#print axioms report_retains
#print axioms global_iff
#print axioms binary_global
#print axioms known

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
