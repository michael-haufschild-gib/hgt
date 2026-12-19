import GaloisForLFunctions.HTGeometry.Distinctions.ForbiddenPatterns

/-!
# Why the threshold is two

A record is tested against the observations that actually occur.
Agreement of the majority of three records is sufficient and necessary
for every consistent list of two-place observations to extend on
every finite region. No bound on record length is required.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}
variable {U V W : Set I} {n k : ℕ}

def majority (S T U : Set I) := (S ∩ T) ∪ (S ∩ U) ∪ (T ∩ U)

def MajorityClosed (C : Set (Set I)) :=
  ∀ S ∈ C, ∀ T ∈ C, ∀ U ∈ C, majority S T U ∈ C

theorem majority_at :
    i ∈ majority S T U ↔ (i ∈ S ∧ i ∈ T) ∨ (i ∈ S ∧ i ∈ U) ∨ (i ∈ T ∧ i ∈ U) := by
  simp only [majority,Set.mem_union,Set.mem_inter_iff,or_assoc]

theorem majority_match (i : I) (S T U V : Set I) :
    (i ∈ majority S T U ↔ i ∈ V) ↔
    (((i ∈ S ↔ i ∈ V) ∧ (i ∈ T ↔ i ∈ V)) ∨
     ((i ∈ S ↔ i ∈ V) ∧ (i ∈ U ↔ i ∈ V)) ∨
     ((i ∈ T ↔ i ∈ V) ∧ (i ∈ U ↔ i ∈ V))) := by
  rw [majority_at]
  by_cases h : i ∈ V <;> simp only [h,iff_true,iff_false]
  tauto

theorem majority_local (i j : I) (S T U : Set I) :
    ∃ W ∈ ({S,T,U} : Set (Set I)), W ∈ block entry {i,j} (majority S T U) := by
  let V := majority S T U
  have k (i : I) := (majority_match i S T U V).mp Iff.rfl
  have a {A : Set I} (m : A ∈ ({S,T,U} : Set (Set I)))
      (p : i ∈ A ↔ i ∈ V) (q : j ∈ A ↔ j ∈ V) :
      ∃ W ∈ ({S,T,U} : Set (Set I)), W ∈ block entry {i,j} V :=
    ⟨_,m,match_iff.mpr fun _ h => h.elim (fun e => e.symm ▸ p) (fun e =>
      (show _ = j from e).symm ▸ q)⟩
  have r : S ∈ ({S,T,U} : Set (Set I)) := Or.inl rfl
  have s : T ∈ ({S,T,U} : Set (Set I)) := Or.inr (Or.inl rfl)
  have u : U ∈ ({S,T,U} : Set (Set I)) := Or.inr (Or.inr rfl)
  rcases k i with ⟨i₁,i₂⟩|⟨i₁,i₃⟩|⟨i₂,i₃⟩ <;>
    rcases k j with ⟨j₁,j₂⟩|⟨j₁,j₃⟩|⟨j₂,j₃⟩ <;>
    first | exact a r i₁ j₁ | exact a s i₂ j₂ | exact a u i₃ j₃

theorem pair_stage (t : C.Nonempty) :
    S ∈ stage C 2 ↔ ∀ i j, Possible C {i,j} S := by
  constructor
  · intro h i j
    apply h _ ((Set.finite_singleton _).insert i)
    have k := Set.ncard_insert_le i {j}
    rwa [Set.ncard_singleton] at k
  intro h A d n
  have a : A.ncard = 0 ∨ A.ncard = 1 ∨ A.ncard = 2 := by omega
  rcases a with u|u|u
  · rw [(Set.ncard_eq_zero d).mp u]
    obtain ⟨T,m⟩ := t
    exact ⟨T,m,fun _ w => w.elim⟩
  · obtain ⟨i,rfl⟩ := Set.ncard_eq_one.mp u
    exact (h i i).down fun _ v => Or.inr v
  obtain ⟨i,j,_,rfl⟩ := Set.ncard_eq_two.mp u
  exact h i j

theorem majority_stage (C : Set (Set I)) : MajorityClosed (stage C 2) := by
  intro S s T t U u
  obtain ⟨V,v,_⟩ := s ∅ Set.finite_empty (by rw [Set.ncard_empty]; omega)
  have n : C.Nonempty := ⟨V,v⟩
  apply (pair_stage n).mpr
  intro i j
  obtain ⟨W,w,e⟩ := majority_local i j S T U
  have r : W ∈ stage C 2 := by
    rcases w with rfl|rfl|rfl
    · exact s
    · exact t
    exact u
  exact ((pair_stage n).mp r i j).transport e

theorem MajorityClosed.small (h : MajorityClosed C) (e : Excluded C S A) : A.ncard ≤ 2 := by
  by_contra! u
  obtain ⟨i,a,j,b,k,c,l,m,n⟩ := (Set.two_lt_ncard e.1).mp u
  obtain ⟨P,p,r⟩ := e.2.2 _ (Set.sdiff_singleton_ssubset.mpr a)
  obtain ⟨Q,q,s⟩ := e.2.2 _ (Set.sdiff_singleton_ssubset.mpr b)
  obtain ⟨R,v,t⟩ := e.2.2 _ (Set.sdiff_singleton_ssubset.mpr c)
  refine e.2.1 ⟨_,h _ p _ q _ v,match_iff.mpr fun z d => ?_⟩
  apply (majority_match _ _ _ _ _).mpr
  by_cases g : z = i
  · subst z
    exact Or.inr (Or.inr ⟨match_iff.mp s _ ⟨d,l⟩,match_iff.mp t _ ⟨d,m⟩⟩)
  by_cases f : z = j
  · subst z
    exact Or.inr (Or.inl ⟨match_iff.mp r _ ⟨d,g⟩,match_iff.mp t _ ⟨d,n⟩⟩)
  exact Or.inl ⟨match_iff.mp r _ ⟨d,g⟩,match_iff.mp s _ ⟨d,f⟩⟩

theorem MajorityClosed.recovery (h : MajorityClosed C) : stage C 2 = completion C := by
  refine Set.Subset.antisymm ?_ (below _ _)
  intro S s A a
  by_contra v
  obtain ⟨D,_,k⟩ := Possible.minimal a v
  exact (stage_iff.mp s _ k).not_ge (h.small k)

theorem pairs_complete : stage C 2 = C ↔ MajorityClosed C ∧ completion C = C := by
  constructor
  · intro k
    exact ⟨by rw [← k]; exact majority_stage C,Set.Subset.antisymm ((below C 2).trans k.le) (original _)⟩
  rintro ⟨h,g⟩
  exact h.recovery.trans g

theorem pair_test [Finite I] : stage C 2 = C ↔ MajorityClosed C := by
  rw [pairs_complete,and_iff_left (finite_completion C)]

#print axioms majority_local
#print axioms pair_stage
#print axioms majority_stage
#print axioms MajorityClosed.small
#print axioms MajorityClosed.recovery
#print axioms pairs_complete
#print axioms pair_test

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
