import GaloisForLFunctions.HTGeometry.Distinctions.PositiveMatrices

/-!
# Product distributions are forced by stability

A population which is unchanged by independent completion of
every region factors across every cut. Conversely factorization
alone gives the entire composition rule.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [CommRing R] {w v μ ν : Set I → R}
  {p q : (Set I → R) → Set I → R} {F : Set I → (Set I → R) → Set I → R}

def Factors (μ : Set I → R) := ∀ A B T, mass μ B T = mass μ (B \ A) T * mass μ (A ∩ B) T

theorem factors_iff : Factors μ ↔ ∀ A, mix μ A μ = μ := by
  constructor
  · intro p A
    funext T
    exact ((mass_full _ T).symm.trans (mass_mix _ _ _ _ _)).trans
      ((p A Set.univ T).symm.trans (mass_full μ T))
  intro p A B T
  exact (congrArg (fun z => mass z B T) (p A).symm).trans (mass_mix _ _ _ _ _)

theorem Factors.mix_comp (p : Factors μ) (A B : Set I) (w : Set I → R) :
    mix μ A (mix μ B w) = mix μ (A ∩ B) w := by
  funext T
  have h := p A (A ∩ B)ᶜ T
  have e : (A ∩ B)ᶜ \ A = Aᶜ := by
    ext i; simp only [Set.mem_sdiff,Set.mem_compl_iff,Set.mem_inter_iff]; tauto
  have l : A ∩ (A ∩ B)ᶜ = A \ B := by
    ext i; simp only [Set.mem_sdiff,Set.mem_compl_iff,Set.mem_inter_iff]; tauto
  rw [e,l] at h
  rw [mix_at,mass_mix,mix_at,h,mul_assoc,Set.inter_comm B A]

variable [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
theorem mix_empty (s : S ∈ C) (a : Noise C ∅ μ) : Supported C μ := by
  intro o n
  by_contra t
  have h := a.2.2 _ t S s
  apply n
  simpa [patch] using h

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem empty_value (μ : Set I → R) (S : Set I) : mix μ ∅ (pointMass S 1) = μ := by
  funext T
  rw [mix_at,Set.compl_empty,mass_full,mass_empty,point_empty,mul_one]

def Prior (C : Set (Set I)) (μ : Set I → R) :=
  Positive μ ∧ moment μ ∅ = 1 ∧ (∀ o, μ o ≠ 0 → Center C o) ∧ Factors μ

def Random (C : Set (Set I)) (F : Set I → (Set I → R) → Set I → R) :=
  Stable C F ∧ ∀ A, ByMatrix C (F A) ∧ PositiveErase C A (F A)

omit [IsStrictOrderedRing R] in
theorem Prior.noise (h : Prior C μ) (A : Set I) : Noise C A μ :=
  ⟨h.1,h.2.1,fun o t => h.2.2.1 o t A⟩

theorem Prior.random (h : Prior C μ) : Random C (mix μ) := by
  refine ⟨⟨fun A => mix_erases (h.noise A).2.2 h.2.1,fun A B l w _ => ?_⟩,
    fun A => of_noise (h.noise A)⟩
  rw [h.2.2.2.mix_comp,Set.inter_eq_self_of_subset_right l]

#print axioms factors_iff
#print axioms Factors.mix_comp
#print axioms mix_empty
#print axioms empty_value
#print axioms Prior.noise
#print axioms Prior.random

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
