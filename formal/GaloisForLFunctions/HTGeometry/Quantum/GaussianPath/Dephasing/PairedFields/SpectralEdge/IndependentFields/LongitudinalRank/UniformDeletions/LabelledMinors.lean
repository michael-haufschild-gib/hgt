import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Elimination.DistinctLabels
import GaloisForLFunctions.HTGeometry.LinearIndependenceMinorTransfer
import GaloisForLFunctions.HTGeometry.RationalRankHyperplaneAvoidance

/-! # A label-independent polynomial test for full response rank -/

open Matrix MvPolynomial Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
open SpectralJets
noncomputable section
variable {I J ι : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype ι] {D : ℕ}

/-- Select one linear combination of maximal minors that is nonzero for
every labeling of the witness spectrum. Eliminating the root labels then
gives a polynomial in the physical parameters alone. -/
theorem labelled_rank_certificate (M : Matrix (Fin D) (Fin D) (MvPolynomial ι ℂ))
    (A : Matrix I J (MvPolynomial (RootVariables ι D) ℂ))
    (x₀ : ι→ℂ) (E₀ : Fin D→ℂ) (hi : Function.Injective E₀)
    (htr : ∀ n : ℕ, eval x₀ (M^n).trace=∑ j, E₀ j^n)
    (hw : ∀ σ : Equiv.Perm (Fin D), LinearIndependent ℂ (A.map (eval (assignRoots x₀ D (E₀ ∘ σ))))) :
    ∃ p : MvPolynomial ι ℂ, eval x₀ p≠0 ∧ ∀ (x : ι→ℂ) (E : Fin D→ℂ), Function.Injective E →
      (∀ n : ℕ, eval x (M^n).trace=∑ j, E j^n) → eval x p≠0 →
      LinearIndependent ℂ (A.map (eval (assignRoots x D E))) := by
  classical
  let minor (k : I→J) := (A.submatrix id k).det
  let a (σ : Equiv.Perm (Fin D)) (k : I→J) := eval (assignRoots x₀ D (E₀ ∘ σ)) (minor k)
  have map_minor (z : RootVariables ι D→ℂ) (k : I→J) :
      eval z (minor k)=((A.map (eval z)).submatrix id k).det := RingHom.map_det .. 
  let f (σ : Equiv.Perm (Fin D)) : ((I→J)→ℂ) →ₗ[ℂ] ℂ :=
    ∑ k, a σ k • LinearMap.proj k
  have hf (σ : Equiv.Perm (Fin D)) : f σ≠0 := by
    obtain ⟨k,_,hk⟩ := exists_injective_det_submatrix_ne_zero (hw σ)
    have hne : a σ k≠0 := (map_minor _ k).symm ▸ hk
    intro hz
    have hh := LinearMap.congr_fun hz (Pi.single k (1:ℂ))
    apply hne
    simpa [f,LinearMap.sum_apply,Pi.single_apply] using hh
  obtain ⟨α,hα⟩ := exists_forall_mem_apply_ne_zero f univ (fun σ _ => hf σ)
  let q := ∑ k, C (α k)*minor k
  let p := eliminateLabels M q
  refine ⟨p,?_,?_⟩
  · intro hp
    obtain ⟨σ,hσ⟩ := (eval_eliminateLabels_eq_zero_iff M x₀ E₀ hi htr q).mp hp
    apply hα σ (mem_univ _)
    simpa only [f,a,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,
      q,map_sum,map_mul,eval_C,mul_comm] using hσ
  · intro x E hE ht hp
    by_contra hn
    have hzero (k : I→J) : eval (assignRoots x D E) (minor k)=0 := by
      by_contra h
      exact hn (linearIndependent_rows_of_det_submatrix_ne_zero (s:=k) (map_minor _ k ▸ h))
    apply hp
    apply (eval_eliminateLabels_eq_zero_iff M x E hE ht q).mpr
    refine ⟨Equiv.refl _,?_⟩
    change eval (assignRoots x D E) q=0
    simp only [q,map_sum,map_mul,hzero,mul_zero,sum_const_zero]

#print axioms labelled_rank_certificate
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
