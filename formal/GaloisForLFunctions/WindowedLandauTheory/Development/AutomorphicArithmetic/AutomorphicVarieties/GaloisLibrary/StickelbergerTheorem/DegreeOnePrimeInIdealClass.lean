import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.DegreeOnePrimeInRayClass

/-! The degree-one prime theorem for ray classes gives prime representatives of ordinary ideal classes. -/

noncomputable section

open NumberField IsDedekindDomain GaloisForLFunctions.HeckeLFunctions
open scoped nonZeroDivisors

namespace UpperTheory.V.Stick

def primeCl {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

theorem degOne (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) (c : ClassGroup (𝓞 K)) :
    ∃ v : HeightOneSpectrum (𝓞 K), v ∉ S ∧ (Ideal.absNorm v.asIdeal).Prime ∧ primeCl v = c := by
  let m := trivialModulus K
  obtain ⟨d, hd⟩ := toClassGroup_surjective m c
  obtain ⟨v, hv, hprime, hm, hc⟩ := exists_degree_one_prime_in_ray_class m d S hS
  refine ⟨v, hv, hprime, ?_⟩
  rw [← hd, ← hc, toClassGroup_rayClass]
  exact (ClassGroup.mk_mk0 K _).symm

end UpperTheory.V.Stick

#print axioms UpperTheory.V.Stick.degOne
