import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.FreeCoordinates
import GaloisForLFunctions.HTGeometry.TorusMonomialIndependence

/-! # A free phase character cannot be canceled by a step eigenfrequency -/

open Finset
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
noncomputable section

/-- If a Laurent monomial in the independent coordinates belongs to the
step field, clearing denominators gives a polynomial identity. Evaluating
at the all-ones point first forces its constant value to equal one. -/
theorem character_in_field {I : Type} [Fintype I] (F : IntermediateField ℚ ℂ)
    (p : I → ℂ) (hp : AlgebraicIndependent F p) (m : I → ℤ)
    (hm : (∏ i, p i^m i)∈F) : m=0 := by
  classical
  let c : F := ⟨_,hm⟩
  have hn (i : I) : p i≠0 := fun h => (hp.transcendental i) (h ▸ isAlgebraic_zero)
  let pos (i : I) := (m i).toNat
  let neg (i : I) := (-(m i)).toNat
  have hsplit (i : I) : p i^m i=p i^pos i/p i^neg i := by
    rw [←zpow_natCast,←zpow_natCast,←zpow_sub₀ (hn i)]
    congr 1
    dsimp only [pos,neg]
    omega
  have hval : (∏ i, p i^pos i)=(c:ℂ)*∏ i, p i^neg i := by
    apply (div_eq_iff (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hn i))).mp
    rw [←Finset.prod_div_distrib]
    exact prod_congr rfl fun i _ => (hsplit i).symm
  let P (n : I → ℕ) : MvPolynomial I F := ∏ i, MvPolynomial.X i^n i
  have hpoly : P pos=MvPolynomial.C c*P neg := by
    apply hp
    simpa only [P,map_prod,map_pow,MvPolynomial.aeval_X,map_mul,MvPolynomial.aeval_C,
      IntermediateField.algebraMap_apply] using hval
  have hc := congrArg (MvPolynomial.eval (fun _ : I => (1:F))) hpoly
  have hc' : (1:F)=c := by simpa [P] using hc
  apply prod_zpow_eq_one_iff hp
  exact congrArg Subtype.val hc'.symm

/-- Every Fourier moment with a nonzero free exponent has nonunit
joint frequency, including arbitrary integer exponents on step modes. -/
theorem mixed_frequency_ne_one {I J : Type} [Fintype I] [Fintype J]
    (F : IntermediateField ℚ ℂ) (p : I → ℂ) (hp : AlgebraicIndependent F p)
    (y : J → ℂ) (hy : ∀ j, y j∈F) (m : I → ℤ) (hm : m≠0) (n : J → ℤ) :
    (∏ i, p i^m i)*(∏ j, y j^n j)≠1 := by
  intro he
  have hY : (∏ j, y j^n j)∈F := F.prod_mem fun j _ => F.pow_mem (hy j) (n j)
  have hn : (∏ j, y j^n j)≠0 := by intro h; rw [h,mul_zero] at he; exact zero_ne_one he
  have hh : (∏ i, p i^m i)=1/(∏ j, y j^n j) := (eq_div_iff hn).mpr he
  apply hm (character_in_field F p hp m ?_)
  rw [hh]
  exact F.div_mem F.one_mem hY

#print axioms mixed_frequency_ne_one
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
