import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicDualExactness

/-! A dual functional is divisible by the prime when it vanishes on
the prime torsion of the original module. -/

open WindowedLandauTheory.GaloisCohomology UpperTheory.V.Tower

theorem UpperTheory.V.PropA.dualDiv (l : ℕ) [Fact l.Prime] (D : Type) [AddCommGroup D]
    [Module ℤ_[l] D] (x : D →ₗ[ℤ_[l]] QZ l) (hx : ∀ d : D, (l : ℤ_[l]) • d = 0 → x d = 0) :
    ∃ y : D →ₗ[ℤ_[l]] QZ l, x = (l : ℤ_[l]) • y := by
  let μ : D →ₗ[ℤ_[l]] D := (l : ℤ_[l]) • LinearMap.id
  have hm : x ∈ LinearMap.ker (LinearMap.lcomp ℤ_[l] (QZ l) (LinearMap.ker μ).subtype) := by
    apply LinearMap.mem_ker.mpr
    ext d
    exact hx d.val ((LinearMap.mem_ker.mp d.property) : (l : ℤ_[l]) • d.val = 0)
  rw [← (dualKer l D D μ).1] at hm
  obtain ⟨y, hy⟩ := hm
  refine ⟨y, LinearMap.ext fun d => ?_⟩
  have hd := LinearMap.congr_fun hy d
  change y ((l : ℤ_[l]) • d) = x d at hd
  rw [map_smul] at hd
  exact hd.symm

#print axioms UpperTheory.V.PropA.dualDiv
