import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalFieldUnits
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.RamificationAndResidueDegrees

/-! Normalized valuation scales by the ramification index under an algebra extension. -/

noncomputable section

namespace GroundTheory.LocalField

open ValuativeRel
open scoped WithZero

section Powers

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem ord_zpow {x : K} (hx : x ≠ 0) (k : ℤ) : ord (x ^ k) = k * ord x := by
  have h1 := normalizedValuation_eq_exp_ord (zpow_ne_zero k hx)
  rw [map_zpow₀, normalizedValuation_eq_exp_ord hx, ← WithZero.exp_zsmul, WithZero.exp_inj,
    smul_eq_mul] at h1
  linear_combination h1

theorem ord_pow {x : K} (hx : x ≠ 0) (k : ℕ) : ord (x ^ k) = k * ord x := by
  simpa using ord_zpow hx k

@[simp]
theorem ord_zero : ord (0 : K) = 0 := by
  simp [ord]

theorem ord_unitsOfIntProd {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (n : Multiplicative ℤ)
    (u : 𝒪[K]ˣ) : ord ((unitsOfIntProd hϖ (n, u) : Kˣ) : K) = n.toAdd := by
  simp [ord, normalizedValuation_unitsOfIntProd]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in

theorem unitsOfIntProd_eq {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (n : Multiplicative ℤ)
    (u : 𝒪[K]ˣ) : unitsOfIntProd hϖ (n, u) = uniformizerUnit hϖ ^ n.toAdd * unitsIncl K u := by
  simp [unitsOfIntProd, zpowersHom_apply]

end Powers

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L]

theorem ord_algebraMap_uniformizer {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    ord (algebraMap K L (ϖ : K)) = ramificationIndex K L := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have h := map_maximalIdeal K L
  rw [hϖ.maximalIdeal_eq, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u, hu⟩ := h.symm
  have h2 : algebraMap K L (ϖ : K) = (π : L) ^ ramificationIndex K L * ((u : 𝒪[L]) : L) := by
    rw [← coe_algebraMap_integer, ← hu]
    push_cast
    rfl
  have hπ0 : (π : L) ≠ 0 := by exact_mod_cast hπ.ne_zero
  rw [h2, ord_mul (pow_ne_zero _ hπ0) (by simp), ord_pow hπ0, ord_uniformizer hπ, ord_unit]
  simp

theorem ord_algebraMap (a : K) : ord (algebraMap K L a) = ramificationIndex K L * ord a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [ord]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨⟨n, u⟩, hx⟩ := (unitsOfIntProd_bijective hϖ).2 (Units.mk0 a ha)
  have ha' : a = (ϖ : K) ^ n.toAdd * ((u : 𝒪[K]) : K) := by
    rw [← coe_unitsOfIntProd hϖ, hx, Units.val_mk0]
  have hϖ0 : (ϖ : K) ≠ 0 := by exact_mod_cast hϖ.ne_zero
  have hϖL : algebraMap K L (ϖ : K) ≠ 0 := by simpa using hϖ0
  have hu : algebraMap K L ((u : 𝒪[K]) : K) =
      (((Units.map (algebraMap 𝒪[K] 𝒪[L]).toMonoidHom u : 𝒪[L]ˣ) : 𝒪[L]) : L) := rfl
  rw [ha', map_mul, map_zpow₀, ord_mul (zpow_ne_zero _ hϖL) (by rw [hu]; simp), ord_zpow hϖL,
    ord_algebraMap_uniformizer K L hϖ, hu, ord_unit, ord_mul (zpow_ne_zero _ hϖ0) (by simp),
    ord_zpow hϖ0, ord_uniformizer hϖ, ord_unit]
  ring

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.ord_algebraMap
