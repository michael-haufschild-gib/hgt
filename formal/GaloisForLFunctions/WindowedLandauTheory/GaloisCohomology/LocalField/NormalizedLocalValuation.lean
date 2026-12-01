import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.ValuativeExtension

/-! A uniformizer has normalized valuation one, and normalized valuation is additive on nonzero products. -/

namespace GroundTheory.LocalField

open ValuativeRel IsLocalRing
open scoped WithZero

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

section Uniformizer

variable {K}

theorem mem_maximalIdeal_pow_iff {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {n : ℕ} {x : 𝒪[K]} :
    x ∈ 𝓂[K] ^ n ↔ ϖ ^ n ∣ x := by
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem mem_maximalIdeal_iff_dvd {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {x : 𝒪[K]} :
    x ∈ 𝓂[K] ↔ ϖ ∣ x := by
  simpa using mem_maximalIdeal_pow_iff hϖ (n := 1) (x := x)

theorem uniformizer_mem_maximalIdeal {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) : ϖ ∈ 𝓂[K] :=
  (mem_maximalIdeal_iff_dvd hϖ).mpr dvd_rfl

theorem residue_uniformizer {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) : residue 𝒪[K] ϖ = 0 :=
  (residue_eq_zero_iff _).mpr (uniformizer_mem_maximalIdeal hϖ)

end Uniformizer

section Valuation

noncomputable def normalizedValuation : Valuation K ℤᵐ⁰ :=
  (valuation K).map
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toMulEquiv.toMonoidWithZeroHom
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toOrderIso.monotone

variable {K}

theorem normalizedValuation_apply (x : K) :
    normalizedValuation K x = IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K x) := by
  simp [normalizedValuation, Valuation.map_apply]

theorem normalizedValuation_le_iff {x y : K} :
    normalizedValuation K x ≤ normalizedValuation K y ↔ valuation K x ≤ valuation K y := by
  rw [normalizedValuation_apply, normalizedValuation_apply]
  exact map_le_map_iff _

theorem normalizedValuation_lt_iff {x y : K} :
    normalizedValuation K x < normalizedValuation K y ↔ valuation K x < valuation K y := by
  rw [normalizedValuation_apply, normalizedValuation_apply]
  exact map_lt_map_iff _

theorem normalizedValuation_eq_iff {x y : K} :
    normalizedValuation K x = normalizedValuation K y ↔ valuation K x = valuation K y := by
  rw [normalizedValuation_apply, normalizedValuation_apply]
  exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective.eq_iff

theorem normalizedValuation_le_one_iff {x : K} :
    normalizedValuation K x ≤ 1 ↔ x ∈ 𝒪[K] := by
  rw [← map_one (normalizedValuation K), normalizedValuation_le_iff, map_one]
  exact (Valuation.mem_integer_iff _ _).symm

theorem valuation_unit (u : 𝒪[K]ˣ) : valuation K ((u : 𝒪[K]) : K) = 1 :=
  (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mp u.isUnit

theorem normalizedValuation_unit (u : 𝒪[K]ˣ) : normalizedValuation K ((u : 𝒪[K]) : K) = 1 := by
  rw [← map_one (normalizedValuation K), normalizedValuation_eq_iff, map_one]
  exact valuation_unit u

theorem valuation_lt_one_of_mem_maximalIdeal {x : 𝒪[K]} (hx : x ∈ 𝓂[K]) :
    valuation K (x : K) < 1 := by
  refine lt_of_le_of_ne x.2 fun h ↦ ?_
  exact (IsLocalRing.mem_maximalIdeal x).mp hx
    ((Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mpr h)

theorem normalizedValuation_uniformizer {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    normalizedValuation K ϖ = WithZero.exp (-1) := by
  have hne : normalizedValuation K ϖ ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact_mod_cast hϖ.ne_zero
  have hlt : normalizedValuation K ϖ < 1 := by
    rw [← map_one (normalizedValuation K), normalizedValuation_lt_iff, map_one]
    exact valuation_lt_one_of_mem_maximalIdeal (uniformizer_mem_maximalIdeal hϖ)
  obtain ⟨y, hy⟩ : ∃ y : K, normalizedValuation K y = WithZero.exp (-1) := by
    obtain ⟨y, hy⟩ := ValuativeRel.valuation_surjective
      ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).symm (WithZero.exp (-1)))
    exact ⟨y, by rw [normalizedValuation_apply, hy]; simp⟩
  have hexp : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hy1 : valuation K y < 1 := by
    rw [← map_one (valuation K), ← normalizedValuation_lt_iff, map_one, hy]; exact hexp
  have hymem : (⟨y, hy1.le⟩ : 𝒪[K]) ∈ 𝓂[K] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one]
    exact hy1.ne
  have hyϖ : valuation K y ≤ valuation K ϖ := by
    obtain ⟨u, hu⟩ := (mem_maximalIdeal_iff_dvd hϖ).1 hymem
    have he : y = (ϖ : K) * (u : K) := congrArg Subtype.val hu
    rw [he, map_mul]
    have hu₀ := (Valuation.mem_integer_iff (valuation K) (u : K)).1 u.2
    simpa only [mul_one] using mul_le_mul_left' hu₀ (valuation K (ϖ : K))
  rw [← normalizedValuation_le_iff, hy] at hyϖ
  rw [← WithZero.exp_log hne] at hyϖ hlt ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
  rw [WithZero.exp_le_exp] at hyϖ
  congr 1
  omega

noncomputable def ord (x : K) : ℤ := -WithZero.log (normalizedValuation K x)

theorem normalizedValuation_eq_exp_ord {x : K} (hx : x ≠ 0) :
    normalizedValuation K x = WithZero.exp (-ord x) := by
  rw [ord, neg_neg, WithZero.exp_log]
  simpa using hx

theorem ord_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : ord (x * y) = ord x + ord y := by
  simp [ord, WithZero.log_mul, hx, hy]; ring

theorem ord_uniformizer {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) : ord (ϖ : K) = 1 := by
  simp [ord, normalizedValuation_uniformizer hϖ]

theorem ord_unit (u : 𝒪[K]ˣ) : ord ((u : 𝒪[K]) : K) = 0 := by
  simp [ord, normalizedValuation_unit u]

end Valuation

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.ord_uniformizer
