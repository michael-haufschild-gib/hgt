import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.Global
import GaloisForLFunctions.HTGeometry.ValuationSubringInertiaDictionary

/-! Inertia above the divisors of a nonzero integer forms a compact
subset of the absolute Galois group. The same holds for decomposition
groups. At each finite place the group is a conjugate of a fixed one. -/

noncomputable section

open NumberField IsDedekindDomain WindowedLandauTheory.ConjugateSelfDual
open GaloisForLFunctions.HTGeometry.ValuationInertia
open scoped Pointwise

namespace ReciprocityTheory.Gal

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

theorem exists_placeOver_of_natCast_lt_one (A : ValuationSubring Ω)
    {N : ℕ} (hN : N ≠ 0) (hA : A.valuation (N : Ω) < 1) :
    ∃ v : HeightOneSpectrum (𝓞 F), IsPlaceOver A v ∧ (N : 𝓞 F) ∈ v.asIdeal := by
  let j : 𝓞 F →+* Ω := (algebraMap F Ω).comp (algebraMap (𝓞 F) F)
  have hj : ∀ x : 𝓞 F, j x ∈ A := fun x =>
    mem_of_isIntegral_int A (IsIntegral.map (Algebra.ofId F Ω) x.isIntegral_coe)
  let f := j.codRestrict A.toSubring hj
  let P := (IsLocalRing.maximalIdeal A).comap f
  have hP (x : 𝓞 F) : A.valuation (j x) < 1 ↔ x ∈ P :=
    (A.valuation_lt_one_iff (f x)).symm
  have hmem : (N : 𝓞 F) ∈ P := (hP _).mp (by simpa only [j, map_natCast, RingHom.comp_apply] using hA)
  have hne : P ≠ ⊥ := fun h => hN (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp (h ▸ hmem)))
  exact ⟨⟨P, inferInstanceAs ((IsLocalRing.maximalIdeal A).comap f).IsPrime, hne⟩, hP, hmem⟩

theorem valuation_smul_apply_lt_one_iff (A : ValuationSubring Ω) (g : G F Ω) (x : Ω) :
    (g • A).valuation (g x) < 1 ↔ A.valuation x < 1 := by
  rw [valuation_lt_one_iff', valuation_lt_one_iff', ← map_inv₀ g, EmbeddingLike.map_eq_zero_iff]
  change ((g • x ∈ g • A) ∧ (x = 0 ∨ g • x⁻¹ ∉ g • A)) ↔ _
  rw [ValuationSubring.smul_mem_pointwise_smul_iff, ValuationSubring.smul_mem_pointwise_smul_iff]

private theorem conjugate_Dec_smul (A : ValuationSubring Ω) (g σ : G F Ω) (hσ : σ ∈ Dec (F := F) A) :
    g * σ * g⁻¹ ∈ Dec (F := F) (g • A) := by
  apply mem_Dec.mpr
  rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one, mul_smul, mem_Dec.mp hσ]

theorem conjugate_Ine_smul (A : ValuationSubring Ω) (g σ : G F Ω) (hσ : σ ∈ Ine (F := F) A) :
    g * σ * g⁻¹ ∈ Ine (F := F) (g • A) := by
  refine ⟨conjugate_Dec_smul A g σ hσ.1, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := g.surjective y
  have hx : A.valuation x ≤ 1 := by
    rw [A.valuation_le_one_iff]
    exact ValuationSubring.smul_mem_pointwise_smul_iff.mp (((g • A).valuation_le_one_iff _).mp hy)
  have he : (g * σ * g⁻¹) (g x) - g x = g (σ x - x) := by
    rw [map_sub, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    change g (σ (g.symm (g x))) - g x = _
    rw [g.symm_apply_apply]
  rw [he, valuation_smul_apply_lt_one_iff]
  exact hσ.2 _ hx

private theorem isCompact_valuationGroup_at_divisors {N : ℕ} (hN : N ≠ 0)
    (H : ValuationSubring Ω → Set (G F Ω)) (hclosed : ∀ A, IsClosed (H A))
    (hconj : ∀ A (g σ : G F Ω), σ ∈ H A → g * σ * g⁻¹ ∈ H (g • A)) :
    IsCompact {σ : G F Ω | ∃ A : ValuationSubring Ω, A.valuation (N : Ω) < 1 ∧ σ ∈ H A} := by
  let S : Set (HeightOneSpectrum (𝓞 F)) := {v | (N : 𝓞 F) ∈ v.asIdeal}
  have hS : S.Finite := (Ideal.finite_factors (I := Ideal.span {(N : 𝓞 F)}) (by simpa using hN)).subset
    fun _ hv => Ideal.dvd_span_singleton.mpr hv
  let T (v : HeightOneSpectrum (𝓞 F)) : Set (G F Ω) :=
    (fun z : G F Ω × G F Ω => z.1 * z.2 * z.1⁻¹) '' (Set.univ ×ˢ H (placeOf Ω v))
  have hT (v : HeightOneSpectrum (𝓞 F)) : IsCompact (T v) :=
    (isCompact_univ.prod (hclosed (placeOf Ω v)).isCompact).image (by fun_prop)
  have he : {σ : G F Ω | ∃ A : ValuationSubring Ω, A.valuation (N : Ω) < 1 ∧ σ ∈ H A} =
      ⋃ v ∈ S, T v := by
    ext σ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨A, hA, hσ⟩
      obtain ⟨v, hAv, hv⟩ := exists_placeOver_of_natCast_lt_one (F := F) A hN hA
      obtain ⟨g, hg⟩ := exists_smul_eq_of_isPlaceOver (F := F) (isPlaceOver_placeOf Ω v) hAv
      refine ⟨v, hv, ⟨(g, g⁻¹ * σ * g), ⟨trivial, ?_⟩, by simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]⟩⟩
      have ht := hconj A g⁻¹ σ hσ
      rwa [← hg, inv_smul_smul, inv_inv] at ht
    · rintro ⟨v, hv, ⟨⟨g, τ⟩, ⟨_, hτ⟩, rfl⟩⟩
      refine ⟨g • placeOf Ω v, ?_, hconj _ _ _ hτ⟩
      rw [← map_natCast g N, valuation_smul_apply_lt_one_iff]
      have hcast : algebraMap F Ω ((N : 𝓞 F) : F) = (N : Ω) := by simp
      rw [← hcast]
      exact (isPlaceOver_placeOf Ω v (N : 𝓞 F)).mpr hv
  rw [he]
  exact hS.isCompact_biUnion fun v _ => hT v

theorem isCompact_inertia_at_divisors {N : ℕ} (hN : N ≠ 0) :
    IsCompact {σ : G F Ω | ∃ A : ValuationSubring Ω, A.valuation (N : Ω) < 1 ∧ σ ∈ Ine (F := F) A} :=
  isCompact_valuationGroup_at_divisors hN (fun A => (Ine (F := F) A : Set (G F Ω))) isClosed_Ine conjugate_Ine_smul

theorem isCompact_decomposition_at_divisors {N : ℕ} (hN : N ≠ 0) :
    IsCompact {σ : G F Ω | ∃ A : ValuationSubring Ω, A.valuation (N : Ω) < 1 ∧ σ ∈ Dec (F := F) A} :=
  isCompact_valuationGroup_at_divisors hN (fun A => (Dec (F := F) A : Set (G F Ω))) isClosed_Dec conjugate_Dec_smul

end ReciprocityTheory.Gal

#print axioms ReciprocityTheory.Gal.isCompact_inertia_at_divisors
#print axioms ReciprocityTheory.Gal.isCompact_decomposition_at_divisors
