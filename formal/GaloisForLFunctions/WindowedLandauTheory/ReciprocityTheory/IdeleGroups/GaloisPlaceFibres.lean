import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalIdeleActions
import GaloisForLFunctions.RHTower.Artin.TheHerbrandQuotientOfTheSUnits
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-! The places over each base place form one Galois orbit. Their
stabilizers agree with the usual decomposition subgroups. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GaloisForLFunctions
open scoped Pointwise

attribute [local instance] primeMulAction

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem nonempty_finitePlacesAbove (v : HeightOneSpectrum (𝓞 K)) :
    Nonempty (finitePlacesAbove L v) := by
  classical
  by_contra h
  letI := not_nonempty_iff.mp h
  have he := sum_finiteCompletion_finrank L v
  rw [Finset.univ_eq_empty, Finset.sum_empty] at he
  exact (Module.finrank_pos (R := K) (M := L)).ne' he.symm

theorem nonempty_infinitePlacesAbove (v : InfinitePlace K) :
    Nonempty (infinitePlacesAbove L v) := by
  classical
  by_contra h
  letI := not_nonempty_iff.mp h
  have he := sum_infiniteCompletion_finrank L v
  rw [Finset.univ_eq_empty, Finset.sum_empty] at he
  exact (Module.finrank_pos (R := K) (M := L)).ne' he.symm

theorem comapFinitePlace_eq_inv_smul (σ : Gal(L/K)) (w : HeightOneSpectrum (𝓞 L)) :
    comapFinitePlace σ w = σ⁻¹ • w := by
  apply HeightOneSpectrum.ext
  ext a
  change RingOfIntegers.mapRingHom σ.toRingHom a ∈ w.asIdeal ↔
    (σ⁻¹)⁻¹ • a ∈ w.asIdeal
  rw [inv_inv]
  rfl

theorem comapInfinitePlace_eq_inv_smul (σ : Gal(L/K)) (w : InfinitePlace L) :
    w.comap σ.toRingHom = σ⁻¹ • w := by
  ext a
  rw [InfinitePlace.comap_apply, InfinitePlace.smul_apply]
  rfl

theorem valued_finiteConjugateMap (σ : Gal(L/K)) (w : HeightOneSpectrum (𝓞 L))
    (x : (comapFinitePlace σ w).adicCompletion L) :
    Valued.v (finiteConjugateMap σ w x) = Valued.v x := by
  by_cases hx : x = 0
  · simp [hx]
  have hV : Valued.v x ≠ 0 := by simpa using hx
  have hW : Valued.v (finiteConjugateMap σ w x) ≠ 0 := by
    simpa using (map_ne_zero_iff _ (finiteConjugateMap σ w).injective).mpr hx
  have h₁ := Valued.locally_const hV
  have h₂ := (continuous_finiteConjugateMap σ w).continuousAt.preimage_mem_nhds (Valued.locally_const hW)
  let u := comapFinitePlace σ w
  obtain ⟨b, hb₁, hb₂⟩ := (HeightOneSpectrum.denseRange_algebraMap L u).mem_nhds
    (Filter.inter_mem h₁ h₂)
  simp only [Set.mem_preimage] at hb₁ hb₂
  rw [← hb₁, ← hb₂, finiteConjugateMap_algebraMap]
  erw [valuedAdicCompletion_eq_valuation' w, valuedAdicCompletion_eq_valuation' u]
  rw [show u = σ⁻¹ • w from comapFinitePlace_eq_inv_smul σ w, prime_smul_valuation, inv_inv]
  rfl

scoped instance finitePlacesAboveAction (v : HeightOneSpectrum (𝓞 K)) :
    MulAction Gal(L/K) (finitePlacesAbove L v) where
  smul σ w := finiteConjugatePlace v σ⁻¹ w
  one_smul w := Subtype.ext (by
    change comapFinitePlace (1 : Gal(L/K))⁻¹ w.val = w.val
    rw [comapFinitePlace_eq_inv_smul, inv_inv, one_smul])
  mul_smul σ τ w := Subtype.ext (by
    change comapFinitePlace (σ * τ)⁻¹ w.val =
      comapFinitePlace σ⁻¹ (comapFinitePlace τ⁻¹ w.val)
    simp only [comapFinitePlace_eq_inv_smul, inv_inv, mul_smul])

scoped instance infinitePlacesAboveAction (v : InfinitePlace K) :
    MulAction Gal(L/K) (infinitePlacesAbove L v) where
  smul σ w := infiniteConjugatePlace v σ⁻¹ w
  one_smul w := Subtype.ext (by
    change w.val.comap ((1 : Gal(L/K))⁻¹).toRingHom = w.val
    rw [comapInfinitePlace_eq_inv_smul, inv_inv, one_smul])
  mul_smul σ τ w := Subtype.ext (by
    change w.val.comap ((σ * τ)⁻¹).toRingHom =
      (w.val.comap (τ⁻¹).toRingHom).comap (σ⁻¹).toRingHom
    simp only [comapInfinitePlace_eq_inv_smul, inv_inv, mul_smul])

theorem coe_smul_finitePlacesAbove (v : HeightOneSpectrum (𝓞 K)) (σ : Gal(L/K))
    (w : finitePlacesAbove L v) : (σ • w).val = σ • w.val :=
  (comapFinitePlace_eq_inv_smul σ⁻¹ w.val).trans (by rw [inv_inv])

theorem coe_smul_infinitePlacesAbove (v : InfinitePlace K) (σ : Gal(L/K))
    (w : infinitePlacesAbove L v) : (σ • w).val = σ • w.val :=
  (comapInfinitePlace_eq_inv_smul σ⁻¹ w.val).trans (by rw [inv_inv])

theorem mem_finiteStabilizer_iff (v : HeightOneSpectrum (𝓞 K)) (w : finitePlacesAbove L v)
    (σ : Gal(L/K)) :
    σ ∈ MulAction.stabilizer Gal(L/K) w.val.asIdeal ↔ σ • w = w := by
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, coe_smul_finitePlacesAbove,
    HeightOneSpectrum.ext_iff]
  have h : (σ • w.val).asIdeal = σ • w.val.asIdeal := by
    ext a
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  rw [h]

theorem mem_infiniteStabilizer_iff (v : InfinitePlace K) (w : infinitePlacesAbove L v)
    (σ : Gal(L/K)) :
    σ ∈ MulAction.stabilizer Gal(L/K) w.val ↔ σ • w = w := by
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, coe_smul_infinitePlacesAbove]

variable [IsGalois K L]

scoped instance finitePlacesAbove_pretransitive (v : HeightOneSpectrum (𝓞 K)) :
    MulAction.IsPretransitive Gal(L/K) (finitePlacesAbove L v) where
  exists_smul_eq w u := by
    letI := w.val.isPrime
    letI := u.val.isPrime
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.val.asIdeal
      u.val.asIdeal Gal(L/K)
    refine ⟨σ, Subtype.ext ((coe_smul_finitePlacesAbove v σ w).trans ?_)⟩
    apply HeightOneSpectrum.ext
    ext a
    rw [← hσ, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl

scoped instance infinitePlacesAbove_pretransitive (v : InfinitePlace K) :
    MulAction.IsPretransitive Gal(L/K) (infinitePlacesAbove L v) where
  exists_smul_eq w u := by
    have hw := InfinitePlace.LiesOver.comap_eq w.val v
    have hu := InfinitePlace.LiesOver.comap_eq u.val v
    obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (hw.trans hu.symm)
    exact ⟨σ, Subtype.ext ((coe_smul_infinitePlacesAbove v σ w).trans hσ)⟩

end GlobalTheory.Reciprocity
