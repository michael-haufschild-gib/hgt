import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.UnramifiedQuadraticNormUnits
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.IdelicNormSinglePlace
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.IdelicNormDivisor
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.LocalProductNormPowers

/-! In an unramified quadratic extension, the local norm on
integral units is onto. On all units its image is determined by the
residue degree divisibility of the valuation. -/

noncomputable section

open NumberField IsDedekindDomain GaloisForLFunctions
open scoped IsMulCommutative GlobalTheory.Reciprocity.AdicLiesOver NumberField.LiesOver

namespace GlobalTheory.Reciprocity

open IdeleGroup

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L]

local notation "G" => Gal(L/K)

local instance : CommGroup G :=
  IsCyclic.commGroup

local instance : Fintype G := Fintype.ofFinite _

theorem ramificationIdx_eq_one_of_trivial_inertia
    (v : HeightOneSpectrum (𝓞 K)) (w : finitePlacesAbove L v)
    (h : w.val.asIdeal.inertia G = ⊥) :
    w.val.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  letI := v.isMaximal
  letI : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  letI : Finite v.asIdeal.ResidueField :=
    Finite.of_surjective _ v.asIdeal.bijective_algebraMap_quotient_residueField.surjective
  have hc : Nat.card (w.val.asIdeal.inertia G) = Ideal.ramificationIdxIn v.asIdeal (𝓞 L) :=
    Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal w.val.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.val.asIdeal G, h, Subgroup.card_bot] at hc
  exact hc.symm

theorem exists_unit_norm_of_unramified_quadratic
    (v : HeightOneSpectrum (𝓞 K)) (w : finitePlacesAbove L v)
    (he : w.val.asIdeal.ramificationIdx (𝓞 K) = 1)
    (u : (v.adicCompletion K)ˣ) (hu : u ∈ unitsLevel v 0) :
    ∃ y : (w.val.adicCompletion L)ˣ, y ∈ unitsLevel w.val 0 ∧
      Units.map (Algebra.norm (v.adicCompletion K)) y = u := by
  let A := v.adicCompletion K
  let B := w.val.adicCompletion L
  let d := Module.finrank A B
  have hle : d ≤ 2 := by
    have hgal : Nat.card G = 2 := by
      rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
    change Module.finrank A B ≤ 2
    rw [← IsGalois.card_aut_eq_finrank A B,
      ← Nat.card_congr (decompositionMulEquiv v w.val).toEquiv, ← hgal]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hd : 0 < d := Module.finrank_pos
  rcases show d = 1 ∨ d = 2 by omega with hd₁ | hd₂
  · let y := Units.map (algebraMap A B).toMonoidHom u
    refine ⟨y, completedScalar_mem_unitsLevel_zero v w.val u hu, ?_⟩
    apply Units.ext
    change Algebra.norm A (algebraMap A B u.val) = u.val
    rw [Algebra.norm_algebraMap, show Module.finrank A B = 1 from hd₁, pow_one]
  · exact exists_integral_norm_unit_of_unramified_quadratic v w.val he hd₂ u hu

theorem ord_eq_zero_iff_localIntegralUnit (v : HeightOneSpectrum (𝓞 K)) (x : IdeleGroup K) :
    ord v x = 0 ↔ finiteProj v x ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
  rw [Submonoid.mem_units_iff, ← map_inv, coe_finiteProj, coe_finiteProj]
  exact ord_eq_zero_iff v x

def finiteUnitOrder (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (ord v (finiteEmbedding v u))
  map_one' := by change ord v (finiteEmbedding v 1) = 0; rw [map_one, ord_one]
  map_mul' u v' := by change ord v (finiteEmbedding v (u * v')) = _; rw [map_mul, ord_mul]; rfl

theorem exists_unramified_quadratic_local_norm_of_dvd_ord
    (v : HeightOneSpectrum (𝓞 K)) (w : finitePlacesAbove L v)
    (he : w.val.asIdeal.ramificationIdx (𝓞 K) = 1)
    (u : (v.adicCompletion K)ˣ)
    (hu : (w.val.asIdeal.inertiaDeg (𝓞 K) : ℤ) ∣ ord v (finiteEmbedding v u)) :
    ∃ y : (w.val.adicCompletion L)ˣ, Units.map (Algebra.norm (v.adicCompletion K)) y = u := by
  classical
  obtain ⟨m, hm⟩ := hu
  obtain ⟨j, hj⟩ := exists_ord_eq_ite w.val
  let a := finiteProj w.val j
  let b := a ^ m
  let N := Units.map (Algebra.norm (v.adicCompletion K) : w.val.adicCompletion L →* v.adicCompletion K)
  have ha : ord w.val (finiteEmbedding w.val a) = 1 := by
    change ord w.val (finiteEmbedding w.val (finiteProj w.val j)) = 1
    rw [ord_finiteEmbedding_self]
    change ord w.val j = 1
    exact (hj w.val).trans (if_pos rfl)
  have hz (x : (w.val.adicCompletion L)ˣ) :
      ord v (finiteEmbedding v (N x)) =
        (w.val.asIdeal.inertiaDeg (𝓞 K) : ℤ) * ord w.val (finiteEmbedding w.val x) := by
    rw [← ideleNorm_finiteEmbedding v w x, ord_ideleNorm, Finset.sum_eq_single w]
    · intro p _ hp
      rw [ord_finiteEmbedding_of_ne (fun ht => hp (Subtype.ext ht)), mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hB : ord v (finiteEmbedding v (N b)) = ord v (finiteEmbedding v u) := by
    have hb : ord w.val (finiteEmbedding w.val b) = m := by
      have h := congrArg Multiplicative.toAdd ((finiteUnitOrder w.val).map_zpow a m)
      change ord w.val (finiteEmbedding w.val b) = m • ord w.val (finiteEmbedding w.val a) at h
      simpa [ha, zsmul_eq_mul] using h
    rw [hz, hb, hm]
  have hunit : u / N b ∈ unitsLevel v 0 := by
    rw [unitsLevel_zero, ← finiteProj_finiteEmbedding v (u / N b), ← ord_eq_zero_iff_localIntegralUnit,
      map_div, div_eq_mul_inv, ord_mul, ord_inv, hB, add_neg_cancel]
  obtain ⟨y, -, hy⟩ := exists_unit_norm_of_unramified_quadratic v w he (u / N b) hunit
  exact ⟨y * b, by change N (y * b) = u; rw [map_mul, hy, div_mul_cancel]⟩

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.exists_unramified_quadratic_local_norm_of_dvd_ord
