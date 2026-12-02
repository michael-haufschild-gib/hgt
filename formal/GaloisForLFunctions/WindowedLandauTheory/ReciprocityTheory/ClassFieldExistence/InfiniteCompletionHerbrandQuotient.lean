import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionDecompositionGroup
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionNormSigns
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.ArchimedeanPowerIndex
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalCyclicHerbrandQuotient
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CyclicNormHilbert90

/-! At a complex place over a real place the local norm subgroup is
the positive units. In degree one the norm is surjective. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open GroundTheory.LocalField GroundTheory.Global
open scoped NumberField.LiesOver

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : InfinitePlace K) (w : infinitePlacesAbove L v)

private theorem normUnits_algebraMap (x : v.Completionˣ) :
    normUnits v.Completion w.val.Completion (Units.map (algebraMap v.Completion w.val.Completion) x) =
      x ^ Module.finrank v.Completion w.val.Completion := by
  apply Units.ext
  change Algebra.norm v.Completion (algebraMap v.Completion w.val.Completion x.val) =
    x.val ^ Module.finrank v.Completion w.val.Completion
  exact Algebra.norm_algebraMap x.val

private theorem range_infiniteNorm_eq_range_square (hv : v.IsReal) (hw : w.val.IsComplex) :
    (normUnits v.Completion w.val.Completion).range =
      (powMonoidHom 2 : v.Completionˣ →* v.Completionˣ).range := by
  have hdeg : Module.finrank v.Completion w.val.Completion = 2 :=
    finrank_eq_two_of_isRamified v (isRamified_iff.mpr
      ⟨hw, (InfinitePlace.LiesOver.comap_eq w.val v).symm ▸ hv⟩)
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact mem_range_power_infiniteCompletion v _ Nat.two_pos fun hv' =>
      realNormOfComplexCompletion_pos v w hv' hw b.ne_zero
  · rintro ⟨b, rfl⟩
    exact ⟨Units.map (algebraMap v.Completion w.val.Completion) b, by
      rw [normUnits_algebraMap v w, hdeg, powMonoidHom_apply]⟩

private theorem infiniteCompletion_square_index (hv : v.IsReal) :
    (powMonoidHom 2 : v.Completionˣ →* v.Completionˣ).range.index = 2 := by
  letI : HasEnoughRootsOfUnity K 2 :=
    ⟨⟨-1, IsPrimitiveRoot.neg_one 0 (by decide)⟩, inferInstance⟩
  have h := index_power_infiniteCompletion_mul_norm (n := 2) v
  have hn : ‖((2 : ℕ) : v.Completion)‖ = (2 : ℝ) := by
    change ‖(2 : v.Completion)‖ = (2 : ℝ)
    rw [← (isometry_extensionEmbedding v).norm_map_of_map_zero
      (map_zero _) (2 : v.Completion), map_ofNat]
    norm_num
  rw [hn, show v.mult = 1 by simp [InfinitePlace.mult, hv], pow_one] at h
  have h' : ((powMonoidHom 2 : v.Completionˣ →* v.Completionˣ).range.index : ℝ) = 2 := by
    norm_num at h
    linarith
  exact_mod_cast h'

theorem natCard_infiniteCompletion_normQuotient :
    Nat.card (v.Completionˣ ⧸ (normUnits v.Completion w.val.Completion).range) =
      Module.finrank v.Completion w.val.Completion := by
  change (normUnits v.Completion w.val.Completion).range.index = _
  by_cases h : w.val.IsUnramified K
  · have hdeg := finrank_eq_one_of_isUnramified v h
    have hs : Function.Surjective (normUnits v.Completion w.val.Completion) := fun x =>
      ⟨Units.map (algebraMap v.Completion w.val.Completion) x, by
        rw [normUnits_algebraMap v w, hdeg, pow_one]⟩
    rw [hdeg, MonoidHom.range_eq_top.mpr hs, Subgroup.index_top]
  · have hr := isRamified_iff.mpr (not_isUnramified_iff.mp h)
    obtain ⟨hw, hv⟩ := not_isUnramified_iff.mp h
    rw [InfinitePlace.LiesOver.comap_eq w.val v] at hv
    rw [finrank_eq_two_of_isRamified v hr, range_infiniteNorm_eq_range_square v w hv hw,
      infiniteCompletion_square_index v hv]

variable [IsGalois K L]

theorem cycHerbrand_infiniteUnits_eq_finrank {σ : Gal(w.val.Completion/v.Completion)}
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    cycHerbrand (Representation.ofMulDistribMulAction
      Gal(w.val.Completion/v.Completion) w.val.Completionˣ) σ =
      Module.finrank v.Completion w.val.Completion := by
  letI : IsGalois v.Completion w.val.Completion := isGalois_infiniteCompletion v w.val
  letI : IsCyclic Gal(w.val.Completion/v.Completion) :=
    ⟨⟨σ, fun g => Subgroup.mem_zpowers_iff.1 (hσ g)⟩⟩
  letI := subsingleton_tateNegOne_units (K := v.Completion) (L := w.val.Completion)
  have h₁ : Nat.card (TateNegOne Gal(w.val.Completion/v.Completion) w.val.Completionˣ) = 1 :=
    Nat.card_unique
  rw [cycHerbrand_ofMulDistribMulAction hσ, h₁, Nat.cast_one, div_one,
    natCard_tateZero_units_eq, natCard_infiniteCompletion_normQuotient]

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.cycHerbrand_infiniteUnits_eq_finrank
