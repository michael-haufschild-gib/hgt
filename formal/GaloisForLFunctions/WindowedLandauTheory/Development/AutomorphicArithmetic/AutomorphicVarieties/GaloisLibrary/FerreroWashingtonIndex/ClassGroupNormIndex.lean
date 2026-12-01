import GaloisForLFunctions.RHTower.Artin.RayClassesBelowDegreeOnePrimesHaveIndexAtMostTheDegree
import GaloisForLFunctions.RHTower.Artin.RelativeNormsOfRayElementsAreRayElements
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.InvolutionTorsionIndex

/-! The class-group norm contains the classes of all primes that admit
a residue-degree-one lift. Its index is at most the extension degree. -/

noncomputable section

open NumberField IsDedekindDomain FractionalIdeal
open GaloisForLFunctions GaloisForLFunctions.HeckeLFunctions
open scoped nonZeroDivisors

namespace UpperTheory.V.FW

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The relative norm on ideal classes, induced from the norm of fractional ideals. -/
def classNorm : ClassGroup (𝓞 L) →* ClassGroup (𝓞 K) :=
  (QuotientGroup.lift (toPrincipalIdeal (𝓞 L) L).range
    ((ClassGroup.mk K).comp (idealNormHom K L)) (by
      rintro _ ⟨β, rfl⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, idealNormHom_toPrincipalIdeal]
      exact ClassGroup.mk_eq_one_iff.mpr ⟨⟨_, by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩)).comp
    (ClassGroup.equiv L).toMonoidHom

theorem classNorm_mk (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    classNorm K L (ClassGroup.mk L I) = ClassGroup.mk K (idealNormHom K L I) := by
  simp only [classNorm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ClassGroup.equiv_mk,
    canonicalEquiv_self, RingEquiv.coe_mulEquiv_refl, Units.coe_mapEquiv, MulEquiv.refl_apply]
  rfl

theorem classNorm_index_le : (classNorm K L).range.index ≤ Module.finrank K L := by
  let m := trivialModulus K
  let H := (classNorm K L).range
  let π := (QuotientGroup.mk' H).comp (toClassGroup m)
  change Nat.card (ClassGroup (𝓞 K) ⧸ H) ≤ Module.finrank K L
  apply card_le_finrank_of_forall_degreeOne_eq_one m π
    ((QuotientGroup.mk'_surjective H).comp (toClassGroup_surjective m))
  intro P hP hnorm h0 hm
  have hP0 : P ≠ ⊥ := fun h => h0 (by simp [h])
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP, hP0⟩
  have hdeg : w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    apply Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm (w.under (𝓞 K)))
    change (Ideal.absNorm (w.under (𝓞 K)).asIdeal) ^ (w.asIdeal.inertiaDeg (𝓞 K)) =
      (Ideal.absNorm (w.under (𝓞 K)).asIdeal) ^ 1
    rw [pow_one, ← absNorm_eq_absNorm_under_pow_inertiaDeg (K := K) w]
    exact hnorm
  have hmem : ClassGroup.mk K (idealUnit h0) ∈ H := by
    refine ⟨ClassGroup.mk L (idealUnit w.ne_bot), ?_⟩
    rw [classNorm_mk, idealNormHom_idealUnit_prime, hdeg, pow_one]
    rfl
  change (QuotientGroup.mk' H) (toClassGroup m (rayClass m ⟨_, hm⟩)) = 1
  rw [toClassGroup_rayClass, QuotientGroup.mk'_apply]
  exact (QuotientGroup.eq_one_iff _).mpr hmem

private theorem powerIndex_le_of_range_index {C D : Type*} [CommGroup C] [Finite C]
    [CommGroup D] [Finite D] (f : C →* D) (l : ℕ) :
    (powR D l).index ≤ f.range.index * (powR C l).index := by
  let H := powR D l
  have hle : powR C l ≤ H.comap f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_pow f x l).symm⟩
  have hrel : H.relIndex f.range ≤ (powR C l).index := by
    rw [← H.index_comap f]
    exact Nat.le_of_dvd Subgroup.index_ne_zero_of_finite.pos (Subgroup.index_dvd_of_le hle)
  have hidx : (H ⊔ f.range).index ≤ f.range.index :=
    Nat.le_of_dvd Subgroup.index_ne_zero_of_finite.pos (Subgroup.index_dvd_of_le le_sup_right)
  calc
    H.index = H.relIndex f.range * (H ⊔ f.range).index := by
      rw [← Subgroup.relIndex_sup_left f.range H, Subgroup.relIndex_mul_index le_sup_left]
    _ ≤ (powR C l).index * f.range.index := Nat.mul_le_mul hrel hidx
    _ = f.range.index * (powR C l).index := mul_comm _ _

theorem desc (l : ℕ) : (powR (ClassGroup (𝓞 K)) l).index ≤
    Module.finrank K L * (powR (ClassGroup (𝓞 L)) l).index :=
  (powerIndex_le_of_range_index (classNorm K L) l).trans
    (Nat.mul_le_mul_right _ (classNorm_index_le K L))

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.classNorm_index_le
#print axioms UpperTheory.V.FW.desc
