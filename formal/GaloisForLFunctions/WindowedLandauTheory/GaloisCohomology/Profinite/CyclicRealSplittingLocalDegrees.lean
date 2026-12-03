import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclotomicSplittingLocalDegrees
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.CyclicArchimedeanFixedField
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.PrimeDegreeCompletionBaseChange
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.GaloisPlaceFibres

/-! Removing the subgroup of order dividing two from a cyclic layer
kills its infinite ramification. Doubling the requested finite degrees
before taking the fixed field leaves the required divisibility. -/

noncomputable section

namespace GroundTheory.ProfCoh.CyclotomicLayer

open IntermediateField NumberField IsDedekindDomain
open GroundTheory.Global GroundTheory.Global.FiniteSubfield GlobalTheory.Reciprocity
open scoped GlobalTheory.Reciprocity.AdicLiesOver

local notation "ℚ̄" => AlgebraicClosure ℚ

section FixedFieldTransfer

variable {K L E : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field E] [NumberField E] [Algebra K L] [Algebra K E] [Algebra E L]
  [IsScalarTower K E L] [IsGalois K L] [IsCyclic Gal(L/K)]

local notation "D" => cyclicInvolutionSubgroup (K := K) (L := L)
local notation "F" => fixedField D

private theorem finrank_dvd_two_of_fixedField_equiv (q : F ≃ₐ[K] E) :
    Module.finrank E L ∣ 2 := by
  have h₁ := Module.finrank_mul_finrank K E L
  have h₂ := Module.finrank_mul_finrank K F L
  rw [← q.toLinearEquiv.finrank_eq] at h₁
  have h := Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := F)) (h₁.trans h₂.symm)
  rw [h, finrank_fixedField_eq_card]
  exact card_cyclicInvolutionSubgroup_dvd

omit [IsScalarTower K E L] in
private theorem unramifiedInfinite_of_fixedField_equiv (q : F ≃ₐ[K] E)
    (hq : ∀ a : E, algebraMap E L a = algebraMap F L (q.symm a))
    (w : InfinitePlace E) : w.IsUnramified K := by
  obtain ⟨u, rfl⟩ := InfinitePlace.comap_surjective (k := E) (K := L) w
  have hu := infinitePlace_comap_fixed_cyclicInvolutionSubgroup (K := K) u
  have he : (u.comap (algebraMap F L)).comap q.symm.toRingHom =
      u.comap (algebraMap E L) := by
    rw [← InfinitePlace.comap_comp]
    exact congrArg u.comap (RingHom.ext fun a => (hq a).symm)
  change (u.comap (algebraMap E L)).IsUnramified K
  rw [← he]
  exact hu.comap_algHom q.symm.toAlgHom

omit [IsGalois K L] [IsCyclic Gal(L/K)] in
private theorem dvd_localDegree_of_finrank_dvd_two [IsGalois E L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] (hd : Module.finrank E L ∣ 2) (m : ℕ)
    (h : ∀ (u : HeightOneSpectrum (𝓞 L)) (hu : u.asIdeal.LiesOver v.asIdeal),
      letI := hu
      m * 2 ∣ Module.finrank (v.adicCompletion K) (u.adicCompletion L)) :
    m ∣ Module.finrank (v.adicCompletion K) (w.adicCompletion E) := by
  obtain ⟨u⟩ := nonempty_finitePlacesAbove (L := L) w
  letI : u.val.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans _ w.asIdeal _
  letI := finiteCompletion_isScalarTower v w u.val
  have hu := (finiteCompletion_finrank_dvd w u.val).trans hd
  have hmul := Module.finrank_mul_finrank (v.adicCompletion K) (w.adicCompletion E)
    (u.val.adicCompletion L)
  have hprod : m * Module.finrank (w.adicCompletion E) (u.val.adicCompletion L) ∣
      Module.finrank (v.adicCompletion K) (w.adicCompletion E) *
      Module.finrank (w.adicCompletion E) (u.val.adicCompletion L) := by
    rw [hmul]
    exact (Nat.mul_dvd_mul_left m hu).trans (h u.val inferInstance)
  exact Nat.dvd_of_mul_dvd_mul_right
    (Module.finrank_pos (R := w.adicCompletion E) (M := u.val.adicCompletion L)) hprod

end FixedFieldTransfer

theorem exists_cyclic_layer_unramifiedInfinite_dvd_localDegree (K : FiniteSubfield)
    (S : Finset (HeightOneSpectrum (𝓞 K.1))) {m : ℕ} (hm : m ≠ 0) :
    ∃ (E : FiniteSubfield) (_ : Fact (K ≤ E)), IsGalois K.1 E.1 ∧ IsCyclic Gal(E.1/K.1) ∧
      (∀ w : InfinitePlace E.1, w.IsUnramified K.1) ∧
      ∀ v ∈ S, ∀ w : HeightOneSpectrum (𝓞 E.1), ∀ hw : w.asIdeal.LiesOver v.asIdeal,
        letI := hw
        m ∣ Module.finrank (v.adicCompletion K.1) (w.adicCompletion E.1) := by
  obtain ⟨M, hKM, hM, hcyc, -, hdiv⟩ := exists_cyclic_layer_dvd_localDegree K S
    (mul_ne_zero hm (by decide : (2 : ℕ) ≠ 0))
  letI := hKM
  letI := hM
  letI := hcyc
  letI : CommGroup Gal(M.1/K.1) := IsCyclic.commGroup
  let D := cyclicInvolutionSubgroup (K := K.1) (L := M.1)
  letI : D.Normal := inferInstanceAs ((powMonoidHom 2 : Gal(M.1/K.1) →* Gal(M.1/K.1)).ker.Normal)
  let F := fixedField D
  letI : Algebra K.1 F := F.algebra'
  letI : FiniteDimensional K.1 F := IntermediateField.finiteDimensional_left (fixedField D)
  letI : NumberField F := NumberField.of_module_finite K.1 F
  letI : IsScalarTower K.1 M.1 ℚ̄ := .of_algebraMap_eq fun _ => rfl
  let j := IsScalarTower.toAlgHom K.1 M.1 ℚ̄
  let N := F.map j
  letI : Algebra K.1 N := N.algebra'
  let e : F ≃ₐ[K.1] N := F.equivMap j
  letI : FiniteDimensional K.1 N :=
    FiniteDimensional.of_injective (K := K.1) (V := N) (V₂ := F)
      e.symm.toLinearMap e.symm.injective
  let E : FiniteSubfield := ⟨N.restrictScalars ℚ, FiniteDimensional.trans ℚ K.1 N⟩
  letI : NumberField E.1 :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ E.1).injective
      to_finiteDimensional := E.2 }
  have hKE : K ≤ E := by
    intro x hx
    exact ⟨algebraMap K.1 M.1 ⟨x, hx⟩, F.algebraMap_mem _, rfl⟩
  have hEM : E ≤ M := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  letI : Fact (K ≤ E) := ⟨hKE⟩
  letI : Fact (E ≤ M) := ⟨hEM⟩
  letI : Algebra K.1 E.1 := algebraOfLE hKE
  letI : Algebra E.1 M.1 := algebraOfLE hEM
  letI : IsScalarTower K.1 E.1 M.1 := .of_algebraMap_eq fun _ => rfl
  let q : F ≃ₐ[K.1] E.1 := e
  letI : IsGalois K.1 F := inferInstanceAs (IsGalois K.1 (fixedField D))
  letI : IsGalois K.1 E.1 := IsGalois.of_algEquiv q
  letI : IsCyclic Gal(F/K.1) :=
    isCyclic_of_surjective (AlgEquiv.restrictNormalHom F)
      (AlgEquiv.restrictNormalHom_surjective M.1)
  letI : IsCyclic Gal(E.1/K.1) :=
    isCyclic_of_surjective q.autCongr.toMonoidHom q.autCongr.surjective
  refine ⟨E, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · apply unramifiedInfinite_of_fixedField_equiv (L := M.1) q
    intro x
    apply (algebraMap M.1 ℚ̄).injective
    exact (congrArg Subtype.val (q.apply_symm_apply x)).symm
  · intro v hv w hw
    letI := hw
    letI : IsGalois E.1 M.1 := IsGalois.tower_top_of_isGalois K.1 E.1 M.1
    exact dvd_localDegree_of_finrank_dvd_two (L := M.1) v w
      (finrank_dvd_two_of_fixedField_equiv (L := M.1) q) m (hdiv v hv)

end GroundTheory.ProfCoh.CyclotomicLayer

#print axioms GroundTheory.ProfCoh.CyclotomicLayer.exists_cyclic_layer_unramifiedInfinite_dvd_localDegree
