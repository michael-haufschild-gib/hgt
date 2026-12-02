import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleClassLimitGaloisAction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleDirectLimit
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.DiscreteModules

/-! The absolute Galois action on ideles is discrete and respects the quotient by diagonal units. -/

namespace GroundTheory.ProfCoh

open NumberField IntermediateField GroundTheory.Global GlobalTheory.Reciprocity

local notation "ℚ̄" => AlgebraicClosure ℚ

noncomputable section

namespace IdeleLimit

open FiniteSubfield

theorem of_ideleEquiv_congr {F E E' : FiniteSubfield} (τ : F.1 ≃+* E.1) (τ' : F.1 ≃+* E'.1)
    (h : ∀ x : F.1, (τ x : ℚ̄) = τ' x) (x : IdeleGroup F.1) :
    of E (IdeleGroup.equivOfRingEquiv τ x) = of E' (IdeleGroup.equivOfRingEquiv τ' x) := by
  have hE : E = E' := by
    refine Subtype.ext (SetLike.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩)
    · obtain ⟨z, hz⟩ := τ.surjective ⟨y, hy⟩
      have hy' : y = ((τ' z : E'.1) : ℚ̄) := by rw [← h z, hz]
      rw [hy']
      exact (τ' z).2
    · obtain ⟨z, hz⟩ := τ'.surjective ⟨y, hy⟩
      have hy' : y = ((τ z : E.1) : ℚ̄) := by rw [h z, hz]
      rw [hy']
      exact (τ z).2
  subst hE
  have : τ = τ' := RingEquiv.ext fun z ↦ Subtype.ext (h z)
  rw [this]

def conjOf (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) : IdeleGroup F.1 →* IdeleLimit :=
  (of (map σ F)).comp (IdeleGroup.equivOfRingEquiv (mapEquiv σ F)).toMonoidHom

theorem conjOf_compat (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F E : FiniteSubfield) (h : F ≤ E) (x : IdeleGroup F.1) :
    conjOf σ E (ideleMap h x) = conjOf σ F x := by
  change of (map σ E) (IdeleGroup.equivOfRingEquiv (mapEquiv σ E) (ideleMap h x)) =
    of (map σ F) (IdeleGroup.equivOfRingEquiv (mapEquiv σ F) x)
  rw [ideleMap]
  let := algebraOfLE h
  let := algebraOfLE (map_mono σ h)
  rw [IdeleGroup.equivOfRingEquiv_extension (mapEquiv σ F) (mapEquiv σ E) (fun x ↦ rfl)]
  exact of_ideleMap (map_mono σ h) _

def galoisHom (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) : IdeleLimit →* IdeleLimit :=
  lift (conjOf σ) (conjOf_compat σ)

theorem galoisHom_of (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) (x : IdeleGroup F.1) :
    galoisHom σ (of F x) = of (map σ F) (IdeleGroup.equivOfRingEquiv (mapEquiv σ F) x) :=
  rfl

theorem galoisHom_one (z : IdeleLimit) : galoisHom 1 z = z := by
  obtain ⟨F, x, rfl⟩ := exists_of z
  rw [galoisHom_of]
  refine (of_ideleEquiv_congr (mapEquiv 1 F) (RingEquiv.refl F.1) (fun x ↦ rfl) x).trans ?_
  rw [IdeleGroup.equivOfRingEquiv_refl]

theorem galoisHom_mul (σ τ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (z : IdeleLimit) :
    galoisHom (σ * τ) z = galoisHom σ (galoisHom τ z) := by
  obtain ⟨F, x, rfl⟩ := exists_of z
  simp only [galoisHom_of]
  refine (of_ideleEquiv_congr (mapEquiv (σ * τ) F)
    ((mapEquiv τ F).trans (mapEquiv σ (map τ F))) (fun x ↦ rfl) x).trans ?_
  exact congrArg (of (map σ (map τ F)))
    (IdeleGroup.equivOfRingEquiv_trans (mapEquiv τ F) (mapEquiv σ (map τ F)) x).symm

instance : MulDistribMulAction (ℚ̄ ≃ₐ[ℚ] ℚ̄) IdeleLimit where
  smul σ z := galoisHom σ z
  one_smul := galoisHom_one
  mul_smul := galoisHom_mul
  smul_one σ := map_one (galoisHom σ)
  smul_mul σ := map_mul (galoisHom σ)

theorem smul_def (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (z : IdeleLimit) : σ • z = galoisHom σ z :=
  rfl

theorem smul_of (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) (x : IdeleGroup F.1) :
    σ • of F x = of (map σ F) (IdeleGroup.equivOfRingEquiv (mapEquiv σ F) x) :=
  rfl

theorem smul_of_eq_of_mem_fixingSubgroup {F : FiniteSubfield} {σ : ℚ̄ ≃ₐ[ℚ] ℚ̄}
    (hσ : σ ∈ F.1.fixingSubgroup) (x : IdeleGroup F.1) : σ • of F x = of F x := by
  rw [smul_of]
  refine (of_ideleEquiv_congr (mapEquiv σ F) (RingEquiv.refl F.1)
    (fun y ↦ (IntermediateField.mem_fixingSubgroup_iff F.1 σ).1 hσ y y.2) x).trans ?_
  rw [IdeleGroup.equivOfRingEquiv_refl]

abbrev rep : Rep ℤ (ℚ̄ ≃ₐ[ℚ] ℚ̄) := Rep.ofMulDistribMulAction (ℚ̄ ≃ₐ[ℚ] ℚ̄) IdeleLimit

instance isDiscreteRep : IsDiscreteRep rep := by
  refine (isDiscreteRep_iff rep).2 fun z => ?_
  obtain ⟨F, x, rfl⟩ := exists_of (Additive.toMul z)
  have : FiniteDimensional ℚ F.1 := F.2
  refine Subgroup.isOpen_mono (H₁ := F.1.fixingSubgroup) (fun σ hσ ↦ ?_) F.1.fixingSubgroup_isOpen
  exact congrArg Additive.ofMul (smul_of_eq_of_mem_fixingSubgroup hσ x)

theorem toClassLimit_smul (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (z : IdeleLimit) :
    toClassLimit (σ • z) = σ • toClassLimit z := by
  obtain ⟨F, x, rfl⟩ := exists_of z
  rw [smul_of, toClassLimit_of, toClassLimit_of, IdeleClassLimit.smul_of, IdeleClassGroup.equivOfRingEquiv_mk]

end IdeleLimit

end

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.IdeleLimit.toClassLimit_smul
