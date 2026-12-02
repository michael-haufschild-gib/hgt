import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleClassDirectLimit
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleFieldEquivalence

/-! Automorphisms of the algebraic closure act on its idele classes by transport on each finite subfield. -/

namespace GroundTheory.Global

open NumberField IntermediateField GlobalTheory.Reciprocity

local notation "ℚ̄" => AlgebraicClosure ℚ

noncomputable section

namespace FiniteSubfield

def map (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) : FiniteSubfield :=
  ⟨F.1.map (σ : ℚ̄ →ₐ[ℚ] ℚ̄),
    LinearEquiv.finiteDimensional (IntermediateField.equivMap F.1 (σ : ℚ̄ →ₐ[ℚ] ℚ̄)).toLinearEquiv⟩

def mapEquiv (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) : F.1 ≃+* (map σ F).1 :=
  (IntermediateField.equivMap F.1 (σ : ℚ̄ →ₐ[ℚ] ℚ̄)).toRingEquiv

@[simp]
theorem coe_mapEquiv (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) (x : F.1) :
    ((mapEquiv σ F x : (map σ F).1) : ℚ̄) = σ x :=
  rfl

theorem map_mono (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) {F E : FiniteSubfield} (h : F ≤ E) : map σ F ≤ map σ E :=
  IntermediateField.map_mono _ (show F.1 ≤ E.1 from h)

theorem of_ideleClassEquiv_congr {F E E' : FiniteSubfield} (τ : F.1 ≃+* E.1) (τ' : F.1 ≃+* E'.1)
    (h : ∀ x : F.1, (τ x : ℚ̄) = τ' x) (c : IdeleClassGroup F.1) :
    IdeleClassLimit.of E (IdeleClassGroup.equivOfRingEquiv τ c) = IdeleClassLimit.of E' (IdeleClassGroup.equivOfRingEquiv τ' c) := by
  have hE : E = E' := by
    refine Subtype.ext (SetLike.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩)
    · obtain ⟨x, hx⟩ := τ.surjective ⟨y, hy⟩
      have hy' : y = ((τ' x : E'.1) : ℚ̄) := by rw [← h x, hx]
      rw [hy']
      exact (τ' x).2
    · obtain ⟨x, hx⟩ := τ'.surjective ⟨y, hy⟩
      have hy' : y = ((τ x : E.1) : ℚ̄) := by rw [h x, hx]
      rw [hy']
      exact (τ x).2
  subst hE
  have : τ = τ' := RingEquiv.ext fun x ↦ Subtype.ext (h x)
  rw [this]

end FiniteSubfield

namespace IdeleClassLimit

open FiniteSubfield

def conjOf (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) : IdeleClassGroup F.1 →* IdeleClassLimit :=
  (of (map σ F)).comp (IdeleClassGroup.equivOfRingEquiv (mapEquiv σ F)).toMonoidHom

theorem conjOf_apply (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) (c : IdeleClassGroup F.1) :
    conjOf σ F c = of (map σ F) (IdeleClassGroup.equivOfRingEquiv (mapEquiv σ F) c) :=
  rfl

theorem conjOf_compat (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F E : FiniteSubfield) (h : F ≤ E)
    (c : IdeleClassGroup F.1) : conjOf σ E (FiniteSubfield.ideleClassMap h c) = conjOf σ F c := by
  rw [conjOf_apply, conjOf_apply, FiniteSubfield.ideleClassMap]
  let := algebraOfLE h
  let := algebraOfLE (map_mono σ h)
  rw [IdeleClassGroup.equivOfRingEquiv_extension (mapEquiv σ F) (mapEquiv σ E) (fun x ↦ rfl)]
  exact of_ideleClassMap (map_mono σ h) _

def galoisHom (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) : IdeleClassLimit →* IdeleClassLimit :=
  lift (conjOf σ) (conjOf_compat σ)

theorem galoisHom_of (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) (c : IdeleClassGroup F.1) :
    galoisHom σ (of F c) = of (map σ F) (IdeleClassGroup.equivOfRingEquiv (mapEquiv σ F) c) :=
  rfl

theorem galoisHom_one (z : IdeleClassLimit) : galoisHom 1 z = z := by
  obtain ⟨F, c, rfl⟩ := exists_of z
  rw [galoisHom_of]
  refine (of_ideleClassEquiv_congr (mapEquiv 1 F) (RingEquiv.refl F.1) (fun x ↦ rfl) c).trans ?_
  rw [IdeleClassGroup.equivOfRingEquiv_refl]

theorem galoisHom_mul (σ τ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (z : IdeleClassLimit) :
    galoisHom (σ * τ) z = galoisHom σ (galoisHom τ z) := by
  obtain ⟨F, c, rfl⟩ := exists_of z
  simp only [galoisHom_of]
  refine (of_ideleClassEquiv_congr (mapEquiv (σ * τ) F)
    ((mapEquiv τ F).trans (mapEquiv σ (map τ F))) (fun x ↦ rfl) c).trans ?_
  exact congrArg (of (map σ (map τ F)))
    (IdeleClassGroup.equivOfRingEquiv_trans (mapEquiv τ F) (mapEquiv σ (map τ F)) c).symm

instance : MulDistribMulAction (ℚ̄ ≃ₐ[ℚ] ℚ̄) IdeleClassLimit where
  smul σ z := galoisHom σ z
  one_smul := galoisHom_one
  mul_smul := galoisHom_mul
  smul_one σ := map_one (galoisHom σ)
  smul_mul σ := map_mul (galoisHom σ)

theorem smul_def (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (z : IdeleClassLimit) : σ • z = galoisHom σ z :=
  rfl

theorem smul_of (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (F : FiniteSubfield) (c : IdeleClassGroup F.1) :
    σ • of F c = of (map σ F) (IdeleClassGroup.equivOfRingEquiv (mapEquiv σ F) c) :=
  rfl

theorem smul_of_eq_of_mem_fixingSubgroup {F : FiniteSubfield} {σ : ℚ̄ ≃ₐ[ℚ] ℚ̄}
    (hσ : σ ∈ F.1.fixingSubgroup) (c : IdeleClassGroup F.1) : σ • of F c = of F c := by
  rw [smul_of]
  refine (of_ideleClassEquiv_congr (mapEquiv σ F) (RingEquiv.refl F.1)
    (fun x ↦ (IntermediateField.mem_fixingSubgroup_iff F.1 σ).1 hσ x x.2) c).trans ?_
  rw [IdeleClassGroup.equivOfRingEquiv_refl]

end IdeleClassLimit

end

end GroundTheory.Global

#print axioms GroundTheory.Global.IdeleClassLimit.smul_of_eq_of_mem_fixingSubgroup
