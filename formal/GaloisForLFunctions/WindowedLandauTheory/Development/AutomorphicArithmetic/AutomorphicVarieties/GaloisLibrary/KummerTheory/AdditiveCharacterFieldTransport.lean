import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.UnramifiedAdditiveCharacters
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! An isomorphism of fixing groups that preserves the local
subgroups transports the corresponding additive character modules. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.Kum

variable {F E Ω : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Field Ω] [Algebra F Ω] [Algebra E Ω]
    {H : Subgroup (G F Ω)} {J : Subgroup (G E Ω)} {R M : Type}
    [CommRing R] [AddCommGroup M] [Module R M]

private theorem xDual_comp_mem (N : ℕ) (φ : J →* H) (hφ : Continuous φ)
    (hI : ∀ (A : ValuationSubring Ω) (u : J), u.val ∈ Ine (F := E) A → (φ u).val ∈ Ine (F := F) A)
    (hD : ∀ (A : ValuationSubring Ω) (u : J), u.val ∈ Dec (F := E) A → (φ u).val ∈ Dec (F := F) A)
    {χ : H → M} (hχ : χ ∈ XDual N H R M) : χ ∘ φ ∈ XDual N J R M :=
  ⟨hχ.1.comp_continuous hφ,
    fun x y => (congrArg χ (map_mul φ x y)).trans (hχ.2.1 _ _),
    fun A u hu => hχ.2.2.1 A (φ u) (hI A u hu),
    fun A ha u hu => hχ.2.2.2 A ha (φ u) (hD A u hu)⟩

def xDualFieldEquiv (N : ℕ) (φ : J ≃ₜ* H)
    (hI : ∀ (A : ValuationSubring Ω) (u : J), (φ u).val ∈ Ine (F := F) A ↔ u.val ∈ Ine (F := E) A)
    (hD : ∀ (A : ValuationSubring Ω) (u : J), (φ u).val ∈ Dec (F := F) A ↔ u.val ∈ Dec (F := E) A) :
    XDual N H R M ≃ₗ[R] XDual N J R M where
  toFun χ := ⟨χ.val ∘ φ, xDual_comp_mem N φ.toMonoidHom φ.continuous
     (fun A u => (hI A u).mpr) (fun A u => (hD A u).mpr) χ.property⟩
  invFun χ := ⟨χ.val ∘ φ.symm, xDual_comp_mem N φ.symm.toMonoidHom φ.symm.continuous
     (fun A u hu => (hI A (φ.symm u)).mp (by rwa [φ.apply_symm_apply]))
     (fun A u hu => (hD A (φ.symm u)).mp (by rwa [φ.apply_symm_apply])) χ.property⟩
  left_inv χ := by apply Subtype.ext; funext u; exact congrArg χ.val (φ.apply_symm_apply u)
  right_inv χ := by apply Subtype.ext; funext u; exact congrArg χ.val (φ.symm_apply_apply u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem xDualFieldEquiv_apply (N : ℕ) (φ : J ≃ₜ* H)
    (hI : ∀ (A : ValuationSubring Ω) (u : J), (φ u).val ∈ Ine (F := F) A ↔ u.val ∈ Ine (F := E) A)
    (hD : ∀ (A : ValuationSubring Ω) (u : J), (φ u).val ∈ Dec (F := F) A ↔ u.val ∈ Dec (F := E) A)
    (χ : XDual N H R M) (u : J) :
    (xDualFieldEquiv N φ hI hD χ).val u = χ.val (φ u) := rfl

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.xDualFieldEquiv_apply
