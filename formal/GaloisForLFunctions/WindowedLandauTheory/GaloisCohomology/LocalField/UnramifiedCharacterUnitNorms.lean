import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.FiniteUnramifiedNormModel
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.CyclicCharacterFixedField
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! The fixed field of a surjective character factoring through an unramified root contains norms of all integral units. -/

noncomputable section

open IntermediateField
open scoped ValuativeRel

namespace GlobalTheory.CompanionTheory.KummerNorm

theorem exists_norm_of_fixes_primitiveRoot
    {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [IsGalois K Ω] {N : ℕ} [NeZero N]
    {ξ : Ω} (hξ : IsPrimitiveRoot ξ (Nat.card 𝓀[K] ^ N - 1))
    (ψ : Gal(Ω/K) →* Multiplicative (ZMod N)) (hopen : IsOpen (ψ.ker : Set Gal(Ω/K)))
    (hψ : Function.Surjective ψ) (hfix : ∀ g : Gal(Ω/K), g ξ = ξ → ψ g = 1)
    (a : 𝒪[K]ˣ) : ∃ b : (fixedField ψ.ker)ˣ, Algebra.norm K (b : fixedField ψ.ker) = ((a : 𝒪[K]) : K) := by
  obtain ⟨L, _, _, hL, hdim, ⟨η, hη⟩, hnorm⟩ := LocalField.exists_unramified_norm_model K N
  letI := hL
  let e : L →ₐ[K] Ω := IsAlgClosed.lift
  let E := e.fieldRange
  let M := fixedField ψ.ker
  let eE : L ≃ₐ[K] E := e.equivFieldRange
  letI : FiniteDimensional K E := FiniteDimensional.of_injective eE.symm.toLinearMap eE.symm.injective
  letI : FiniteDimensional K M := finiteDimensional_charField ψ hopen
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hqN := one_lt_pow₀ hq (NeZero.ne N)
  letI : NeZero (Nat.card 𝓀[K] ^ N - 1) := ⟨by omega⟩
  have hξE : ξ ∈ E := by
    obtain ⟨i, _, hi⟩ := (hη.map_of_injective e.injective).eq_pow_of_pow_eq_one hξ.pow_eq_one
    exact hi ▸ pow_mem (show e η ∈ E from ⟨η, rfl⟩) i
  have hME : M ≤ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    intro x hx
    apply (mem_fixedField_iff _ _).2
    intro g hg
    exact (mem_fixedField_iff _ _).1 hx g (hfix g ((mem_fixingSubgroup_iff _ _).1 hg _ hξE))
  have hdimE : Module.finrank K E = N := eE.toLinearEquiv.finrank_eq.symm.trans hdim
  have hdimM : Module.finrank K M = N := finrank_charField ψ hopen hψ
  have hME' : M = E := eq_of_le_of_finrank_eq hME (hdimM.trans hdimE.symm)
  have hb : ∃ b : E, Algebra.norm K b = ((a : 𝒪[K]) : K) := by
    obtain ⟨b, hb⟩ := hnorm a
    exact ⟨eE b, (Algebra.norm_eq_of_algEquiv eE b).trans hb⟩
  obtain ⟨b, hb⟩ : ∃ b : M, Algebra.norm K b = ((a : 𝒪[K]) : K) := hME' ▸ hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [Algebra.norm_zero] at hb
    exact a.ne_zero (Subtype.val_injective hb.symm)
  exact ⟨Units.mk0 b hb0, hb⟩

end GlobalTheory.CompanionTheory.KummerNorm

end

#print axioms GlobalTheory.CompanionTheory.KummerNorm.exists_norm_of_fixes_primitiveRoot
