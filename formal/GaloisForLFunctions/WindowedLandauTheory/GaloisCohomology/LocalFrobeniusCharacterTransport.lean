import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.UnramifiedCharacterUniqueness
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.CyclicCharacterFixedField
import Mathlib.Topology.LocallyConstant.Basic

/-! A Frobenius-normalized character transports to an open cyclic quotient of the local absolute Galois group. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual

namespace GlobalTheory.CompanionTheory.KapChi

private theorem locallyConstant_toAdd_of_open_ker {D : Type*} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] {N : ℕ} (ψ : D →* Multiplicative (ZMod N)) (ho : IsOpen (ψ.ker : Set D)) :
    IsLocallyConstant (fun g => Multiplicative.toAdd (ψ g)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
  have h := ho.preimage (continuous_const_mul g⁻¹)
  have hg : g ∈ (fun s : D => g⁻¹ * s) ⁻¹' (ψ.ker : Set D) := by simp
  filter_upwards [h.mem_nhds hg] with s hs
  change ψ (g⁻¹ * s) = 1 at hs
  rw [map_mul, map_inv, inv_mul_eq_one] at hs
  exact congrArg Multiplicative.toAdd hs.symm

theorem transported_unramifiedCharacter
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)} (hA : IsPlaceOver A v)
    {N : ℕ} [NeZero N] {ξ : Ω} (hξ : IsPrimitiveRoot ξ (normV v ^ N - 1))
    {K Ω' : Type} [Field K] [Field Ω'] [Algebra K Ω'] [Algebra.IsIntegral K Ω']
    (ι : Ω →+* Ω') (θ : Dec (F := F) A ≃* Gal(Ω'/K))
    (hθ : ∀ (g : Dec (F := F) A) (x : Ω), θ g (ι x) = ι ((g : G F Ω) x))
    (χ : Dec (F := F) A → ZMod N) (ha : ∀ g h, χ (g * h) = χ g + χ h)
    (hI : ∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → χ g = 0)
    (hF : ∀ g : Dec (F := F) A, IsFrob A (normV v) (g : G F Ω) → χ g = 1) :
    let ψ := (addHom χ ha).comp θ.symm.toMonoidHom
    IsOpen (ψ.ker : Set Gal(Ω'/K)) ∧ Function.Surjective ψ ∧
      IsLocallyConstant (fun g => Multiplicative.toAdd (ψ g)) ∧
      ∀ g : Gal(Ω'/K), g (ι ξ) = ι ξ → ψ g = 1 := by
  let ψ := (addHom χ ha).comp θ.symm.toMonoidHom
  have hc (g : Gal(Ω'/K)) (x : Ω) : g (ι x) = ι (((θ.symm g : Dec (F := F) A) : G F Ω) x) := by
    simpa only [θ.apply_symm_apply] using hθ (θ.symm g) x
  have hfix (g : Gal(Ω'/K)) (hg : g (ι ξ) = ι ξ) : ψ g = 1 := by
    rw [hc] at hg
    have hz := chi_eq_zero_of_fix hA (NeZero.pos N) ha hI hF hξ (θ.symm g) (ι.injective hg)
    change Multiplicative.ofAdd (χ (θ.symm g)) = 1
    rw [hz]
    rfl
  have ho : IsOpen (ψ.ker : Set Gal(Ω'/K)) := by
    refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer Gal(Ω'/K) (ι ξ))
      (fun g hg => hfix g hg) (stabilizer_isOpen_of_isIntegral (K := K) (ι ξ))
  refine ⟨ho, ?_, locallyConstant_toAdd_of_open_ker ψ ho, hfix⟩
  obtain ⟨φ, hφ⟩ := exists_isFrob hA
  let φd : Dec (F := F) A := ⟨φ, hφ.1⟩
  have hgen : ψ (θ φd) = Multiplicative.ofAdd 1 := by
    change Multiplicative.ofAdd (χ (θ.symm (θ φd))) = _
    rw [θ.symm_apply_apply, hF φd hφ]
  intro z
  refine ⟨(θ φd) ^ (Multiplicative.toAdd z).val, ?_⟩
  rw [KummerNorm.char_pow_apply ψ hgen]
  apply Multiplicative.toAdd.injective
  change ((Multiplicative.toAdd z).val : ZMod N) = Multiplicative.toAdd z
  simp

end GlobalTheory.CompanionTheory.KapChi

end

#print axioms GlobalTheory.CompanionTheory.KapChi.transported_unramifiedCharacter
