import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.TwistedTameCuspidalParameter
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.TameArtinCharacters

/-! If two twisted depth-zero parameters agree, their relative
twisting character is tame. Untwisting reduces injectivity to
depth-zero cuspidal injectivity. -/

noncomputable section

open NumberField IsDedekindDomain Representation
open WindowedLandauTheory.ConjugateSelfDual
open GlobalTheory.Reciprocity GlobalTheory.GLp GlobalTheory.PRep GlobalTheory.TameKummer

namespace GlobalTheory.WeilDeligne

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A v}

local notation "Fv" => HeightOneSpectrum.adicCompletion E v

private theorem WD.tameChar_of_tame_twist {x : WD h} (hpos : 0 < x.lpDim)
    (hx : x.Tame) (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) (ht : (x.lpTwist χ hχ).Tame) :
    ∀ σ : Weil h, σ.val ∈ wildInertia A → χ σ = 1 := by
  obtain ⟨n, a, rfl⟩ := x.exists_rep
  have hn : 0 < n := by
    simpa only [WD.lpDim_mk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hpos
  rw [WD.lpTwist_mk, WD.tame_mk_iff] at ht
  intro σ hσ
  have he : ((χ σ : ℂ) • a.ρ σ) = 1 := ht σ hσ
  rw [(WD.tame_mk_iff a).mp hx σ hσ] at he
  apply Units.ext
  have hv := congrArg (fun e : Module.End ℂ (Fin n → ℂ) => e (fun _ => 1) ⟨0, hn⟩) he
  simpa only [LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul,
    mul_one, Units.val_one] using hv

theorem eq_of_common_twisted_tame_cuspidal_parameter {α : Weil h →* Fvˣ} (hα : IsLocalArtin E Ω α)
    {p : ℕ} [Fact p.Prime] (i : ℚ_[p] ≃+* Fv) (hi : Continuous i)
    {x y : IrrGL Fv} {a : WD h}
    (hx : IsTwistedTameCuspidalParameter hα x a) (hy : IsTwistedTameCuspidalParameter hα y a) :
    x = y := by
  obtain ⟨u, b, χ, hχ, hu, hdu, hb, rfl, rfl⟩ := hx
  obtain ⟨z, c, η, hη, hz, hdz, hc, rfl, he⟩ := hy
  let hη' := isOpen_ker_inv η hη
  let ψ := χ * η⁻¹
  let hψ := isOpen_ker_mul _ _ hχ hη'
  have hmul : χ.comp α * (η⁻¹).comp α = ψ.comp α := MonoidHom.ext fun _ => rfl
  have hone : η.comp α * (η⁻¹).comp α = 1 := by
    apply MonoidHom.ext
    intro σ
    exact mul_inv_cancel (η (α σ))
  have hprod : IsSmooth (χ.comp α * (η⁻¹).comp α) := hmul.symm ▸ IsLocalArtin.smooth E Ω hα hψ
  have hone' : IsSmooth (η.comp α * (η⁻¹).comp α) :=
    (IsLocalArtin.smooth E Ω hα hη).of_le₂ (IsLocalArtin.smooth E Ω hα hη') fun s h1 h2 => by
      rw [MonoidHom.mul_apply, h1, h2, mul_one]
  have hrel : c = b.lpTwist (ψ.comp α) (IsLocalArtin.smooth E Ω hα hψ) := by
    have hh := congrArg (fun a : WD h => a.lpTwist ((η⁻¹).comp α) (IsLocalArtin.smooth E Ω hα hη')) he
    rw [WD.lpTwist_mul _ _ _ _ _ hprod, WD.lpTwist_mul _ _ _ _ _ hone'] at hh
    have hone'' : c.lpTwist (η.comp α * (η⁻¹).comp α) hone' = c := by
      have hs : IsSmooth (1 : Weil h →* ℂˣ) := hone ▸ hone'
      exact (WD.lpTwist_congr c hone _ _).trans (WD.lpTwist_one c hs)
    rw [hone''] at hh
    exact hh.symm.trans (WD.lpTwist_congr b hmul _ _)
  have hpos : 0 < b.lpDim := hb.rank.symm ▸ hu.1
  have hkill := WD.tameChar_of_tame_twist hpos hb.tame (ψ.comp α) (IsLocalArtin.smooth E Ω hα hψ) (hrel ▸ hc.tame)
  have hψ₁ := (localArtin_char_kills_wild_iff (h := h) hα ψ).mp hkill
  have hd := (IrrGL.depthZero_detTwist_iff v i hi u hu.1 hdu ψ hψ).mpr hψ₁
  have hu' := hu.detTwist ψ hψ
  obtain ⟨d, hd'⟩ := exists_tame_cuspidal_parameter i hi hα (u.detTwist ψ hψ) hu' hd
  have hdc : d = c :=
    (tame_cuspidal_parameter_detTwist hα i hi u hu hdu ψ hψ hψ₁ hb hd').trans hrel.symm
  have hclasses : u.detTwist ψ hψ = z :=
    eq_of_common_tame_cuspidal_parameter i hi hα _ _ hu' hz hd hdz (hdc ▸ hd') hc
  rw [← hclasses, IrrGL.detTwist_mul _ _ _ _ _ (isOpen_ker_mul _ _ hψ hη)]
  have hχ' : ψ * η = χ := by
    apply MonoidHom.ext
    intro s
    change (χ s * (η s)⁻¹) * η s = χ s
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hcongr (ξ ξ' : Fvˣ →* ℂˣ) (hξ : IsOpen (ξ.ker : Set Fvˣ))
      (hξ' : IsOpen (ξ'.ker : Set Fvˣ)) (e : ξ = ξ') : u.detTwist ξ hξ = u.detTwist ξ' hξ' := by
    subst ξ'
    rfl
  exact hcongr _ _ _ _ hχ'.symm

end GlobalTheory.WeilDeligne

#print axioms GlobalTheory.WeilDeligne.eq_of_common_twisted_tame_cuspidal_parameter
