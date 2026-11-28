import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WildParameterClass
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilScalarTwistIrreducible
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeterminantNormMatching
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneUnramifiedTwist

/-! Real unramified twisting realizes the prescribed determinant
norm of a nonscalar wild parameter and preserves its separation
from twists of tame parameters. -/

noncomputable section

open NumberField IsDedekindDomain
open WindowedLandauTheory.ConjugateSelfDual

namespace GlobalTheory.WeilDeligne

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A v}

theorem WD.not_twist_tame_lpTw {x : WD h}
    (hx : ∀ (y : WD h) (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ), y.Tame → x ≠ y.lpTwist χ hχ)
    (e : ℝ) (y : WD h) (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) (hy : y.Tame) :
    x.lpTw e ≠ y.lpTwist χ hχ := by
  intro he
  let u := unrChar h (qPow v (-e))
  have hu := isSmooth_unrChar h (qPow v (-e))
  have hp : IsSmooth (χ * u) := hχ.of_le₂ hu fun σ h₁ h₂ => by
    rw [MonoidHom.mul_apply, h₁, h₂, mul_one]
  apply hx y (χ * u) hp hy
  calc
    x = (x.lpTw e).lpTw (-e) := by rw [WD.lpTw_add, add_neg_cancel, WD.lpTw_zero]
    _ = (y.lpTwist χ hχ).lpTw (-e) := congrArg (fun z : WD h => z.lpTw (-e)) he
    _ = y.lpTwist (χ * u) hp := WD.lpTwist_mul y χ u hχ hu hp

theorem WD.det_norm_lpTw {x : WD h} (hx : 0 < x.lpDim)
    (hu : ∀ σ, ‖(x.detChar σ : ℂ)‖ = 1) (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) (σ : Weil h) :
    ‖((x.lpTw (determinantNormExponent χ x.lpDim)).detChar σ : ℂ)‖ = ‖(χ σ : ℂ)‖ := by
  obtain ⟨n, a, rfl⟩ := x.exists_rep
  simp only [WD.lpDim_mk, WD.detChar_mk] at hx hu
  rw [WD.lpTw, WD.lpTwist_mk, WD.detChar_mk, WD.lpDim_mk]
  exact unramified_twist_matches_determinantNorm a hx hu χ hχ σ

theorem exists_wild_parameter_with_determinant_norm (h : IsPlaceOver A v) (n : ℕ) (hn : 2 ≤ n)
    (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) :
    ∃ x : WD h, x.Irreducible ∧ x.lpDim = n ∧ (∀ s, ‖(x.detChar s : ℂ)‖ = ‖(χ s : ℂ)‖) ∧
      ∀ (y : WD h) (ψ : Weil h →* ℂˣ) (hψ : IsSmooth ψ), y.Tame → x ≠ y.lpTwist ψ hψ := by
  obtain ⟨x, hi, hd, hu, hx⟩ := exists_wild_parameter_class h n hn
  let e := determinantNormExponent χ x.lpDim
  exact ⟨x.lpTw e, hi.twist _ _, (WD.lpDim_twist x _ _).trans hd,
    WD.det_norm_lpTw (hd.symm ▸ (by omega : 0 < n)) hu χ hχ, WD.not_twist_tame_lpTw hx e⟩

end GlobalTheory.WeilDeligne

#print axioms GlobalTheory.WeilDeligne.exists_wild_parameter_with_determinant_norm
