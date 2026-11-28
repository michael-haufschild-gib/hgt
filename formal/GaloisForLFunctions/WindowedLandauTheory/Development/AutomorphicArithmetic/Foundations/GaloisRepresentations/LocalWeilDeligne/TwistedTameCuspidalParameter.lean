import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.TameDepthZeroParameterTwist
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneUnramifiedTwist
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilScalarTwistIrreducible

/-! On a p-adic chart, the class attached to an arbitrary
determinant twist of a depth-zero cusp is independent of
its depth-zero representative and twisting character. -/

noncomputable section

open NumberField IsDedekindDomain Representation
open WindowedLandauTheory.ConjugateSelfDual
open GlobalTheory.Reciprocity GlobalTheory.GLp GlobalTheory.PRep

namespace GlobalTheory.WeilDeligne

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A v}

local notation "Fv" => HeightOneSpectrum.adicCompletion E v

variable {α : Weil h →* (v.adicCompletion E)ˣ} (hα : IsLocalArtin E Ω α)

/-- Both sides are obtained by twisting the same depth-zero parameter. -/
def IsTwistedTameCuspidalParameter (x : IrrGL Fv) (a : WD h) : Prop :=
  ∃ (y : IrrGL Fv) (b : WD h) (χ : Fvˣ →* ℂˣ) (hχ : IsOpen (χ.ker : Set Fvˣ)),
    y.IsCusp ∧ y.DepthZero v ∧ IsTameCuspidalParameter α y b ∧
      x = y.detTwist χ hχ ∧ a = b.lpTwist (χ.comp α) (IsLocalArtin.smooth E Ω hα hχ)

theorem exists_twisted_tame_cuspidal_parameter {x : IrrGL Fv} (hx : x.IsCusp) (hg : x.GoodCusp v)
    (hr : x.1 ≠ 1) : ∃ a : WD h, IsTwistedTameCuspidalParameter hα x a := by
  rcases hg with he | ⟨⟨p, hp, i, hi⟩, y, χ, hχ, hy, hxy⟩
  · exact (hr he).elim
  letI : Fact p.Prime := hp
  have hc : y.IsCusp := (IrrGL.isCusp_detTwist_iff y χ hχ).mp (hxy ▸ hx)
  obtain ⟨a, ha⟩ := exists_tame_cuspidal_parameter i hi hα y hc hy
  exact ⟨_, y, a, χ, hχ, hc, hy, ha, hxy, rfl⟩

theorem twisted_tame_cuspidal_parameter_unique {p : ℕ} [Fact p.Prime]
    (i : ℚ_[p] ≃+* Fv) (hi : Continuous i) {x : IrrGL Fv} {a b : WD h}
    (ha : IsTwistedTameCuspidalParameter hα x a) (hb : IsTwistedTameCuspidalParameter hα x b) :
    a = b := by
  obtain ⟨y, a, χ, hχ, hy, hdy, ha, hxy, rfl⟩ := ha
  obtain ⟨z, b, η, hη, hz, hdz, hb, hxz, rfl⟩ := hb
  let hη' := isOpen_ker_inv η hη
  let ψ := χ * η⁻¹
  let hψ := isOpen_ker_mul _ _ hχ hη'
  have hrel : z = y.detTwist ψ hψ := by
    calc
      z = (z.detTwist η hη).detTwist η⁻¹ hη' := (z.detTwist_inv η hη).symm
      _ = (y.detTwist χ hχ).detTwist η⁻¹ hη' :=
        congrArg (fun u : IrrGL Fv => u.detTwist η⁻¹ hη') (hxz.symm.trans hxy)
      _ = y.detTwist ψ hψ := IrrGL.detTwist_mul _ _ _ _ _ _
  have hψ₁ := (IrrGL.depthZero_detTwist_iff v i hi y hy.1 hdy ψ hψ).mp (hrel ▸ hdz)
  have he := tame_cuspidal_parameter_detTwist hα i hi y hy hdy ψ hψ hψ₁ ha (hrel ▸ hb)
  have hchar : ψ.comp α * η.comp α = χ.comp α := by
    apply MonoidHom.ext
    intro s
    change (χ (α s) * (η (α s))⁻¹) * η (α s) = χ (α s)
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hs : IsSmooth (ψ.comp α * η.comp α) := hchar.symm ▸ IsLocalArtin.smooth E Ω hα hχ
  rw [he, WD.lpTwist_mul _ _ _ _ _ hs]
  exact WD.lpTwist_congr a hchar.symm _ _

theorem IsTwistedTameCuspidalParameter.detTwist {x : IrrGL Fv} {a : WD h}
    (ha : IsTwistedTameCuspidalParameter hα x a) (ψ : Fvˣ →* ℂˣ)
    (hψ : IsOpen (ψ.ker : Set Fvˣ)) :
    IsTwistedTameCuspidalParameter hα (x.detTwist ψ hψ)
      (a.lpTwist (ψ.comp α) (IsLocalArtin.smooth E Ω hα hψ)) := by
  obtain ⟨y, b, χ, hχ, hy, hdy, hb, rfl, rfl⟩ := ha
  let hm := isOpen_ker_mul χ ψ hχ hψ
  refine ⟨y, b, χ * ψ, hm, hy, hdy, hb, IrrGL.detTwist_mul _ _ _ _ _ _, ?_⟩
  have hchar : χ.comp α * ψ.comp α = (χ * ψ).comp α := MonoidHom.ext fun _ => rfl
  have hs := hchar.symm ▸ IsLocalArtin.smooth E Ω hα hm
  rw [WD.lpTwist_mul _ _ _ _ _ hs]
  exact WD.lpTwist_congr b hchar _ _

theorem IsTwistedTameCuspidalParameter.irreducible_rank_det {x : IrrGL Fv} {a : WD h}
    (ha : IsTwistedTameCuspidalParameter hα x a) :
    a.Irreducible ∧ a.lpDim = x.1 ∧ a.detChar = (x.centralCharacter v).comp α := by
  obtain ⟨y, b, χ, hχ, _, _, hb, rfl, rfl⟩ := ha
  refine ⟨hb.irreducible.twist _ _, (WD.lpDim_twist b _ _).trans hb.rank, ?_⟩
  apply MonoidHom.ext
  intro σ
  apply Units.ext
  rw [WD.detChar_twist, hb.rank, hb.determinant, IrrGL.centralCharacter_detTwist]
  change (χ (α σ) : ℂ) ^ y.1 * (y.centralCharacter v (α σ) : ℂ) =
    (y.centralCharacter v (α σ) : ℂ) * (χ (α σ) : ℂ) ^ y.1
  exact mul_comm _ _

end GlobalTheory.WeilDeligne

#print axioms GlobalTheory.WeilDeligne.twisted_tame_cuspidal_parameter_unique
