import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.TameDepthZeroParameterDual
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.TwistedTameCuspidalParameter
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothDualTransport

/-! Untwisting a smooth contragredient reduces dual
compatibility to the depth-zero case. -/

noncomputable section

open NumberField IsDedekindDomain Matrix Representation
open WindowedLandauTheory.ConjugateSelfDual
open GlobalTheory.Reciprocity GlobalTheory.GLp GlobalTheory.PRep

namespace GlobalTheory.WeilDeligne

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A v}

local notation "Fv" => HeightOneSpectrum.adicCompletion E v

theorem IsTwistedTameCuspidalParameter.smoothDual {α : Weil h →* Fvˣ} (hα : IsLocalArtin E Ω α)
    {p n : ℕ} [Fact p.Prime] (i : ℚ_[p] ≃+* Fv) (hi : Continuous i)
    (π π' : IrrRep (GL (Fin n) Fv)) (e : π'.ρ.Equiv π.ρ.smoothDual)
    (hc' : IrrGL.IsCusp (⟨n, π'.cl⟩ : IrrGL Fv)) {a : WD h}
    (ha : IsTwistedTameCuspidalParameter hα ⟨n, π.cl⟩ a) :
    IsTwistedTameCuspidalParameter hα ⟨n, π'.cl⟩ a.lpDual := by
  obtain ⟨⟨m, u⟩, b, χ, hχ, hcu, hdu, hb, hclass, rfl⟩ := ha
  have hm : m = n := (congrArg Sigma.fst hclass).symm
  subst m
  let δ := χ.comp (GeneralLinearGroup.det (n := Fin n) (R := Fv))
  have hδ : IsOpen (δ.ker : Set (GL (Fin n) Fv)) :=
    hχ.preimage GeneralLinearGroup.continuous_det
  let σ := u.rep
  let σ' := π'.twist δ hδ
  have hσ : (⟨n, σ.cl⟩ : IrrGL Fv) = ⟨n, u⟩ := congrArg (Sigma.mk n) u.cl_rep
  have hπ : π.cl = (σ.twist δ hδ).cl := by
    simp only [IrrRep.cl_twist, σ, IrrCl.cl_rep]
    exact eq_of_heq (Sigma.mk.inj_iff.mp hclass).2
  obtain ⟨eπ⟩ := IrrRep.cl_eq_iff.mp hπ
  have ed := (e.trans eπ.smoothDual).trans (smoothDualScalarTwistEquiv σ.ρ δ hδ)
  have edt := ed.scalarTwist δ
  have hcancel : (σ.ρ.smoothDual.scalarTwist δ⁻¹).scalarTwist δ = σ.ρ.smoothDual := by
    have he : δ⁻¹ * δ = 1 := MonoidHom.ext fun g => inv_mul_cancel (δ g)
    rw [scalarTwist_mul, he, scalarTwist_one]
  have e' : σ'.ρ.Equiv σ.ρ.smoothDual :=
    edt.trans (by rw [hcancel]; exact Representation.Equiv.refl _)
  have hσ' : (⟨n, σ'.cl⟩ : IrrGL Fv) = IrrGL.detTwist (⟨n, π'.cl⟩ : IrrGL Fv) χ hχ := rfl
  have hcu' : IrrGL.IsCusp (⟨n, σ'.cl⟩ : IrrGL Fv) := hσ'.symm ▸ hc'.detTwist χ hχ
  obtain ⟨hd', hb'⟩ := tame_cuspidal_parameter_smoothDual hα i hi σ σ' e'
    (hσ.symm ▸ hcu) hcu' (hσ.symm ▸ hdu) (hσ.symm ▸ hb)
  let hχ' := isOpen_ker_inv χ hχ
  refine ⟨⟨n, σ'.cl⟩, b.lpDual, χ⁻¹, hχ', hcu', hd', hb', ?_, ?_⟩
  · rw [hσ']
    exact (IrrGL.detTwist_inv _ χ hχ).symm
  · have he : (χ.comp α)⁻¹ = (χ⁻¹).comp α := MonoidHom.ext fun _ => rfl
    rw [WD.lpDual_twist _ _ _ (he.symm ▸ IsLocalArtin.smooth E Ω hα hχ')]
    exact WD.lpTwist_congr _ he _ _

end GlobalTheory.WeilDeligne

#print axioms GlobalTheory.WeilDeligne.IsTwistedTameCuspidalParameter.smoothDual
