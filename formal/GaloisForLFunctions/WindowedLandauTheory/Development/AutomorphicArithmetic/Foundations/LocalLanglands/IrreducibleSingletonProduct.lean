import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.NormalizedParabolicProduct
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.NormalizedParabolicSingleton
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CosocleEquivalenceTransport

/-! The normalized product of one irreducible class has that class as its cosocle. -/

noncomputable section

open NumberField IsDedekindDomain Representation

namespace GlobalTheory.GLp

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => HeightOneSpectrum.adicCompletion F v

theorem isCosocle_prodIrr_finOne (x : IrrGL Fv) (hd : ∑ _ : Fin 1, x.1 = x.1) :
    IsCosocle x.2.rep.ρ (prodIrr v (fun _ : Fin 1 => x) (finSigmaFinEquiv.trans (finCongr hd))) := by
  let e := finSigmaFinEquiv.trans (finCongr hd)
  have he (i : Fin 1) (j : Fin x.1) : e ⟨i, j⟩ = j := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Fin.ext
    simp [e, finSigmaFinEquiv_apply]
  change IsCosocle x.2.rep.ρ
    (normalizedParabolicInduction v (fun _ : Fin 1 => x.1) e (fun _ => x.2.rep.ρ))
  exact (isCosocle_self x.2.rep.irr).of_equiv (Representation.Equiv.refl _)
    (normalizedParabolicInductionFinOneEquiv v e x.2.rep.ρ x.2.rep.smooth he)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.isCosocle_prodIrr_finOne
