import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.IndexTwoCohomologyKernel
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.PadicQuotientSubquotientLength

/-! An index-two restriction kernel for p-adic quotient coefficients
has length at most one. -/

noncomputable section

open ReciprocityTheory.Gal WindowedLandauTheory.GaloisCohomology

namespace UpperTheory.V.Two

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem length_ker_resH1_le_one {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : Representation ℤ_[2] G (QZ 2)) (H : Subgroup G)
    (hρ : ContAction ρ) (hH : H.index ∣ 2) :
    Module.length ℤ_[2]
      (LinearMap.ker (resH1 ρ H.subtype continuous_subtype_val)) ≤ 1 := by
  obtain ⟨S, j, hj, h₂⟩ := restrictionKernel_embeds_in_invariant_quotient ρ H hρ hH
  exact UpperTheory.V.Kum.length_le_one_of_padicQuotient_subquotient 2
    (H0 (ρ.comp H.subtype)) S.mkQ j (Submodule.mkQ_surjective _) hj h₂

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.length_ker_resH1_le_one
