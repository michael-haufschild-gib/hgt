import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleClassLevelMaps
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerMapAlongEmbedding

/-! Restriction of an automorphism through the embeddings of two
finite Galois levels agrees with restriction through the smaller level. -/

noncomputable section

namespace GroundTheory.ProfCoh

open GroundTheory.Global FiniteSubfield

local notation "ℚ̄" => AlgebraicClosure ℚ

variable {K : FiniteSubfield} {F Ω : Type} [Field F] [Field Ω]
  [Algebra K.1 F] [Algebra K.1 Ω] [Algebra F Ω] [IsScalarTower K.1 F Ω]

def finiteLevelFieldEmbedding (ι : ℚ̄ →ₐ[K.1] Ω) (p : GLevel K) : p.1.1 →ₐ[K.1] Ω :=
  letI : IsScalarTower K.1 p.1.1 ℚ̄ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  ι.comp (IsScalarTower.toAlgHom K.1 p.1.1 ℚ̄)

theorem levelRestrict_comp_galRestrictAlong (ι : ℚ̄ →ₐ[K.1] Ω) {p q : GLevel K} (h : p ≤ q) :
    letI : Fact (p.1 ≤ q.1) := ⟨h⟩
    (levelRestrict K p.1 q.1).comp (galRestrictAlong K.1 F q.1.1 Ω (finiteLevelFieldEmbedding ι q)) =
      galRestrictAlong K.1 F p.1.1 Ω (finiteLevelFieldEmbedding ι p) := by
  letI : Fact (p.1 ≤ q.1) := ⟨h⟩
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro x
  let ep := finiteLevelFieldEmbedding ι p
  let eq := finiteLevelFieldEmbedding ι q
  apply ep.injective
  have he (y : p.1.1) : eq (algebraMap p.1.1 q.1.1 y) = ep y := rfl
  change ep (levelRestrict K p.1 q.1 (galRestrictAlong K.1 F q.1.1 Ω eq σ) x) =
    ep (galRestrictAlong K.1 F p.1.1 Ω ep σ x)
  calc
    _ = eq (algebraMap p.1.1 q.1.1 (levelRestrict K p.1 q.1
          (galRestrictAlong K.1 F q.1.1 Ω eq σ) x)) := (he _).symm
    _ = σ (ep x) := by rw [coe_levelRestrict_apply, galRestrictAlong_commutes, he]
    _ = _ := (galRestrictAlong_commutes K.1 F p.1.1 Ω ep σ x).symm

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.levelRestrict_comp_galRestrictAlong
