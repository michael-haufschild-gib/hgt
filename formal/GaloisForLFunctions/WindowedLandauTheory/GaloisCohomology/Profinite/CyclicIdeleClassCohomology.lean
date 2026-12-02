import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleClassTateZero
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleClassHerbrandQuotient
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicCohomologyTateComparison

/-! For a cyclic number-field extension, the first cohomology of
idele classes is zero and the second has order the extension degree. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory CategoryTheory.Limits NumberField GlobalTheory.Reciprocity
open GroundTheory.Global GroundTheory.GroupCoh GroundTheory.LocalField

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]

local notation "G" => Gal(L/K)
local instance : CommGroup G := IsCyclic.commGroup
local instance : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L

theorem natCard_ideleClassTateNegOne :
    Nat.card (TateNegOne G (IdeleClassGroup L)) = 1 := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨hfin, h⟩ := cycHerbrand_ideleClassRep (K := K) σ hσ
  letI := ((hasHerbrandQuotient_iff hσ).mp hfin).2
  have hvalue : cycHerbrand (Representation.ofMulDistribMulAction G (IdeleClassGroup L)) σ =
      (Module.finrank K L : ℚ) := h
  rw [cycHerbrand_ofMulDistribMulAction hσ, natCard_ideleClassTateZero K L] at hvalue
  have hd : (Module.finrank K L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hn : (Nat.card (TateNegOne G (IdeleClassGroup L)) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have he := (div_eq_iff hn).mp hvalue
  have h1 : (Nat.card (TateNegOne G (IdeleClassGroup L)) : ℚ) = 1 :=
    mul_left_cancel₀ hd (he.symm.trans (mul_one _).symm)
  exact_mod_cast h1

theorem isZero_groupCohomology_one_ideleClassRep_of_isCyclic :
    IsZero (groupCohomology (ideleClassRep K L) 1) := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G)
  have hc := natCard_ideleClassTateNegOne K L
  have hcyc : Nat.card (CycTateNegOne (ideleClassRep K L).ρ σ) = 1 :=
    (natCard_tateNegOne_eq hσ).symm.trans hc
  have hcoh : Nat.card (groupCohomology (ideleClassRep K L) 1) = 1 :=
    (Nat.card_congr (cycTateNegOneEquivGroupCohomologyOne
      (ideleClassRep K L) σ hσ).toEquiv).symm.trans hcyc
  letI := (Nat.card_eq_one_iff_unique.mp hcoh).1
  exact ModuleCat.isZero_of_subsingleton _

theorem natCard_groupCohomology_two_ideleClassRep_of_isCyclic :
    Nat.card (groupCohomology (ideleClassRep K L) 2) = Module.finrank K L := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G)
  calc
    Nat.card (groupCohomology (ideleClassRep K L) 2) =
        Nat.card (CycTateZero (ideleClassRep K L).ρ σ) :=
      (Nat.card_congr (cycTateZeroEquivGroupCohomologyTwo (ideleClassRep K L) σ hσ).toEquiv).symm
    _ = Nat.card (TateZero G (IdeleClassGroup L)) := (natCard_tateZero_eq hσ).symm
    _ = _ := natCard_ideleClassTateZero K L

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.isZero_groupCohomology_one_ideleClassRep_of_isCyclic
#print axioms GroundTheory.ProfCoh.natCard_groupCohomology_two_ideleClassRep_of_isCyclic
