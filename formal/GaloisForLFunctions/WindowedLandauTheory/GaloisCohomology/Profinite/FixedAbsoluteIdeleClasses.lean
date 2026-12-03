import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleClassLevelMaps
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.FixedIdeleClassDescent

/-! A class in the idele-class direct limit fixed over a number field
descends to that field. -/

namespace GroundTheory.ProfCoh

open GroundTheory.Global GroundTheory.Global.FiniteSubfield GlobalTheory.Reciprocity

theorem exists_ideleClassLimit_of_eq_of_fixed (K : FiniteSubfield) (a : IdeleClassLimit)
    (ha : ∀ g : K.1.fixingSubgroup, g.val • a = a) :
    ∃ b : IdeleClassGroup K.1, IdeleClassLimit.of K b = a := by
  obtain ⟨F, c, hc⟩ := IdeleClassLimit.exists_of a
  obtain ⟨p, hp⟩ := GLevel.exists_le (K := K) F
  let z := ideleClassMap hp c
  have hz : IdeleClassLimit.of p.1 z = a := (IdeleClassLimit.of_ideleClassMap hp c).trans hc
  have hf (σ : Gal(p.1.1/K.1)) : σ • z = z := by
    obtain ⟨g, rfl⟩ := restrictHom_surjective (F := K) (E := p.1) σ
    apply IdeleClassLimit.of_injective p.1
    rw [← classSmul_of_restrictHom, hz, ha]
  obtain ⟨b, hb⟩ := exists_ideleClass_extension_of_fixed z hf
  refine ⟨b, ?_⟩
  rw [← IdeleClassLimit.of_ideleClassMap p.2.1 b]
  exact (congrArg (IdeleClassLimit.of p.1) hb).trans hz

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.exists_ideleClassLimit_of_eq_of_fixed
