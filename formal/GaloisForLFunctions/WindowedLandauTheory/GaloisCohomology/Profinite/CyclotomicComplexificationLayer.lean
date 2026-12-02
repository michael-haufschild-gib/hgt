import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCharacterGaloisLayer
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteRationalCyclotomicCharacter
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! Adjoining fourth roots of unity gives a cyclic extension that
contains a square root of minus one. -/

noncomputable section

namespace GroundTheory.ProfCoh.CyclotomicLayer

open IntermediateField GroundTheory.Global GroundTheory.Global.FiniteSubfield

local notation "ℚ̄" => AlgebraicClosure ℚ

def complexificationLayer (K : FiniteSubfield) : FiniteSubfield :=
  characterLayer K (cyclotomicMod 4) (isOpen_ker_cyclotomicMod 4)

instance (K : FiniteSubfield) : Fact (K ≤ complexificationLayer K) :=
  inferInstanceAs (Fact (K ≤ characterLayer K (cyclotomicMod 4) (isOpen_ker_cyclotomicMod 4)))

instance (K : FiniteSubfield) : IsGalois K.1 (complexificationLayer K).1 :=
  inferInstanceAs (IsGalois K.1 (characterLayer K (cyclotomicMod 4) (isOpen_ker_cyclotomicMod 4)).1)

instance (K : FiniteSubfield) : IsCyclic Gal((complexificationLayer K).1/K.1) := by
  letI := ZMod.isCyclic_units_four
  exact inferInstanceAs (IsCyclic
    Gal((characterLayer K (cyclotomicMod 4) (isOpen_ker_cyclotomicMod 4)).1/K.1))

theorem complexificationLayer_eq_sup (K : FiniteSubfield) :
    (complexificationLayer K).1 = K.1 ⊔ rootsOfUnityField 4 := by
  let E := complexificationLayer K
  have hfix : E.1.fixingSubgroup = K.1.fixingSubgroup ⊓ (rootsOfUnityField 4).fixingSubgroup :=
    (fixingSubgroup_characterLayer K (cyclotomicMod 4) (isOpen_ker_cyclotomicMod 4)).trans
      (congrArg (K.1.fixingSubgroup ⊓ ·) (cyclotomicMod_ker 4))
  calc
    E.1 = fixedField E.1.fixingSubgroup := (InfiniteGalois.fixedField_fixingSubgroup E.1).symm
    _ = fixedField (K.1 ⊔ rootsOfUnityField 4).fixingSubgroup := by rw [hfix, fixingSubgroup_sup]
    _ = _ := InfiniteGalois.fixedField_fixingSubgroup _

theorem exists_sq_eq_neg_one_complexificationLayer (K : FiniteSubfield) :
    ∃ r : (complexificationLayer K).1, r ^ 2 = -1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ̄) two_pos
  have hr₄ : r ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hr]
    simp
  have hm : r ∈ (complexificationLayer K).1 := by
    rw [complexificationLayer_eq_sup]
    exact (le_sup_right : rootsOfUnityField 4 ≤ K.1 ⊔ rootsOfUnityField 4)
      (subset_adjoin ℚ _ hr₄)
  exact ⟨⟨r, hm⟩, Subtype.ext hr⟩

end GroundTheory.ProfCoh.CyclotomicLayer

#print axioms GroundTheory.ProfCoh.CyclotomicLayer.exists_sq_eq_neg_one_complexificationLayer
