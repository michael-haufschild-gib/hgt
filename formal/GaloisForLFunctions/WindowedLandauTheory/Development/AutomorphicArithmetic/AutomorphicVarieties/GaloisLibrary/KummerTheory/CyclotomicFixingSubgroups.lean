import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicTowerLevels
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.AbsoluteWeilBaseChange
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicInertiaAwayFromConductor
import Mathlib.FieldTheory.Galois.Infinite

/-! Fixing subgroups of the cyclotomic levels form a descending chain.
Inertia away from the cyclotomic prime belongs to the intersection. -/

noncomputable section

open NumberField Polynomial IntermediateField
open WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal

namespace UpperTheory.V.Kum

variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime]

abbrev cyclotomicFixingSubgroup (n : ℕ) : Subgroup (G F Ω) := (Fn F Ω l n).fixingSubgroup

def infiniteCyclotomicFixingSubgroup : Subgroup (G F Ω) :=
  ⨅ n, cyclotomicFixingSubgroup F Ω l n

theorem fn_monotone : Monotone (Fn F Ω l) := by
  intro n m hnm
  apply IntermediateField.adjoin.mono _
  intro z hz
  have hl : l.Prime := Fact.out
  have hpoly (j : ℕ) : (X ^ l ^ j - 1 : F[X]) ≠ 0 := by
    simpa only [C_1] using X_pow_sub_C_ne_zero (pow_pos hl.pos j) (1 : F)
  rw [mem_rootSet_of_ne (hpoly n)] at hz
  rw [mem_rootSet_of_ne (hpoly m)]
  simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at hz ⊢
  obtain ⟨k, hk⟩ := pow_dvd_pow l hnm
  rw [hk, pow_mul, hz, one_pow]

theorem cyclotomicFixingSubgroup_antitone : Antitone (cyclotomicFixingSubgroup F Ω l) :=
  fun _ _ h => IntermediateField.fixingSubgroup_antitone (fn_monotone F Ω l h)

theorem isClosed_cyclotomicFixingSubgroup (n : ℕ) :
    IsClosed (cyclotomicFixingSubgroup F Ω l n : Set (G F Ω)) :=
  (Fn F Ω l n).fixingSubgroup_isClosed

theorem inertia_le_infiniteCyclotomicFixingSubgroup (A : ValuationSubring Ω)
    (hA : ¬ A.valuation (l : Ω) < 1) :
    Ine (F := F) A ≤ infiniteCyclotomicFixingSubgroup F Ω l := by
  intro σ hσ
  rw [infiniteCyclotomicFixingSubgroup, Subgroup.mem_iInf]
  intro n
  letI : NeZero (l ^ n) := ⟨pow_ne_zero n (Fact.out : l.Prime).ne_zero⟩
  letI := (fnCyc F Ω l n).1
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  exact FW.inertia_fixes_cyclotomic (m := l ^ n) (Fn F Ω l n).val A
    (by rw [Nat.cast_pow, map_pow, le_antisymm (valuation_natCast_le_one A l) (not_lt.mp hA), one_pow]; exact lt_irrefl _)
    hσ ⟨x, hx⟩

theorem continuous_cyclotomicFixingSubgroup_equiv_symm (n : ℕ) :
    Continuous (Fn F Ω l n).fixingSubgroupEquiv.symm :=
  (GlobalTheory.Reciprocity.continuous_absolute_restrictScalars (K := F)
    (L := Fn F Ω l n) (Ω := Ω)).subtype_mk _

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.inertia_le_infiniteCyclotomicFixingSubgroup
