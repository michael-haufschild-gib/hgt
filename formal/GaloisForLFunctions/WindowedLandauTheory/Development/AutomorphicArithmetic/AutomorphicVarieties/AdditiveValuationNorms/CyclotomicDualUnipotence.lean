import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicCharacterAction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicPrincipalUnitValuation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicCongruenceDepth
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicDualPrimeDivisibility
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicDualFinitePrimeTorsion
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicUnipotentPower

/-! A finite set of prime-torsion characters is fixed at a common
finite layer. A sufficiently high prime power of a cyclotomic
generator therefore acts trivially on the dual modulo the prime. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology UpperTheory.V.Kum UpperTheory.V.FW UpperTheory.V.Tower

namespace UpperTheory.V.PropA

theorem cyclotomicDual_unipotent {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (N c : ℕ) (g : G F Ω)
    (hg : IsLevel l (cycZ F Ω l g : ℤ_[l]) c) (hfin : Module.Finite ℤ_[l] (XN l F Ω N)) :
    Unip (cyclotomicDualRepresentation l N g) := by
  classical
  let D := cyclotomicCharacterModule (F := F) (Ω := Ω) l N
  let T := cyclotomicDualRepresentation (F := F) (Ω := Ω) l N
  have hT := torsFin l D hfin
  choose n hn using exists_cyclotomicLayer_fixing_character (F := F) (Ω := Ω) l N
  let k := hT.toFinset.sup n
  have hmem : g ^ l ^ k ∈ cyclotomicFixingSubgroup F Ω l k := by
    rw [cyclotomicFixingSubgroup_eq_ker_cycMod, MonoidHom.mem_ker]
    change cycZ F Ω l (g ^ l ^ k) ∈ (redU l k).ker
    rw [mem_ker_redU_iff, map_pow, Units.val_pow_eq_pow_val,
      addVal_primePower_sub_one hg, Nat.cast_le]
    exact Nat.le_add_left _ _
  refine ⟨l ^ k, (frob l _ (T g) k).mpr fun x => ?_⟩
  have hzero (χ : D) (hχ : (l : ℤ_[l]) • χ = 0) : ((T g ^ l ^ k - 1) x) χ = 0 := by
    have hk : n χ ≤ k := Finset.le_sup (hT.mem_toFinset.mpr hχ)
    have hFix := hn χ _ ((cyclotomicFixingSubgroup_antitone F Ω l hk)
      ((cyclotomicFixingSubgroup F Ω l k).inv_mem hmem))
    rw [LinearMap.sub_apply, ← map_pow, Module.End.one_apply, LinearMap.sub_apply]
    change cyclotomicDualRepresentation l N (g ^ l ^ k) x χ - x χ = 0
    rw [cyclotomicDualRepresentation_apply, hFix, sub_self]
  obtain ⟨y, hy⟩ := dualDiv l D ((T g ^ l ^ k - 1) x) hzero
  exact ⟨y, by simpa only [pow_one] using hy⟩

end UpperTheory.V.PropA

#print axioms UpperTheory.V.PropA.cyclotomicDual_unipotent
