import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.ProcyclicCocycleRestriction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerFixingSubgroup
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicImageGenerator
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.PadicQuotientDivisibility
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicPrincipalUnitValuation

/-! At a valid cyclotomic depth, a nonzero twist makes coboundary
evaluation at the generator surjective. Thus restriction to the
infinite cyclotomic fixing group is injective on first cohomology. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology UpperTheory.V.PropA UpperTheory.V.Tower

namespace UpperTheory.V.Kum

theorem unit_zpow_ne_one_of_isLevel {l : ℕ} [Fact l.Prime] {u : ℤ_[l]ˣ} {c : ℕ}
    (hu : IsLevel l (u : ℤ_[l]) c) {e : ℤ} (he : e ≠ 0) : u ^ e ≠ 1 := by
  have hpow (n : ℕ) (hn : 0 < n) : u ^ n ≠ 1 := by
    intro h
    have hz := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, Units.val_one, ← sub_eq_zero] at hz
    have ht := addVal_power_sub_one hu n
    rw [hz] at ht
    have hn' : (n : ℤ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hfin : vl l (n : ℤ_[l]) ≠ ⊤ := by
      intro htop
      change IsDiscreteValuationRing.addVal ℤ_[l] (n : ℤ_[l]) = ⊤ at htop
      rw [IsDiscreteValuationRing.addVal_eq_top_iff] at htop
      exact hn' htop
    change IsDiscreteValuationRing.addVal ℤ_[l] 0 = _ at ht
    rw [IsDiscreteValuationRing.addVal_zero] at ht
    exact (ENat.add_eq_top.mp ht.symm).elim (ENat.coe_ne_top _) hfin
  have hn : 0 < e.natAbs := Int.natAbs_pos.mpr he
  obtain ⟨n, rfl | rfl⟩ := e.eq_nat_or_neg
  · simpa only [zpow_natCast] using hpow n (by simpa using hn)
  · rw [zpow_neg, zpow_natCast]
    exact fun h => hpow n (by simpa using hn) (inv_eq_one.mp h)

theorem resH1_cyclotomicKernel_injective
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (hF : HasMuQ l F) {e : ℤ} (he : e ≠ 0) :
    Function.Injective (resH1 (UpperTheory.V.LDataCardLeFinrank.absoluteQzTwist F Ω l e)
      (cycZ F Ω l).ker.subtype continuous_subtype_val) := by
  obtain ⟨g, hgen, hlevel, -⟩ := exists_cycZ_generator F Ω l hF
  let ρ := UpperTheory.V.LDataCardLeFinrank.absoluteQzTwist F Ω l e
  apply resH1_injective_of_procyclic_image ρ
    (UpperTheory.V.LDataCardLeFinrank.contAction_absoluteQzTwist F Ω l e)
    (cycZ F Ω l) (continuous_cycZ F Ω l) g hgen.le
  · intro h hh
    apply LinearMap.ext
    intro x
    change ((cycZ F Ω l h ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • x = x
    rw [MonoidHom.mem_ker.mp hh, one_zpow, Units.val_one, one_smul]
  · have hn : ((cycZ F Ω l g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h => unit_zpow_ne_one_of_isLevel hlevel (neg_ne_zero.mpr he) (Units.ext h)
    intro x
    obtain ⟨m, hm⟩ := (qzBasic l).1 _ hn x
    refine ⟨m, ?_⟩
    change ((cycZ F Ω l g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • m - m = x
    simpa only [sub_smul, one_smul] using hm

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.resH1_cyclotomicKernel_injective
