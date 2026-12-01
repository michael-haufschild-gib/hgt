import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicDecompositionImageGenerator
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerFixingSubgroup

/-! For a nonzero cyclotomic twist, local invariants at places above
the coefficient prime are annihilated by a common prime power. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology UpperTheory.V.Kum UpperTheory.V.LDataCardLeFinrank

namespace GlobalTheory.TateLimit

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {l : ℕ} [Fact l.Prime]

theorem exists_kill_localTwistInvariants (D : LData F Ω l) {e : ℤ} (he : e ≠ 0) :
    ∃ c : ℕ, ∀ (v : D.S) (a : QZ l),
      (∀ g, qzTw D e (locFam D.S D.A v g) a = a) → (l : ℤ_[l]) ^ c • a = 0 := by
  have key (v : D.S) : ∃ c : ℕ, ∀ a : QZ l,
      (∀ g, qzTw D e (locFam D.S D.A v g) a = a) → (l : ℤ_[l]) ^ c • a = 0 := by
    have hv : v.val ∈ Above F l := by rw [← D.hS]; exact v.property
    have hA := (valuation_prime_lt_one_iff_above (D.hA v) l).mpr hv
    obtain ⟨g, hg, horder⟩ := exists_mem_Dec_cycZ_infinite_order (F := F) l (D.A v) hA
    let u := (cycZ F Ω l g) ^ (-e)
    have hx : (u : ℤ_[l]) - 1 ≠ 0 := by
      intro h
      have hunit : u = 1 := Units.ext (sub_eq_zero.mp h)
      exact horder (isOfFinOrder_iff_zpow_eq_one.mpr ⟨-e, neg_ne_zero.mpr he, hunit⟩)
    refine ⟨((u : ℤ_[l]) - 1).valuation, fun a ha => ?_⟩
    have hfix := ha ⟨g, hg⟩
    change (qzTw D e).comp (toGS Ω _) g a = a at hfix
    rw [qzTw_comp_toGS] at hfix
    change (u : ℤ_[l]) • a = a at hfix
    have hzero : ((u : ℤ_[l]) - 1) • a = 0 := by
      rw [sub_smul, one_smul, hfix, sub_self]
    rw [PadicInt.unitCoeff_spec hx, mul_smul] at hzero
    exact (Units.isUnit _).smul_eq_zero.mp hzero
  classical
  choose c hc using key
  refine ⟨Finset.univ.sup c, fun v a ha => ?_⟩
  have hle : c v ≤ Finset.univ.sup c := Finset.le_sup (Finset.mem_univ v)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hle
  rw [hk, pow_add, mul_smul, hc v a ha, smul_zero]

end GlobalTheory.TateLimit

#print axioms GlobalTheory.TateLimit.exists_kill_localTwistInvariants
