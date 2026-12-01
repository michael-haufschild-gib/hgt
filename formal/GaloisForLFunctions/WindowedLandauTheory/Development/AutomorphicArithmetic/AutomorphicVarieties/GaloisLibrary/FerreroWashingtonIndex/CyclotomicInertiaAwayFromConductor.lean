import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.Global

/-! Inertia fixes the images of cyclotomic extensions of order
invertible in the residue field. -/

open NumberField
open WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal

namespace UpperTheory.V.FW

theorem inertia_fixes_cyclotomic {F K Ω : Type*} [Field F] [NumberField F] [Field K] [Field Ω]
    [Algebra F K] [Algebra F Ω] {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} F K]
    (j : K →ₐ[F] Ω) (A : ValuationSubring Ω) (hm : ¬ A.valuation (m : Ω) < 1)
    {σ : G F Ω} (hσ : σ ∈ Ine (F := F) A) (x : K) : σ (j x) = j x := by
  have hx := IsCyclotomicExtension.adjoin_roots (S := {m}) (A := F) (B := K) x
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨n, hn, _, hy⟩ := hy
    have hnm : n = m := hn
    subst n
    have hpow : (j y) ^ m = 1 := by rw [← map_pow, hy, map_one]
    exact eq_of_pow_eq_one A hm (by rw [← map_pow, hpow, map_one]) hpow
      (hσ.2 (j y) (valuation_eq_one_of_pow_eq_one A (NeZero.ne m) hpow).le)
  | algebraMap a => rw [j.commutes, σ.commutes]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.inertia_fixes_cyclotomic
