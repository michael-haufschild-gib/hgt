import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.QuadraticCyclotomicRankStep
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring

/-! The base field obtained by adjoining the fourth roots of unity
and two quadratic subfields has degree at most eight times the
original abelian degree. -/

namespace UpperTheory.V.Two

private theorem deg_sup_le (A B : AbF) : (A.sup B).deg ≤ A.deg * B.deg := by
  letI : NeZero (A.m * B.m) := ⟨(Nat.mul_pos A.pos B.pos).ne'⟩
  have hA := A.H.index_comap_of_surjective (ZMod.unitsMap_surjective (dvd_mul_right A.m B.m))
  have hB := B.H.index_comap_of_surjective (ZMod.unitsMap_surjective (dvd_mul_left B.m A.m))
  unfold AbF.deg
  rw [← hA, ← hB]
  exact Subgroup.index_inf_le

private theorem deg_cyc_four : (AbF.cyc 4).deg = 2 := by
  change (⊥ : Subgroup (ZMod 4)ˣ).index = 2
  rw [Subgroup.index_bot, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change Nat.totient (2 ^ (1 + 1)) = 2
  exact Nat.totient_prime_pow_succ Nat.prime_two 1

theorem base2_deg_le (M : AbF) (q d : ℕ) [Fact q.Prime] [Fact d.Prime] :
    (base2 M q d).deg ≤ 8 * M.deg := by
  have hI : (withI M).deg ≤ M.deg * 2 := by
    change (M.sup (AbF.cyc 4)).deg ≤ _
    rw [← deg_cyc_four]
    exact deg_sup_le _ _
  have hq := Nat.le_of_dvd two_pos (quad_deg_dvd_two q)
  have hd := Nat.le_of_dvd two_pos (quad_deg_dvd_two d)
  calc
    (base2 M q d).deg ≤ ((withI M).sup (AbF.quad q)).deg * (AbF.quad d).deg :=
      deg_sup_le _ _
    _ ≤ ((withI M).deg * (AbF.quad q).deg) * 2 := Nat.mul_le_mul (deg_sup_le _ _) hd
    _ ≤ (M.deg * 2 * 2) * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hI hq)
    _ = 8 * M.deg := by ring

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.base2_deg_le
