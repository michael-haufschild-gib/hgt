import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.CyclotomicPrimeDegree
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.SelmerLengthBoundStatements
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.CohomologyBoundLocalTerm
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalTwistInvariantLengthBound
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PoitouTateIntegralLengthBound
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.SelmerLengthBound
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.LayeredIsomorphisms.CyclotomicCohomologySizeBound

/-! A bound on the global Selmer length gives the effective cohomology cardinality bound by adding the local invariants. -/

open NumberField IsDedekindDomain ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology UpperTheory.V UpperTheory.V.ZK

namespace UpperTheory.V.ZK

def SFinal : Prop :=
  GlobalTheory.Published.PoitouTateDuality → LocalFinitenessK → LocalTateDualityK →
    (∃ C, ShaK C) → ∃ C, LemmaK C

theorem sFinal :
    UpperTheory.V.ZK.SFinal := by
  rintro hPT hLF hLTD ⟨C, hC⟩
  obtain ⟨CK, _, hCK⟩ := K.numFin C
  refine ⟨CK, ?_⟩
  intro l _ L Ω _ _ _ _ _ D htc hmu e he
  letI : IsTotallyComplex L := htc
  obtain ⟨s, hs, hslog⟩ := hC l L htc hmu e he
  set n := Module.finrank ℚ L with hn
  have hV := LDataCardLeFinrank.VLen_le_shaLen_add hPT hLF hLTD (LDataCardLeFinrank.ptCase_of_isTotallyComplex L l) D (e : ℤ)
  rw [VLen, LDataCardLeFinrank.shaLen_eq_shaInv, hs] at hV
  have hloc := LDataCardLeFinrank.sum_local_twist_invariant_length_le D (e := e) (by omega)
  have hlen : Module.length ℤ_[l] (H2 (zlTw D ((e : ℤ) + 1))) ≤ ((s + n * (2 + Nat.log l n + e) : ℕ) : ℕ∞) := by
    rw [Nat.cast_add]
    rw [← hn] at hloc
    exact le_trans hV (add_le_add le_rfl hloc)
  have hfl : IsFiniteLength ℤ_[l] (H2 (zlTw D ((e : ℤ) + 1))) := by
    rw [← Module.length_ne_top_iff]
    exact ne_top_of_le_ne_top (ENat.coe_ne_top _) hlen
  obtain ⟨k, hk, hcard⟩ := GlobalTheory.exists_length_eq_and_card_eq_pow_of_isFiniteLength
    ℤ_[l] (H2 (zlTw D ((e : ℤ) + 1))) hfl
  rw [GlobalTheory.card_residueField_padicInt] at hcard
  have hkK : k ≤ s + n * (2 + Nat.log l n + e) := by
    rw [hk] at hlen
    exact_mod_cast hlen
  have hfin : Finite (H2 (zlTw D ((e : ℤ) + 1))) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
  refine ⟨hfin, ?_⟩
  rw [hcard, Nat.cast_pow, Real.log_pow]
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hlogl : 0 ≤ Real.log l := Real.log_nonneg hl1.le
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hD1 : 1 ≤ (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hDR : (1 : ℝ) ≤ (discr L).natAbs := by exact_mod_cast hD1
  have hln : (l : ℝ) ≤ n + 1 := by exact_mod_cast Tower.cyclotomicPrime_le_degree l L hmu
  have hX : Real.log l ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) hln
  have hX0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLog : (Nat.log l n : ℝ) * Real.log l ≤ Real.log ((n : ℝ) + 1) := by
    rw [← Real.log_pow]
    have hpl : ((l : ℝ) ^ Nat.log l n) ≤ n := by exact_mod_cast Nat.pow_log_le_self l (by omega)
    exact Real.log_le_log (by positivity) (by linarith)
  have hY : 1 / 2 ≤ Real.log (2 * ((discr L).natAbs : ℝ)) := by
    have h2 := Real.log_two_gt_d9
    have h3 : Real.log 2 ≤ Real.log (2 * ((discr L).natAbs : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hnum := hCK e n (discr L).natAbs he hn1 hD1
  have hk' : (k : ℝ) ≤ s + n * (2 + Nat.log l n + e) := by exact_mod_cast hkK
  have e1 : (k : ℝ) * Real.log l ≤ (s + n * (2 + Nat.log l n + e)) * Real.log l :=
    mul_le_mul_of_nonneg_right hk' hlogl
  have e2 : (n : ℝ) * (2 + e) * Real.log l ≤ n * (2 + e) * Real.log ((n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have e3 : (n : ℝ) * ((Nat.log l n : ℝ) * Real.log l) ≤ n * Real.log ((n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hLog (by positivity)
  have hcoef : (3 + e : ℝ) ≤ 4 * (2 * e * (2 * e + 3)) * Real.log (2 * ((discr L).natAbs : ℝ)) := by
    have q1 : (3 + e : ℝ) ≤ 4 * (2 * e * (2 * e + 3)) * (1 / 2) := by
      have hBase : (3 + e : ℝ) ≤ 2 * e + 3 := by linarith only [heR]
      have hCoeff : (1 : ℝ) ≤ 4 * e := by linarith only [heR]
      calc
        _ ≤ 2 * (e : ℝ) + 3 := hBase
        _ ≤ (4 * (e : ℝ)) * (2 * e + 3) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hCoeff (by positivity : 0 ≤ 2 * (e : ℝ) + 3)
        _ = _ := by ring
    have q2 : 4 * (2 * e * (2 * e + 3)) * (1 / 2 : ℝ) ≤ 4 * (2 * e * (2 * e + 3)) * Real.log (2 * ((discr L).natAbs : ℝ)) :=
      mul_le_mul_of_nonneg_left hY (by positivity)
    exact q1.trans q2
  have e4 : (n : ℝ) * (3 + e) * Real.log ((n : ℝ) + 1) ≤
      n * (4 * (2 * e * (2 * e + 3)) * Real.log (2 * ((discr L).natAbs : ℝ))) * Real.log ((n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by positivity)) hX0
  linarith only [e1, e2, e3, e4, hnum, hslog]

end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.sFinal
