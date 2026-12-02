import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCyclotomicPrincipalUnits
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import GaloisForLFunctions.RHTower.Artin.ArtinSymbolOfACyclotomicCharacterIsTheNormResidue

/-! Large principal cyclotomic orders occur in each rational decomposition group.
Away from the conductor prime use arithmetic Frobenius. At the conductor prime,
total ramification allows a principal-unit generator. -/

noncomputable section

open NumberField IsDedekindDomain IsCyclotomicExtension
open scoped Pointwise

namespace GroundTheory.ProfCoh.CyclotomicLayer

private abbrev principalModulus (p n : ℕ) : ℕ := p ^ (n + principalDepth p)

variable {p r n e : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime]

variable (L : Type*) [Field L] [NumberField L] [NeZero (principalModulus p n)]
  [IsCyclotomicExtension {principalModulus p n} ℚ L]

private theorem natCast_notMem_of_different_prime (w : HeightOneSpectrum (𝓞 L))
    [h : w.asIdeal.LiesOver (Ideal.span {(r : ℤ)})] (hrp : r ≠ p) :
    ((principalModulus p n) : 𝓞 L) ∉ w.asIdeal := by
  intro hm
  have hm' : ((principalModulus p n) : ℤ) ∈ Ideal.span {(r : ℤ)} := by
    rw [h.over, Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact hm
  rw [Ideal.mem_span_singleton] at hm'
  have hd : r ∣ p ^ (n + principalDepth p) := by exact_mod_cast hm'
  have hdp : r ∣ p := hr.out.dvd_of_dvd_pow hd
  exact hrp ((Nat.prime_dvd_prime_iff_eq hr.out hp.out).mp hdp)

theorem exists_stabilizer_dvd_orderOf_principalPower
    (w : HeightOneSpectrum (𝓞 L)) [h : w.asIdeal.LiesOver (Ideal.span {(r : ℤ)})]
    (hn : e + 1 ≤ n)
    (hbound : r ≠ p → r ^ (principalExponent p * p ^ (e - 1)) < (principalModulus p n)) :
    ∃ τ ∈ MulAction.stabilizer Gal(L/ℚ) w.asIdeal,
      p ^ e ∣ orderOf (principalPower p n (Rat.galEquivZMod (principalModulus p n) L τ)) := by
  letI : IsGalois ℚ L := IsCyclotomicExtension.isGalois {principalModulus p n} ℚ L
  letI : w.asIdeal.IsPrime := w.isPrime
  letI : w.asIdeal.IsMaximal := w.isMaximal
  by_cases hrp : r = p
  · subst r
    let τ := (Rat.galEquivZMod (principalModulus p n) L).symm (principalGenerator p n)
    have hcount : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 L)).ncard = 1 := by
      let k := n + principalDepth p - 1
      have hk : k + 1 = n + principalDepth p := by
        have := principalDepth_pos p
        omega
      letI : IsCyclotomicExtension {p ^ (k + 1)} ℚ L := by
        rw [hk]
        infer_instance
      exact Rat.ncard_primesOver_of_prime_pow p k L
    obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.mp hcount
    have hmem : w.asIdeal ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 L) :=
      ⟨w.isPrime, inferInstance⟩
    have hτmem : τ • w.asIdeal ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 L) :=
      ⟨Ideal.IsPrime.smul τ, inferInstance⟩
    rw [hQ, Set.mem_singleton_iff] at hmem hτmem
    refine ⟨τ, MulAction.mem_stabilizer_iff.mpr (hτmem.trans hmem.symm), ?_⟩
    simpa only [τ, MulEquiv.apply_symm_apply] using pow_dvd_orderOf_principalPower_generator (p := p) hn
  · let τ := arithFrobAt ℤ Gal(L/ℚ) w.asIdeal
    have hτ : IsArithFrobAt ℤ τ w.asIdeal := IsArithFrobAt.arithFrobAt _ _ _
    have hτζ := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hτ
      (zeta_spec (principalModulus p n) ℚ L).toInteger_isPrimitiveRoot.pow_eq_one
      (natCast_notMem_of_different_prime L w hrp)
    rw [← h.over, Int.card_ideal_quot] at hτζ
    refine ⟨τ, hτ.mem_stabilizer, pow_dvd_orderOf_principalPower_of_natCast p hr.out.one_lt
      (hbound hrp) _ ?_⟩
    have hpow := (Rat.galEquivZMod_smul_of_pow_eq (principalModulus p n) L τ
      (zeta_spec (principalModulus p n) ℚ L).toInteger_isPrimitiveRoot.pow_eq_one).symm.trans hτζ
    simpa only [ZMod.natCast_zmod_val] using GaloisForLFunctions.natCast_eq_natCast_of_pow_eq_pow
      (zeta_spec (principalModulus p n) ℚ L).toInteger_isPrimitiveRoot hpow

end GroundTheory.ProfCoh.CyclotomicLayer

#print axioms GroundTheory.ProfCoh.CyclotomicLayer.exists_stabilizer_dvd_orderOf_principalPower
