import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.StickelbergerTheorem.CyclotomicPrimeConjugates
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.StickelbergerTheorem.CyclotomicResidueCharacters
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.FieldTheory.Finite.Basic

/-! The conjugate primes over a residue-degree-one unramified prime multiply to its principal ideal. -/

open NumberField IsDedekindDomain UpperTheory.V.Stick

theorem UpperTheory.V.Stick.red :
    ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 K)),
    (Ideal.absNorm P = p → ∃ π : 𝓞 K →+* ZMod p, RingHom.ker π = P) ∧
    ∀ π : 𝓞 K →+* ZMod p, RingHom.ker π = P → Ideal.absNorm P = p ∧ P.IsMaximal ∧ Prime P ∧ (p : 𝓞 K) ∈ P := by
  intro K _ _ p hp P
  have hpp : p.Prime := hp.out
  have hcard : ∀ π : 𝓞 K →+* ZMod p, Function.Surjective π := fun π x => by
    refine ⟨(x.val : 𝓞 K), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun h => ?_, fun π hπ => ?_⟩
  · have hfin : Finite (𝓞 K ⧸ P) := by
      rw [← Ideal.absNorm_ne_zero_iff, h]
      exact hpp.ne_zero
    let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
    have hc : Fintype.card (𝓞 K ⧸ P) = p := by
      rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, h]
    let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hpp hc
    refine ⟨(e.symm : (𝓞 K ⧸ P) →+* ZMod p).comp (Ideal.Quotient.mk P), ?_⟩
    rw [RingHom.ker_comp_of_injective _ e.symm.injective, Ideal.mk_ker]
  · have hs := hcard π
    have e : (𝓞 K ⧸ P) ≃+* ZMod p := hπ ▸ RingHom.quotientKerEquivOfSurjective hs
    have hn : Ideal.absNorm P = p := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr e.toEquiv, Nat.card_zmod]
    have hmax : P.IsMaximal := hπ ▸ RingHom.ker_isMaximal_of_surjective π hs
    refine ⟨hn, hmax, ?_, ?_⟩
    · refine Ideal.prime_of_isPrime ?_ hmax.isPrime
      rintro rfl
      rw [Ideal.absNorm_bot] at hn
      exact hpp.ne_zero hn.symm
    · rw [← hπ, RingHom.mem_ker, map_natCast, ZMod.natCast_self]

theorem UpperTheory.V.Stick.splitInj :
    ∀ (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K] (p : ℕ) [Fact p.Prime] (π : 𝓞 K →+* ZMod p), p.Coprime M →
    Function.Injective (conjI M K (RingHom.ker π)) := by
  intro M _ K _ _ _ p _ π hp a b hab
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hz := (IsCyclotomicExtension.zeta_spec M ℚ K).toInteger_isPrimitiveRoot
  obtain ⟨hπz, -⟩ := redRoot (𝓞 K) p π M _ hp hz
  have key : ∀ x : 𝓞 K, π (sgO M K a x) = π (sgO M K b x) := by
    intro x
    have h1 : x - ((π (sgO M K a x)).val : 𝓞 K) ∈ conjI M K (RingHom.ker π) a := by
      simp only [conjI, Ideal.mem_comap, RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
    rw [hab] at h1
    simp only [conjI, Ideal.mem_comap, RingHom.mem_ker, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_eq_zero] at h1
    exact h1.symm
  have h2 := key (IsCyclotomicExtension.zeta_spec M ℚ K).toInteger
  rw [sgO_apply _ _ _ hz.pow_eq_one, sgO_apply _ _ _ hz.pow_eq_one, map_pow, map_pow] at h2
  exact Units.ext (ZMod.val_injective _ (hπz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2))

theorem UpperTheory.V.Stick.splitProd :
    ∀ (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K] (p : ℕ) [Fact p.Prime] (π : 𝓞 K →+* ZMod p), p.Coprime M →
    (∀ t, Prime (conjI M K (RingHom.ker π) t)) ∧ ∏ t, conjI M K (RingHom.ker π) t = Ideal.span {(p : 𝓞 K)} := by
  intro M _ K _ _ _ p _ π hcop
  classical
  have hker : ∀ t, conjI M K (RingHom.ker π) t = RingHom.ker (π.comp (sgO M K t : 𝓞 K →+* 𝓞 K)) := by
    intro t
    ext x
    simp [conjI, RingHom.mem_ker]
  have hfact : ∀ t, Ideal.absNorm (conjI M K (RingHom.ker π) t) = p ∧ (conjI M K (RingHom.ker π) t).IsMaximal ∧
      Prime (conjI M K (RingHom.ker π) t) ∧ (p : 𝓞 K) ∈ conjI M K (RingHom.ker π) t := fun t =>
    (red K p (conjI M K (RingHom.ker π) t)).2 _ (hker t).symm
  refine ⟨fun t => (hfact t).2.2.1, ?_⟩
  have hinj := splitInj M K p π hcop
  have hdvd : ∏ t, conjI M K (RingHom.ker π) t ∣ Ideal.span {(p : 𝓞 K)} := by
    apply Fintype.prod_dvd_of_coprime
    · intro s t hst
      haveI := (hfact s).2.1
      haveI := (hfact t).2.1
      exact Ideal.isCoprime_of_isMaximal (fun h => hst (hinj h))
    · intro t
      rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
      exact (hfact t).2.2.2
  obtain ⟨Q, hQ⟩ := hdvd
  have hfr : Module.finrank ℚ K = M.totient :=
    IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne M)))
  have hnp : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ M.totient := by
    rw [Ideal.absNorm_span_singleton]
    have e : ((p : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
    rw [e, Algebra.norm_algebraMap, RingOfIntegers.rank, hfr]
    simp [Int.natAbs_pow]
  have hnprod : Ideal.absNorm (∏ t, conjI M K (RingHom.ker π) t) = p ^ M.totient := by
    rw [map_prod, Finset.prod_congr rfl (fun t _ => (hfact t).1), Finset.prod_const, Finset.card_univ,
      ZMod.card_units_eq_totient]
  have hQ1 : Ideal.absNorm Q = 1 := by
    have h := congrArg Ideal.absNorm hQ
    rw [map_mul, hnp, hnprod] at h
    have hp0 : p ^ M.totient ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp0) (h.symm.trans (mul_one _).symm)
  rw [Ideal.absNorm_eq_one_iff] at hQ1
  rw [hQ, hQ1, Ideal.mul_top]

#print axioms UpperTheory.V.Stick.red
#print axioms UpperTheory.V.Stick.splitProd
