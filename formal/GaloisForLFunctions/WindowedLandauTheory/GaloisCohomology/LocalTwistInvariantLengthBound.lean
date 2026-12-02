import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalTwistInvariantsExponent
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicLengthOfFiniteFiltrations
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.CyclotomicFiniteLevelCohomology
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.PadicQuotientTorsion
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.PrincipalPadicUnit

/-! A bounded power of a rational inertia element fixes the base field.
The depth of its cyclotomic twist bounds the length of the local invariants. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology UpperTheory.V.Kum UpperTheory.V.Tower UpperTheory.V.PropA

namespace UpperTheory.V.LDataCardLeFinrank

private theorem addVal_natCast_le (l m : ℕ) [Fact l.Prime] (hm : m ≠ 0) :
    vl l (m : ℤ_[l]) ≤ (padicValNat l m : ℕ∞) := by
  by_contra! h
  have hle : ((padicValNat l m + 1 : ℕ) : ℕ∞) ≤ vl l (m : ℤ_[l]) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt h
  have hdiv : (l : ℤ_[l]) ^ (padicValNat l m + 1) ∣ (m : ℤ_[l]) := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, PadicInt.irreducible_p.addVal_pow]
    exact hle
  have hm' : l ^ (padicValNat l m + 1) ∣ m := by
    have hr : PadicInt.toZModPow (padicValNat l m + 1) (m : ℤ_[l]) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact hdiv
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at hr
    exact hr
  exact pow_succ_padicValNat_not_dvd hm hm'

private theorem length_le_of_killed_by_padicPower (l r : ℕ) [Fact l.Prime]
    (M : Submodule ℤ_[l] (QZ l)) (hr : ∀ x : M, (l : ℤ_[l]) ^ r • x.val = 0) :
    Module.length ℤ_[l] M ≤ (r : ℕ∞) := by
  classical
  obtain ⟨ι, -, hι, -⟩ := zmodToQZ l r
  have hx (x : M) : ∃ z, ι z = x.val := (hι _).2 (hr x)
  choose f hf using hx
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [← hf x, ← hf y, he]
  haveI : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  haveI : Finite M := Finite.of_injective f hinj
  obtain ⟨s, hs, hcard⟩ := GlobalTheory.exists_length_eq_and_card_eq_pow ℤ_[l] M
  have hle := Nat.card_le_card_of_injective f hinj
  rw [hcard, GlobalTheory.card_residueField_padicInt, Nat.card_zmod] at hle
  rw [hs]
  exact_mod_cast (Nat.pow_le_pow_iff_right (Fact.out : l.Prime).one_lt).mp hle

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {l : ℕ} [Fact l.Prime]

private theorem exists_bounded_inertia_power (A : ValuationSubring Ω)
    (hA : A.valuation (l : Ω) < 1) (u : ℤ_[l]ˣ) :
    ∃ (g : Ine (F := F) A) (r : ℕ), 0 < r ∧ r ≤ Module.finrank ℚ F ∧
      cycZ F Ω l g.val = u ^ r := by
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  letI : IsScalarTower ℚ F Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : IsAlgClosure ℚ Ω := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ F Ω⟩
  obtain ⟨σ, hσ, hred⟩ := exists_inertia_cycZ_rat Ω l A hA u
  let K := (IsScalarTower.toAlgHom ℚ F Ω).fieldRange
  let e := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ F Ω)
  letI : FiniteDimensional ℚ K := e.toLinearEquiv.finiteDimensional
  have hK : K.fixingSubgroup.index = Module.finrank ℚ F :=
    (IntermediateField.finrank_eq_fixingSubgroup_index K).symm.trans e.toLinearEquiv.finrank_eq.symm
  obtain ⟨r, hr, hrK, hfix⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (hK.trans_ne Module.finrank_pos.ne') σ
  let g : G F Ω := AlgEquiv.ofRingEquiv (f := (σ ^ r).toRingEquiv) fun x =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix _ ⟨x, rfl⟩
  refine ⟨⟨g, (Ine (F := ℚ) A).pow_mem hσ r⟩, r, hr, hrK.trans_eq hK, ?_⟩
  change cycZ ℚ Ω l (σ ^ r) = u ^ r
  rw [map_pow, hred]

theorem local_twist_invariant_length_le (D : LData F Ω l) (v : D.S) {e : ℕ} (he : e ≠ 0) :
    Module.length ℤ_[l] (H0 ((qzTw D (e : ℤ)).comp (locFam D.S D.A v))) ≤
      ((2 + Nat.log l (Module.finrank ℚ F) + e : ℕ) : ℕ∞) := by
  have hA := (valuation_prime_lt_one_iff_above (D.hA v) l).mpr
    ((GlobalTheory.TateLimit.mem_above D v.val).1 v.property)
  obtain ⟨u, hu⟩ := exists_principalPadicUnit l 2 (by omega)
  have hlevel : IsLevel l (u : ℤ_[l]) 2 :=
    ⟨by rw [hu, add_sub_cancel_left, vl, PadicInt.irreducible_p.addVal_pow], by omega, fun _ => le_rfl⟩
  obtain ⟨g, r, hr, hrF, hg⟩ := exists_bounded_inertia_power (F := F) (l := l) (D.A v) hA u
  let b := 2 + Nat.log l (Module.finrank ℚ F) + e
  apply length_le_of_killed_by_padicPower
  intro x
  let t : Dec (F := F) (D.A v) := ⟨g.val⁻¹, (Dec (F := F) (D.A v)).inv_mem (Ine_le_Dec _ g.property)⟩
  have hx := (Representation.mem_invariants _ _).1 x.property t
  change (qzTw D (e : ℤ)).comp (toGS Ω _) g.val⁻¹ x.val = x.val at hx
  rw [qzTw_comp_toGS] at hx
  change (((cycZ F Ω l g.val⁻¹ ^ (-(e : ℤ))) : ℤ_[l]ˣ) : ℤ_[l]) • x.val = x.val at hx
  rw [map_inv, inv_zpow', neg_neg, zpow_natCast, hg, ← pow_mul, Units.val_pow_eq_pow_val] at hx
  have hz : ((u : ℤ_[l]) ^ (r * e) - 1) • x.val = 0 := by rw [sub_smul, one_smul, hx, sub_self]
  have hvr : padicValNat l r ≤ Nat.log l (Module.finrank ℚ F) :=
    (padicValNat_le_nat_log _).trans (Nat.log_mono_right hrF)
  have hve : padicValNat l e ≤ e :=
    (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero he) pow_padicValNat_dvd)
  have hv := addVal_natCast_le l (r * e) (Nat.mul_ne_zero hr.ne' he)
  rw [padicValNat.mul hr.ne' he] at hv
  have hb : vl l ((u : ℤ_[l]) ^ (r * e) - 1) ≤ (b : ℕ∞) := by
    rw [addVal_power_sub_one hlevel]
    have hn : 2 + (padicValNat l r + padicValNat l e) ≤ b := by
      simpa only [b, Nat.add_assoc] using Nat.add_le_add_left (Nat.add_le_add hvr hve) 2
    have hcoe := ENat.coe_le_coe.mpr hn
    exact (add_le_add (le_rfl : (2 : ℕ∞) ≤ 2) hv).trans
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hcoe)
  obtain ⟨z, hz'⟩ : ((u : ℤ_[l]) ^ (r * e) - 1) ∣ (l : ℤ_[l]) ^ b := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, PadicInt.irreducible_p.addVal_pow]
    exact hb
  rw [hz', mul_comm, mul_smul, hz, smul_zero]

theorem cardAbove (D : LData F Ω l) : D.S.card ≤ Module.finrank ℚ F := by
  classical
  have hp : l.Prime := Fact.out
  have hp0 : (Ideal.span {(l : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hmax : (Ideal.span {(l : ℤ)} : Ideal ℤ).IsMaximal := inferInstance
  refine (Finset.card_le_card_of_injOn
    (t := IsDedekindDomain.primesOverFinset (Ideal.span {(l : ℤ)}) (𝓞 F))
    HeightOneSpectrum.asIdeal ?_ ?_).trans (Ideal.card_primesOverFinset_le_finrank (𝓞 F) ℚ F hp0)
  · intro p hp
    rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0]
    have := p.isPrime
    refine ⟨p.isPrime, ⟨hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_⟩⟩
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact (GlobalTheory.TateLimit.mem_above D p).1 hp
  · intro p _ p' _ h
    exact HeightOneSpectrum.ext h

theorem sum_local_twist_invariant_length_le (D : LData F Ω l) {e : ℕ} (he : e ≠ 0) :
    sumLocalH0TwistLength D (e : ℤ) ≤
      ((Module.finrank ℚ F * (2 + Nat.log l (Module.finrank ℚ F) + e) : ℕ) : ℕ∞) := by
  classical
  let b := 2 + Nat.log l (Module.finrank ℚ F) + e
  calc
    _ ≤ ∑ _ : D.S, (b : ℕ∞) := Finset.sum_le_sum fun v _ => local_twist_invariant_length_le D v he
    _ = ((D.S.card * b : ℕ) : ℕ∞) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right b (cardAbove D)

end UpperTheory.V.LDataCardLeFinrank

#print axioms UpperTheory.V.LDataCardLeFinrank.sum_local_twist_invariant_length_le
