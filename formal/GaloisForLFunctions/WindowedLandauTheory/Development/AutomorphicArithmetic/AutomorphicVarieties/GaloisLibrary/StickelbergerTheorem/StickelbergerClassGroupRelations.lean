import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.StickelbergerTheorem.CyclotomicSplitPrimeProduct
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.StickelbergerTheorem.DegreeOnePrimeInIdealClass
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.StickelbergerTheorem.JacobiSumPrimeFactors
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.StickelbergerTheorem.StickelbergerCarryRelations

/-! Jacobi sums give the principal-ideal relations behind Stickelberger annihilation. -/

open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open scoped nonZeroDivisors

private theorem sub_prod {R : Type} [CommRing R] [IsDedekindDomain R] {ι : Type} (P : ι → Ideal R)
    (hP : ∀ i, Prime (P i)) (t : Finset ι) :
    ∀ I : Ideal R, I ∣ ∏ i ∈ t, P i → ∃ u : Finset ι, u ⊆ t ∧ I = ∏ i ∈ u, P i := by
  classical
  refine Finset.induction_on t ?_ ?_
  · intro I h
    rw [Finset.prod_empty] at h
    have h1 := Ideal.dvd_iff_le.1 h
    rw [Ideal.one_eq_top, top_le_iff] at h1
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    rw [Finset.prod_empty, h1, Ideal.one_eq_top]
  · intro a t ha ih I h
    rw [Finset.prod_insert ha] at h
    obtain ⟨K, hK⟩ := h
    have hpa := hP a
    by_cases hd : P a ∣ I
    · obtain ⟨J, rfl⟩ := hd
      have h' : J ∣ ∏ i ∈ t, P i := ⟨K, mul_left_cancel₀ hpa.ne_zero (by rw [hK, mul_assoc])⟩
      obtain ⟨u, hu, rfl⟩ := ih J h'
      refine ⟨insert a u, Finset.insert_subset_insert a hu, ?_⟩
      rw [Finset.prod_insert (fun h => ha (hu h))]
    · have hk : P a ∣ K := (hpa.dvd_or_dvd ⟨_, hK.symm⟩).resolve_left hd
      obtain ⟨L, rfl⟩ := hk
      have h' : I ∣ ∏ i ∈ t, P i := ⟨L, mul_left_cancel₀ hpa.ne_zero (by rw [hK]; exact mul_left_comm _ _ _)⟩
      obtain ⟨u, hu, e⟩ := ih I h'
      exact ⟨u, hu.trans (Finset.subset_insert a t), e⟩

theorem UpperTheory.V.Stick.sqfree :
    ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (ι : Type) [Fintype ι] (P : ι → Ideal R),
    Function.Injective P → (∀ i, Prime (P i)) → ∀ (x : R) (s : Finset ι), Ideal.span {x} ∣ ∏ i, P i →
    (∀ i, i ∈ s ↔ x ∈ P i) → Ideal.span {x} = ∏ i ∈ s, P i := by
  classical
  intro R _ _ ι _ P hinj hP x s hdiv hs
  obtain ⟨u, -, hu⟩ := sub_prod P hP Finset.univ _ hdiv
  rw [hu]
  congr 1
  ext i
  rw [hs i, ← Ideal.dvd_span_singleton, hu, (hP i).dvd_finset_prod_iff]
  constructor
  · intro hi
    exact ⟨i, hi, dvd_rfl⟩
  · rintro ⟨j, hj, hij⟩
    have e := ((hP i).dvd_prime_iff_associated (hP j)).1 hij
    rw [associated_iff_eq] at e
    rwa [hinj e]

theorem UpperTheory.V.Stick.carryPrime :
    ∀ (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K] (p : ℕ) [Fact p.Prime] (π : 𝓞 K →+* ZMod p), p.Coprime M →
    ∀ v : HeightOneSpectrum (𝓞 K), RingHom.ker π = v.asIdeal → ∀ a b : ZMod M,
    ∏ t : (ZMod M)ˣ, clMap (sg M K t)⁻¹.toRingEquiv (primeCl v) ^ carry M (a * t) (b * t) = 1 := by
  intro M _ K _ _ _ p _ π hp v hv a b
  classical
  have hprod : ∀ s : Finset (ZMod M)ˣ, (∏ t ∈ s, conjI M K (RingHom.ker π) t).IsPrincipal →
      ∏ t ∈ s, clMap (sg M K t)⁻¹.toRingEquiv (primeCl v) = 1 := by
    intro s hs
    unfold primeCl
    simp only [class_map_mk0]
    rw [← map_prod, ClassGroup.mk0_eq_one_iff, Submonoid.coe_finset_prod]
    simp only [idMap_inv]
    rw [← hv]
    exact hs
  have hall : ∏ t, clMap (sg M K t)⁻¹.toRingEquiv (primeCl v) = 1 := by
    apply hprod
    rw [(splitProd M K p π hp).2]
    exact ⟨⟨_, rfl⟩⟩
  have hterm : ∀ t : (ZMod M)ˣ, clMap (sg M K t)⁻¹.toRingEquiv (primeCl v) ^ carry M (a * t) (b * t)
      = if M ≤ (a * t).val + (b * t).val then clMap (sg M K t)⁻¹.toRingEquiv (primeCl v) else 1 := by
    intro t
    unfold carry
    split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun t _ => hterm t), ← Finset.prod_filter]
  by_cases ha : a = 0
  · have h0 : ∀ t ∈ (Finset.univ : Finset (ZMod M)ˣ), ¬ (M ≤ (a * t).val + (b * t).val) := by
      intro t _
      rw [ha, zero_mul, ZMod.val_zero, zero_add, not_le]
      exact ZMod.val_lt _
    rw [Finset.filter_false_of_mem h0, Finset.prod_empty]
  by_cases hb : b = 0
  · have h0 : ∀ t ∈ (Finset.univ : Finset (ZMod M)ˣ), ¬ (M ≤ (a * t).val + (b * t).val) := by
      intro t _
      rw [hb, zero_mul, ZMod.val_zero, add_zero, not_le]
      exact ZMod.val_lt _
    rw [Finset.filter_false_of_mem h0, Finset.prod_empty]
  by_cases hab : a + b = 0
  · have hb' : b = -a := eq_neg_of_add_eq_zero_right hab
    have h1 : ∀ t ∈ (Finset.univ : Finset (ZMod M)ˣ), M ≤ (a * t).val + (b * t).val := by
      intro t _
      have hat : a * (t : ZMod M) ≠ 0 := by
        intro h
        apply ha
        simpa using congrArg (· * ((t⁻¹ : (ZMod M)ˣ) : ZMod M)) h
      have hlt := ZMod.val_lt (a * (t : ZMod M))
      rw [hb', neg_mul, ZMod.neg_val, if_neg hat]
      omega
    rw [Finset.filter_true_of_mem h1]
    exact hall
  obtain ⟨J, hJ, hJt⟩ := jacobi M K p π hp a b ha hb hab
  have hsp := sqfree (𝓞 K) (ZMod M)ˣ (conjI M K (RingHom.ker π)) (splitInj M K p π hp)
    (splitProd M K p π hp).1 J (Finset.univ.filter fun t => ¬ (M ≤ (a * t).val + (b * t).val)) ?_ ?_
  · have hnot : ∏ t ∈ Finset.univ.filter (fun t : (ZMod M)ˣ => ¬ (M ≤ (a * t).val + (b * t).val)),
        clMap (sg M K t)⁻¹.toRingEquiv (primeCl v) = 1 := by
      apply hprod
      rw [← hsp]
      exact ⟨⟨J, rfl⟩⟩
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun t : (ZMod M)ˣ => M ≤ (a * t).val + (b * t).val)
      (fun t => clMap (sg M K t)⁻¹.toRingEquiv (primeCl v))
    rw [hnot, mul_one, hall] at hsplit
    exact hsplit
  · rw [(splitProd M K p π hp).2, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
    exact hJ
  · intro t
    rw [Finset.mem_filter, hJt t]
    unfold carry
    split_ifs with h <;> simp [h]

theorem UpperTheory.V.Stick.carryAll :
    ∀ (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K] (c : ClassGroup (𝓞 K)) (a b : ZMod M),
    ∏ t : (ZMod M)ˣ, clMap (sg M K t)⁻¹.toRingEquiv c ^ carry M (a * t) (b * t) = 1 := by
  intro M _ K _ _ _ c a b
  set S : Set (HeightOneSpectrum (𝓞 K)) := {v | v.asIdeal ∣ Ideal.span {((M : ℕ) : 𝓞 K)}}
  have hM0 : Ideal.span {((M : ℕ) : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast NeZero.ne M
  have hS : S.Finite := Ideal.finite_factors hM0
  obtain ⟨v, hvS, hprime, hvc⟩ := degOne K S hS c
  haveI : Fact (Ideal.absNorm v.asIdeal).Prime := ⟨hprime⟩
  obtain ⟨π, hπ⟩ := (red K (Ideal.absNorm v.asIdeal) v.asIdeal).1 rfl
  have hpv := ((red K (Ideal.absNorm v.asIdeal) v.asIdeal).2 π hπ).2.2.2
  have hcop : (Ideal.absNorm v.asIdeal).Coprime M := by
    rw [Nat.Prime.coprime_iff_not_dvd hprime]
    rintro ⟨k, hk⟩
    apply hvS
    show v.asIdeal ∣ _
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hpv
  rw [← hvc]
  exact carryPrime M K _ π hcop v hπ a b

theorem UpperTheory.V.Stick.coef :
    ∀ (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K] (c : ClassGroup (𝓞 K)),
    (∀ k : ℕ, ∏ t : (ZMod M)ˣ, clMap (sg M K t)⁻¹.toRingEquiv c ^ (k * (t : ZMod M).val / M) = 1) ∧
    ∀ β γ : (ZMod M)ˣ → ℤ, (∀ t, (M : ℤ) * γ t = ∑ s, β s * (((s : ZMod M) * (t : ZMod M)).val : ℤ)) →
    ∏ t, clMap (sg M K t)⁻¹.toRingEquiv c ^ γ t = 1 := by
  intro M _ K _ _ _ c
  have h := combFloor M _ _ (carryAll M K c)
  exact ⟨h, comb M _ _ h⟩

#print axioms UpperTheory.V.Stick.carryAll
#print axioms UpperTheory.V.Stick.coef
