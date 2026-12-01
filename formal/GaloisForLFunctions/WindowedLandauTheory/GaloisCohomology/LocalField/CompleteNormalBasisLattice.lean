import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.NormalBasisLattice

/-! The normal-basis lattices are separated and complete, so sufficiently deep principal elements have inverses. -/

noncomputable section

namespace GroundTheory.LocalField

open ValuativeRel Finset

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [Algebra K L]

variable [FiniteDimensional K L]

section Complete

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

omit [FiniteDimensional K L] in

private theorem isAdicComplete_maximalIdeal : IsAdicComplete 𝓂[K] 𝒪[K] := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  infer_instance

omit [FiniteDimensional K L] in

theorem smodEq_iff_pow_dvd {π : 𝒪[K]} (hπ : Irreducible π) {n : ℕ} {x y : 𝒪[K]} :
    x ≡ y [SMOD (𝓂[K] ^ n • ⊤ : Submodule 𝒪[K] 𝒪[K])] ↔ π ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_maximalIdeal_pow_iff hπ]

omit [FiniteDimensional K L] in

theorem exists_limit_of_pow_dvd {π : 𝒪[K]} (hπ : Irreducible π) (c : ℕ → 𝒪[K])
    (hc : ∀ N, ∃ M, ∀ m ≥ M, ∀ n ≥ M, π ^ N ∣ c n - c m) :
    ∃ a, ∀ N, ∃ M, ∀ n ≥ M, π ^ N ∣ c n - a := by
  choose M hM using hc
  let M' : ℕ → ℕ := fun N => (range (N + 1)).sup M
  have hM' : ∀ N, M N ≤ M' N := fun N => le_sup (mem_range.mpr (Nat.lt_succ_self N))
  have hmono : Monotone M' := fun i j hij =>
    sup_mono (range_subset_range.mpr (Nat.succ_le_succ hij))
  obtain ⟨a, ha⟩ := IsPrecomplete.prec (isAdicComplete_maximalIdeal (K := K)).toIsPrecomplete
    (f := fun N => c (M' N)) (fun {m n} hmn => by
      rw [smodEq_iff_pow_dvd hπ]
      exact hM m (M' n) ((hM' m).trans (hmono hmn)) (M' m) (hM' m))
  refine ⟨a, fun N => ⟨M' N, fun n hn => ?_⟩⟩
  have h1 : π ^ N ∣ c n - c (M' N) := hM N _ (hM' N) n ((hM' N).trans hn)
  have h2 : π ^ N ∣ c (M' N) - a := (smodEq_iff_pow_dvd hπ).mp (ha N)
  have := dvd_add h1 h2
  rwa [sub_add_sub_cancel] at this

omit [FiniteDimensional K L] in

theorem eq_zero_of_forall_pow_dvd {π : 𝒪[K]} (hπ : Irreducible π) {x : 𝒪[K]}
    (h : ∀ N, π ^ N ∣ x) : x = 0 :=
  IsHausdorff.haus (isAdicComplete_maximalIdeal (K := K)).toIsHausdorff x fun N => by
    rw [smodEq_iff_pow_dvd hπ, sub_zero]
    exact h N

variable (π : 𝒪[K]) (θ : L)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem smul_sum_sub_smul_sum (s : ℕ) (c d : Gal(L/K) → 𝒪[K]) :
    π ^ s • ∑ σ, c σ • σ θ - π ^ s • ∑ σ, d σ • σ θ = π ^ s • ∑ σ, (c σ - d σ) • σ θ := by
  simp only [sub_smul, sum_sub_distrib, smul_sub]

theorem eq_zero_of_forall_mem_normalLattice (hπ : Irreducible π)
    (hθ : LinearIndependent K fun σ : Gal(L/K) => σ θ) {s : ℕ} {x : L}
    (h : ∀ N, x ∈ normalLattice π θ (s + N)) : x = 0 := by
  obtain ⟨c, rfl⟩ := (mem_normalLattice_iff π θ).mp (h 0)
  have hc : ∀ σ, c σ = 0 := fun σ => eq_zero_of_forall_pow_dvd hπ fun N =>
    (smul_sum_mem_normalLattice_add_iff π θ hπ.ne_zero hθ s N c).mp (h N) σ
  simp [hc]

theorem exists_limit_normalLattice (hπ : Irreducible π)
    (hθ : LinearIndependent K fun σ : Gal(L/K) => σ θ) {s : ℕ} (y : ℕ → L)
    (hy : ∀ n, y n ∈ normalLattice π θ s)
    (hc : ∀ N, ∃ M, ∀ m ≥ M, ∀ n ≥ M, y n - y m ∈ normalLattice π θ (s + N)) :
    ∃ z ∈ normalLattice π θ s, ∀ N, ∃ M, ∀ n ≥ M, y n - z ∈ normalLattice π θ (s + N) := by
  choose c hcy using fun n => (mem_normalLattice_iff π θ).mp (hy n)
  have hcc : ∀ σ, ∀ N, ∃ M, ∀ m ≥ M, ∀ n ≥ M, π ^ N ∣ c n σ - c m σ := by
    intro σ N
    obtain ⟨M, hM⟩ := hc N
    refine ⟨M, fun m hm n hn => ?_⟩
    have := hM m hm n hn
    rw [← hcy n, ← hcy m, smul_sum_sub_smul_sum,
      smul_sum_mem_normalLattice_add_iff π θ hπ.ne_zero hθ] at this
    exact this σ
  choose a ha using fun σ => exists_limit_of_pow_dvd hπ (fun n => c n σ) (hcc σ)
  refine ⟨π ^ s • ∑ σ, a σ • σ θ, smul_sum_mem_normalLattice π θ s a, fun N => ?_⟩
  choose M hM using fun σ => ha σ N
  refine ⟨univ.sup M, fun n hn => ?_⟩
  rw [← hcy n, smul_sum_sub_smul_sum, smul_sum_mem_normalLattice_add_iff π θ hπ.ne_zero hθ]
  exact fun σ => hM σ n ((le_sup (mem_univ σ)).trans hn)

variable {π θ}

theorem exists_inv_one_add (hπ : Irreducible π) (hθ : LinearIndependent K fun σ : Gal(L/K) => σ θ)
    {r : ℕ} (hr : ∀ σ τ : Gal(L/K), π ^ r • (σ θ * τ θ) ∈ normalLattice π θ 0) {s : ℕ}
    (hs : r < s) {x : L} (hx : x ∈ normalLattice π θ s) :
    ∃ z ∈ normalLattice π θ s, (1 + x) * (1 + z) = 1 := by
  have hnx : -x ∈ normalLattice π θ s := neg_mem hx
  have hpow : ∀ i, (-x) ^ (i + 1) ∈ normalLattice π θ (s + i) := by
    intro i
    induction i with
    | zero => simpa using hnx
    | succ i ih =>
      rw [pow_succ', ← add_assoc]
      exact mul_mem_normalLattice_succ π θ hr hs hnx ih
  let z : ℕ → L := fun n => ∑ i ∈ range n, (-x) ^ (i + 1)
  have htail : ∀ m d, z (m + d) - z m ∈ normalLattice π θ (s + m) := by
    intro m d
    simp only [z, sum_range_add, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact normalLattice_antitone π θ (show s + m ≤ s + (m + i) by omega) (hpow (m + i))
  have hzs : ∀ n, z n ∈ normalLattice π θ s := fun n => by
    simpa [z] using htail 0 n
  obtain ⟨w, hw, hlim⟩ := exists_limit_normalLattice π θ hπ hθ z hzs (fun N => ⟨N, fun m hm n hn => by
    rcases le_total m n with hmn | hnm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact normalLattice_antitone π θ (by omega) (htail m d)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have := neg_mem (htail n d)
      rw [neg_sub] at this
      exact normalLattice_antitone π θ (by omega) this⟩)
  refine ⟨w, hw, ?_⟩
  have hgeom : ∀ n, (1 + x) * (1 + z n) = 1 - (-x) ^ (n + 1) := by
    intro n
    have h1 : 1 + z n = ∑ i ∈ range (n + 1), (-x) ^ i := by
      simp only [z, sum_range_succ', pow_zero]
      ring
    rw [h1, ← mul_neg_geom_sum, sub_neg_eq_add]
  have hmul : ∀ {t : ℕ} {v : L}, v ∈ normalLattice π θ t → (1 + x) * v ∈ normalLattice π θ t :=
    fun {t v} hv => by
      rw [add_mul, one_mul]
      exact add_mem hv (normalLattice_antitone π θ (Nat.le_succ t)
        (mul_mem_normalLattice_succ π θ hr hs hx hv))
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_mem_normalLattice π θ hπ hθ (s := s) fun N => ?_
  obtain ⟨M, hM⟩ := hlim N
  have e : (1 + x) * (1 + w) - 1 = (1 + x) * (w - z (max M N)) - (-x) ^ (max M N + 1) := by
    have := hgeom (max M N)
    linear_combination this
  rw [e]
  refine sub_mem (hmul ?_) (normalLattice_antitone π θ (by omega) (hpow (max M N)))
  have := neg_mem (hM (max M N) (le_max_left M N))
  rwa [neg_sub] at this

theorem exists_unit_one_add [ValuativeRel L] [ValuativeExtension K L] (hπ : Irreducible π)
    (hθ : LinearIndependent K fun σ : Gal(L/K) => σ θ) (hθO : ∀ σ : Gal(L/K), σ θ ∈ 𝒪[L])
    {r : ℕ} (hr : ∀ σ τ : Gal(L/K), π ^ r • (σ θ * τ θ) ∈ normalLattice π θ 0) {s : ℕ}
    (hs : r < s) {x : L} (hx : x ∈ normalLattice π θ s) :
    ∃ u : 𝒪[L]ˣ, ((u : 𝒪[L]) : L) = 1 + x ∧
      (((u⁻¹ : 𝒪[L]ˣ) : 𝒪[L]) : L) - 1 ∈ normalLattice π θ s := by
  obtain ⟨z, hz, hxz⟩ := exists_inv_one_add hπ hθ hr hs hx
  have hxO : 1 + x ∈ 𝒪[L] := add_mem (one_mem _) (mem_integer_of_mem_normalLattice π θ hθO hx)
  have hzO : 1 + z ∈ 𝒪[L] := add_mem (one_mem _) (mem_integer_of_mem_normalLattice π θ hθO hz)
  refine ⟨⟨⟨1 + x, hxO⟩, ⟨1 + z, hzO⟩, Subtype.ext hxz, Subtype.ext (by rw [mul_comm]; exact hxz)⟩,
    rfl, ?_⟩
  simpa using hz

end Complete

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.exists_unit_one_add
