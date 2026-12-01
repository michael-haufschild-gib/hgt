import Mathlib

/-! Compactness extends reduction of the exponent modulo N from powers of a generator to its closed subgroup modulo inertia. -/

theorem Subgroup.exists_pow_mul_pow_mul_of_closure
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (I : Subgroup G) [I.Normal] (hIc : IsClosed (I : Set G)) (φ : G)
    (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤) {N : ℕ} (hN : 0 < N) (g : G) :
    ∃ a < N, ∃ t i : G, i ∈ I ∧ g = φ ^ a * t ^ N * i := by
  let P : Set (G) :=
    (fun x : G × G => x.1 ^ N * x.2) '' (Set.univ ×ˢ (I : Set _))
  have hP : IsCompact P := (isCompact_univ.prod hIc.isCompact).image (by fun_prop)
  let Wd : Set (G) := ⋃ a ∈ Finset.range N, (fun x => φ ^ a * x) '' P
  have hW : IsClosed Wd := by
    refine (Finset.isCompact_biUnion _ fun a _ => hP.image (by fun_prop)).isClosed
  have hsub : ((Subgroup.zpowers φ ⊔ I : Subgroup (G)) : Set (G)) ⊆ Wd := by
    intro x hx
    rw [Subgroup.mul_normal] at hx
    obtain ⟨h, hh, i, hi, rfl⟩ := Set.mem_mul.1 hx
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
    have hN' : (0 : ℤ) < N := by exact_mod_cast hN
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg m hN'.ne')
    have haN : a < N := by
      have := Int.emod_lt_of_pos m hN'
      omega
    have e : φ ^ m = φ ^ a * (φ ^ (m / (N : ℤ))) ^ N := by
      rw [← zpow_natCast (φ ^ (m / (N : ℤ))) N, ← zpow_mul, ← zpow_natCast φ a, ← zpow_add]
      congr 1
      have := Int.emod_add_mul_ediv m N
      rw [ha] at this
      rw [mul_comm (m / (N : ℤ))]
      omega
    refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 haN)) ?_
    exact ⟨_, ⟨(φ ^ (m / (N : ℤ)), i), ⟨Set.mem_univ _, hi⟩, rfl⟩, by
      simp only [e, mul_assoc]⟩
  have hg : g ∈ Wd := by
    have h2 : g ∈ (Subgroup.zpowers φ ⊔ I).topologicalClosure := by rw [hgen]; trivial
    exact closure_minimal hsub hW h2
  simp only [Wd, Set.mem_iUnion] at hg
  obtain ⟨a, ha, y, ⟨⟨t, i⟩, ⟨-, hi⟩, rfl⟩, e⟩ := hg
  exact ⟨a, Finset.mem_range.1 ha, t, i, hi, by rw [← e, mul_assoc]⟩

#print axioms Subgroup.exists_pow_mul_pow_mul_of_closure
