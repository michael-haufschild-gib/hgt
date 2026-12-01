import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Statement
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Length

/-! A subquotient of the p-adic quotient killed by the prime has
length at most one. The cyclic submodules of the quotient are
linearly ordered, and each nonzero vector in the subquotient generates it. -/

noncomputable section

open WindowedLandauTheory.GaloisCohomology

namespace UpperTheory.V.Kum

private theorem quotient_smul_comparable (l : ℕ) [Fact l.Prime] (a b : QZ l) :
    ∃ c : ℤ_[l], a = c • b ∨ b = c • a := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (ZlSub l) a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (ZlSub l) b
  have h (x y : ℚ_[l]) (hxy : ‖x‖ ≤ ‖y‖) : ∃ c : ℤ_[l], x = c • y := by
    by_cases hy : y = 0
    · subst y
      refine ⟨0, ?_⟩
      rw [norm_zero] at hxy
      rw [norm_le_zero_iff.mp hxy, zero_smul]
    · refine ⟨⟨x / y, ?_⟩, ?_⟩
      · rw [norm_div]
        exact div_le_one_of_le₀ hxy (norm_nonneg _)
      · change x = (x / y) * y
        rw [div_mul_cancel₀ _ hy]
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · obtain ⟨c, hc⟩ := h x y hxy
    exact ⟨c, Or.inl (by rw [hc]; rfl)⟩
  · obtain ⟨c, hc⟩ := h y x hyx
    exact ⟨c, Or.inr (by rw [hc]; rfl)⟩

theorem length_le_one_of_padicQuotient_subquotient (l : ℕ) [Fact l.Prime]
    (N : Submodule ℤ_[l] (QZ l)) {Q P : Type*}
    [AddCommGroup Q] [Module ℤ_[l] Q] [AddCommGroup P] [Module ℤ_[l] P]
    (π : N →ₗ[ℤ_[l]] Q) (j : P →ₗ[ℤ_[l]] Q)
    (hπ : Function.Surjective π) (hj : Function.Injective j)
    (hl : ∀ x : P, (l : ℤ_[l]) • x = 0) : Module.length ℤ_[l] P ≤ 1 := by
  have hQ (x y : Q) : ∃ c : ℤ_[l], x = c • y ∨ y = c • x := by
    obtain ⟨a, rfl⟩ := hπ x
    obtain ⟨b, rfl⟩ := hπ y
    obtain ⟨c, h | h⟩ := quotient_smul_comparable l a.val b.val
    · exact ⟨c, Or.inl ((congrArg π (Subtype.ext h)).trans (map_smul π c b))⟩
    · exact ⟨c, Or.inr ((congrArg π (Subtype.ext h)).trans (map_smul π c a))⟩
  have hP (x y : P) (hx : x ≠ 0) : y ∈ Submodule.span ℤ_[l] {x} := by
    obtain ⟨c, h | h⟩ := hQ (j y) (j x)
    · rw [← map_smul] at h
      rw [hj h]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    · rw [← map_smul] at h
      have he := hj h
      by_cases hc : IsUnit c
      · obtain ⟨u, rfl⟩ := hc
        have hy : y = ((u⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) • x := by
          rw [he, smul_smul, Units.inv_mul, one_smul]
        rw [hy]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
      · exfalso
        obtain ⟨r, hr⟩ := (PadicInt.norm_lt_one_iff_dvd c).mp (PadicInt.mem_nonunits.mp hc)
        apply hx
        rw [he, hr, mul_comm, mul_smul, hl, smul_zero]
  rcases subsingleton_or_nontrivial P with hs | hn
  · letI := hs
    rw [Module.length_eq_zero]
    exact zero_le
  · letI := hn
    letI : IsSimpleModule ℤ_[l] P := by
      rw [isSimpleModule_iff]
      refine IsSimpleOrder.mk (fun S => ?_)
      by_cases hS : S = ⊥
      · exact Or.inl hS
      · right
        obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff S).mp hS
        rw [eq_top_iff]
        intro y _
        exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) (hP x y hx0)
    rw [Module.length_eq_one ℤ_[l] P]

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.length_le_one_of_padicQuotient_subquotient
