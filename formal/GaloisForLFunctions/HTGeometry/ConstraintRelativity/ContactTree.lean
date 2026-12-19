import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ThreeBranchVisibility
import GaloisForLFunctions.HilbertMetric.Kernels.HiddenHeight

/-!
# Comparison on the whole three-branch tree

For a prescribed pair record, changing the law changes a truncated
slope. An input delay is sufficient exactly when it removes both
the mismatch of precisions and the mismatch of slope coefficients.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

open Polynomial HilbertMetric.PolynomialFrame HilbertMetric.PolynomialFrame.Memory
namespace Contacts
variable {N k h t : ℕ} {r s : ℝ[X]} {I J : Ideal ℝ[X]}

open HilbertMetric.PolynomialFrame.Deletion
variable {S : Finset (Fin 3)} {i j : Fin 3}
theorem slope_in (g : good N k I r) :
    triple (X^N) (X^k) 0 1 r ∈ family g := by
  rw [mem,law_triple,mul_one,sub_self]
  exact I.zero_mem

theorem delay (g : good N k (power h) r) (f : good N k (power t) s) (m : ℕ) :
    lag (family g) (family f) ≤ m ↔
      h ≤ m+t ∧ (X:ℝ[X])^h ∣ X^m * (s-r) := by
  rw [lag_le_iff (depth g)]
  constructor
  · intro e
    have hs := e _ (slope_in f)
    rw [scaled,mem,law_triple,mul_one,power,Ideal.mem_span_singleton,
      mul_comm r,← mul_sub] at hs
    have hb := (spike_test f _).mpr (show (X:ℝ[X])^t ∈ power t from
      Ideal.subset_span (Set.mem_singleton _))
    have he := e _ hb
    rw [← mul_smul,← pow_add,spike_test,power,Ideal.mem_span_singleton,
      pow_dvd_pow_iff X_ne_zero not_isUnit_X] at he
    exact ⟨he,hs⟩
  rintro ⟨he,hs⟩ _ ⟨x,u,v,rfl,hv⟩
  rw [scaled,mem,law_triple,power,Ideal.mem_span_singleton]
  have ht : (X:ℝ[X])^(m+t) ∣ X^m * (v-s*u) := by
    rw [pow_add]
    exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.mp hv)
  rw [show X^m*v - r*(X^m*u) = X^m*(v-s*u) + X^m*(s-r)*u by ring]
  exact dvd_add ((pow_dvd_pow X he).trans ht) (dvd_mul_of_dvd_left hs _)

theorem delay_level (g : good N k (power h) r) (f : good N k (power h) s) (m : ℕ) :
    lag (family g) (family f) ≤ m ↔ (X:ℝ[X])^h ∣ X^m * (s-r) := by
  rw [delay g f,and_iff_right (Nat.le_add_left h m)]

theorem trivial_slope (N k : ℕ) : good N k (power 0) 0 := by
  have e : power 0 = ⊤ := by
    simp only [Ideal.eq_top_iff_one,power,pow_zero,Ideal.mem_span_singleton,one_dvd]
  rw [e]
  exact valid_top _ _ _

/-- The root is the algebra with unrestricted increments. -/
theorem envelope (g : good N k I r) :
    compatible (family g) = family (trivial_slope N k) := by
  refine le_antisymm ?_ (fixed g (trivial_slope N k)).le_root
  intro x hx
  obtain ⟨y,hy,p,hyx⟩ := (relative _ _ _).mp (same_root (family g) 2).ge x hx
  obtain ⟨z,hz,q,he⟩ := (relative _ _ _).mp (same_root (family g) 0).ge _ hx
  have h₁ : X^N ∣ x 1 - x 0 := by
    rw [hyx]
    simpa [mark_at] using (pair_first g (y 0) (y 1)).mp ⟨y,hy,rfl,rfl⟩
  have h₂ : X^N * X^k ∣ x 2 - x 1 := by
    rw [he]
    simpa [mark_at] using (pair_second g (z 1) (z 2)).mp ⟨z,hz,rfl,rfl⟩
  obtain ⟨u,v,hv⟩ := triple_form (z := x) h₁ h₂
  exact ⟨_,u,v,hv,by simp only [power,pow_zero,Ideal.mem_span_singleton,one_dvd]⟩

theorem tree_height (g : good N k (power h) r) : height (family g) = h := by
  have e := height_loss (depth g)
  rw [envelope g,colength,colength] at e
  omega

end Contacts

end
end HTGeometry.ConstraintRelativity.ThreeBranches
