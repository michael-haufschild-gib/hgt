import GaloisForLFunctions.HTGeometry.OrbitQuotientLiftNoGo
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.QuotientGroup

/-! A translation of infinite order has no nonzero invariant
element in a finitely supported group algebra. -/

noncomputable section

namespace UpperTheory.V.FW

theorem nzd (k A : Type) [CommRing k] [AddCommGroup A] (a : A) (x : AddMonoidAlgebra k A)
    (ha : ∀ m : ℕ, m • a = 0 → m = 0)
    (h : (1 - AddMonoidAlgebra.single a 1) * x = 0) : x = 0 := by
  have hx : AddMonoidAlgebra.single a (1 : k) * x = x := by
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  have step (c : A) : x.coeff (c + a) = x.coeff c := by
    conv_lhs => rw [← hx]
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, add_comm c a, neg_add_cancel_left]
  have key (c : A) (n : ℤ) : x.coeff (c + n • a) = x.coeff c := by
    refine Int.induction_on n (by simp) (fun _ ih => ?_) (fun n ih => ?_)
    · rw [add_zsmul, one_zsmul, ← add_assoc, step, ih]
    · have e := step (c + (-(n : ℤ) - 1) • a)
      have hshift : (-(n : ℤ) - 1) • a + a = (-(n : ℤ)) • a := by
        calc
          _ = (-(n : ℤ) - 1) • a + (1 : ℤ) • a := by rw [one_zsmul]
          _ = (-(n : ℤ)) • a := by rw [← add_zsmul, sub_add_cancel]
      rw [add_assoc, hshift, ih] at e
      exact e.symm
  let g := Multiplicative.ofAdd a
  let H := Subgroup.zpowers g
  have hg : ¬ IsOfFinOrder g := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, he⟩
    exact hn.ne' (ha n (congrArg Multiplicative.toAdd he))
  haveI : Infinite H := (infinite_zpowers.mpr hg).to_subtype
  let F : (A →₀ k) ≃+ (Multiplicative A →₀ k) := Finsupp.domCongr (Multiplicative.ofAdd : A ≃ Multiplicative A)
  let f := F x.coeff
  have hf : f = 0 := by
    apply GaloisForLFunctions.eq_zero_of_infinite_subgroup_leftInvariant H f
    intro h
    obtain ⟨n, hn⟩ : ∃ n : ℤ, g ^ n = h.val := h.2
    ext y
    have he : h.val * (h.val⁻¹ * y) = y := mul_inv_cancel_left _ _
    conv_lhs => rw [← he, GaloisForLFunctions.leftTranslateFinsupp_apply]
    change x.coeff ((h.val⁻¹ * y).toAdd) = x.coeff y.toAdd
    rw [← hn]
    change x.coeff (-(n • a) + y.toAdd) = x.coeff y.toAdd
    rw [add_comm, ← neg_zsmul]
    exact key _ _
  exact AddMonoidAlgebra.ext (F.injective (hf.trans F.map_zero.symm))

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.nzd
