import Mathlib

/-! The derivative of the cyclotomic root equation controls the relative different and hence the absolute discriminant. -/

open NumberField Polynomial

namespace LateralTheory.Q.SLayerCut

theorem disc_cyc (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (N : ℕ)
    (hN : N ≠ 0) [hc : IsCyclotomicExtension {N} L L'] :
    (discr L').natAbs ≤ (discr L).natAbs ^ Module.finrank L L' * N ^ Module.finrank ℚ L' := by
  have : NeZero N := ⟨hN⟩
  have hz := IsCyclotomicExtension.zeta_spec N L L'
  set z := IsCyclotomicExtension.zeta N L L' with hzd
  let x : 𝓞 L' := hz.toInteger
  have hx : x ^ N = 1 := hz.toInteger_isPrimitiveRoot.pow_eq_one
  have hadj : Algebra.adjoin L {algebraMap (𝓞 L') L' x} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hz
  have hmem := aeval_derivative_mem_differentIdeal (𝓞 L) L L' x hadj
  have hint : IsIntegral (𝓞 L) x := Algebra.IsIntegral.isIntegral x
  have hdvd : minpoly (𝓞 L) x ∣ (X ^ N - 1 : (𝓞 L)[X]) :=
    minpoly.isIntegrallyClosed_dvd hint (by simp [hx])
  obtain ⟨g, hg⟩ := hdvd
  have h1 := congrArg (fun p => aeval x (derivative p) * x) hg
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul, map_add, map_mul,
    minpoly.aeval, zero_mul, add_zero, map_pow, aeval_X, map_natCast] at h1
  have h2 : (N : 𝓞 L') ∈ differentIdeal (𝓞 L) (𝓞 L') := by
    have h3 : (N : 𝓞 L') = aeval x (derivative (minpoly (𝓞 L) x)) * (aeval x g * x) := by
      rw [← mul_assoc, ← h1, mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hN), hx, mul_one]
    rw [h3]
    exact Ideal.mul_mem_right _ _ hmem
  have h4 : Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) ∣ N ^ Module.finrank ℚ L' := by
    have h5 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h2)
    rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h5
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow L (𝓞 L) L' (𝓞 L'), mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hN) _) h4)

end LateralTheory.Q.SLayerCut

#print axioms LateralTheory.Q.SLayerCut.disc_cyc
