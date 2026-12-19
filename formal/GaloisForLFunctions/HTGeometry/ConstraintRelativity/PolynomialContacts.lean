import GaloisForLFunctions.HilbertMetric.Kernels.SiteInputs
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ResidueParameter
import GaloisForLFunctions.HTGeometry.HorizonTruncationCancel

/-!
# Polynomial contacts and the scalar jet of a third branch

Take contacts X^N, X^(N+k), X^N on the three pairs. Every law has
precision at most 2N+k. The additional ideal is a power of X obtained
by measuring a single isolated input.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

open Polynomial HilbertMetric.PolynomialFrame HilbertMetric.PolynomialFrame.Memory
namespace Contacts
variable {N k h t : ℕ} {r s : ℝ[X]} {I J : Ideal ℝ[X]}

abbrev good (N k : ℕ) (I : Ideal ℝ[X]) (r : ℝ[X]) :=
  Valid (X^N) (X^k) I r

abbrev power (h : ℕ) : Ideal ℝ[X] := Ideal.span {X^h}

def family (g : good N k I r) : Family (Fin 3) :=
  (law g).toSubmodule.restrictScalars ℝ

theorem mem (g : good N k I r) (z : VectorPolys (Fin 3)) :
    z ∈ family g ↔ z ∈ law g := Iff.rfl

theorem scaled (a c p x u v : ℝ[X]) :
    p • triple a c x u v = triple a c (p*x) (p*u) (p*v) := by
  apply ext3 <;> simp only [Pi.smul_apply,first,middle,last,smul_eq_mul] <;> ring

theorem depth (g : good N k I r) : Depth (N + k + N) (family g) := by
  refine ⟨fun p x hx => (law g).toSubmodule.smul_mem p hx,fun x => ?_⟩
  rw [mem,law_mem,pow_add,pow_add]
  refine ⟨X^N * X^k * X^N * x 0,X^k * X^N * (x 1-x 0),X^N * (x 2-x 1),?_,?_⟩
  · apply ext3 <;> simp only [Pi.smul_apply,first,middle,last,smul_eq_mul] <;> ring
  exact I.sub_mem (I.mul_mem_right _ g.1)
    (I.mul_mem_left _ (I.mul_mem_right _ (I.mul_mem_left _ g.1)))

theorem spike_test (g : good N k I r) (p : ℝ[X]) :
    p • spike (X^N) (X^k) 1 ∈ family g ↔ p ∈ I := by
  simp only [spike_eq,scaled,mem,law_triple,mul_one,mul_zero,sub_zero]

theorem ideal (g : good N k I r) : ∃ h ≤ N, I = power h := by
  let b := spike (X^N) (X^k) (1:ℝ[X])
  exact ⟨lateness (family g) b,lateness_le ((spike_test g _).mpr g.1),by
    ext p
    rw [← spike_test g,lateness_dvd (depth g),power,Ideal.mem_span_singleton]⟩

theorem forms {A : Subalgebra ℝ[X] (Fin 3 → ℝ[X])} :
    Pairs (X^N) (X^k) A ↔
      ∃ h ≤ N, ∃ r, ∃ g : good N k (power h) r, A = law g := by
  refine ⟨fun e => ?_,fun ⟨_,_,_,g,q⟩ => q.symm ▸ law_pairs g⟩
  obtain ⟨I,r,g,rfl⟩ := classification.mp e
  obtain ⟨h,hN,rfl⟩ := ideal g
  exact ⟨h,hN,r,g,rfl⟩

theorem unit (hn : r.coeff 0 ≠ 0) (h : ℕ) : UnitMod (power h) r := by
  have e : IsCoprime (X^h) r :=
    (GaloisForLFunctions.HTGeometry.isCoprime_X_of_coeff_zero_ne_zero hn).pow_left
  obtain ⟨p,q,he⟩ := e
  refine ⟨q,Ideal.mem_span_singleton.mpr ⟨p,?_⟩⟩
  rw [← he]
  ring

theorem good_of_units (hh : h ≤ N) (hn : r.coeff 0 ≠ 0)
    (hu : (1+X^k*r).coeff 0 ≠ 0) : good N k (power h) r := by
  refine ⟨Ideal.mem_span_singleton.mpr (pow_dvd_pow X hh),?_,unit hn h,unit hu h⟩
  intro v hv
  have he := (mul_eq_zero.mp hv).resolve_left (by simp)
  rw [he]
  exact Submodule.zero_mem _

theorem good_of_pos (N : ℕ) (hn : 0 < r.coeff 0) : good N 0 (power N) r := by
  refine good_of_units le_rfl hn.ne' ?_
  rw [pow_zero,one_mul,coeff_add,coeff_one]
  exact (add_pos one_pos hn).ne'

end Contacts

end
end HTGeometry.ConstraintRelativity.ThreeBranches
