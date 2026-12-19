import GaloisForLFunctions.HTGeometry.Moments.FiniteStateLocalClosure
import GaloisForLFunctions.HTGeometry.FiniteStateSpaceHankelRank

/-!
# How long two finite responses can agree

For two sequences locally approximable by linear realizations
of respective dimensions d and e, equality of the first d+e samples
is equality everywhere. The proof evaluates the recurrence of the
first sequence on the second. Both sides solve the second recurrence.
This also gives the rigidity part of finite spectral compression.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

open HTGeometry.FiniteHankel

variable {d e n : ℕ} {f g : ℕ → ℝ}

theorem shifted_solution {D : LinearRecurrence ℝ} (u : D.IsSolution f) (k : ℕ) :
    (fun i => f (i+k)) ∈ D.solSpace := by
  change D.IsSolution (fun i => f (i+k))
  intro i
  change f (i+D.order+k) = ∑ j, D.coeffs j * f (i+j.val+k)
  rw [Nat.add_right_comm i D.order k,u (i+k)]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_right_comm i j.val k]

theorem agree_recurrence {D E : LinearRecurrence ℝ} (u : D.IsSolution f)
    (v : E.IsSolution g) (p : ∀ i < D.order + E.order, f i = g i) :
    f = g := by
  let x := fun i => g (i+D.order)
  let y := ∑ j : Fin D.order, D.coeffs j • (fun i => g (i+j.val))
  have hx : E.IsSolution x := shifted_solution v D.order
  have hy : y ∈ E.solSpace :=
    E.solSpace.sum_mem (fun j _ => E.solSpace.smul_mem (D.coeffs j) (shifted_solution v j.val))
  have h (i : ℕ) : y i = ∑ j, D.coeffs j * g (i+j.val) := by
    simp only [y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have he : x = y := by
    apply (E.eq_iff_eqOn_range_order x y hx hy).mpr
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [h,show x i = g (i+D.order) from rfl,← p (i+D.order) (by omega),u i]
    exact Finset.sum_congr rfl fun j _ => by rw [p (i+j.val) (by omega)]
  have w : D.IsSolution g := fun i => (congrFun he i).trans (h i)
  exact (D.eq_iff_eqOn_range_order f g u w).mpr
    (fun i hi => p i (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.le_add_right _ _)))

theorem to_recurrence (u : FixedStateSpaceDimensionLocalClosure d f) :
    ∃ E : LinearRecurrence ℝ, E.order ≤ d ∧ E.IsSolution f :=
  (stateSpace_iff_recurrence f d).mp
    (stateSpace_of_fixedDimension_localClosure (B := d) (target := f) u)

theorem finite_agreement (u : FixedStateSpaceDimensionLocalClosure d f)
    (v : FixedStateSpaceDimensionLocalClosure e g) (p : ∀ i < d+e, f i = g i) :
    f = g := by
  obtain ⟨D,hd,hu⟩ := to_recurrence u
  obtain ⟨E,he,hv⟩ := to_recurrence v
  exact agree_recurrence hu hv (fun i hi => p i (by omega))

theorem finite_closure (u : StateSpaceDimensionAtMost d f) :
    FixedStateSpaceDimensionLocalClosure d f := by
  obtain ⟨A,x,y,rfl⟩ := u
  exact fun _ _ he => ⟨A,x,y,fun _ _ => by rwa [dist_self]⟩

theorem spectral_closure (w x : Fin d → ℝ) :
    FixedStateSpaceDimensionLocalClosure d (finiteSpectralMoment w x) := by
  apply finite_closure
  exact ⟨Matrix.diagonal x,w,fun _ => 1,
    (funext (finiteStateSpaceResponse_diagonal_eq_finiteSpectralMoment w x)).symm⟩

theorem hankel_ceiling (hf : ∀ n, 0 < (momentHankelMatrix f n).det)
    (v : FixedStateSpaceDimensionLocalClosure d g)
    (p : ∀ i < n, g i = f i) : n ≤ 2*d := by
  by_contra! e
  have h : momentHankelMatrix g (d+1) = momentHankelMatrix f (d+1) := by
    apply Matrix.ext
    intro i j
    exact p (i.val+j.val) (by omega)
  have he := det_momentHankelMatrix_succ_eq_zero_of_fixedStateSpaceDimensionLocalClosure v
  rw [h] at he
  exact (hf _).ne' he

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
