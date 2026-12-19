import GaloisForLFunctions.HTGeometry.UniformObservations.ExclusionResponse
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Recovering size from the return

On a proper real normed space a map cubing the norm singles that norm
out among continuous gauges, even without subadditivity or symmetry.
The rectangular cubic has this property for the Hilbert space operator
norm. Thus the unordered experiment fixes the norm at every finite
matrix size independently of the choice of order.
-/

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order

section Gauge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Positive real homogeneity and the cubic identity. -/
def Gauge (C : V → V) (q : V → ℝ) : Prop :=
  Continuous q ∧ (∀ x, x ≠ 0 → 0 < q x) ∧
  (∀ (r : ℝ) x, 0 ≤ r → q (r • x) = r * q x) ∧ ∀ x, q (C x) = (q x)^3

theorem norm_gauge {C : V → V} (p : ∀ x, ‖C x‖ = ‖x‖^3) : Gauge C (‖·‖) :=
  ⟨continuous_norm,fun _ n => norm_pos_iff.mpr n,fun r x h => by
    change ‖r • x‖ = r * ‖x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h],p⟩

theorem gauge_iff [ProperSpace V] {C : V → V} (p : ∀ x, ‖C x‖ = ‖x‖^3) (q : V → ℝ) :
    Gauge C q ↔ q = (‖·‖) := by
  refine ⟨fun h => ?_,by rintro rfl; exact norm_gauge p⟩
  let S := Metric.sphere (0 : V) 1
  have mem (x) : x ∈ S ↔ ‖x‖ = 1 := by unfold S; rw [Metric.mem_sphere,dist_zero_right]
  have maps {x} (e : x ∈ S) : C x ∈ S :=
    (mem _).mpr (by rw [p,(mem x).mp e,one_pow])
  have pos {x} (e : x ∈ S) : 0 < q x :=
    h.2.1 x (norm_pos_iff.mp (by rw [(mem x).mp e]; exact zero_lt_one))
  have unit {x} (e : x ∈ S) : q x = 1 := by
    have cp : IsCompact S := isCompact_sphere _ _
    obtain ⟨a,ha,small⟩ := cp.exists_isMinOn ⟨x,e⟩ h.1.continuousOn
    obtain ⟨b,hb,large⟩ := cp.exists_isMaxOn ⟨x,e⟩ h.1.continuousOn
    have lo : 1 ≤ q a := by
      by_contra! lt
      have w : q a ≤ q (C a) := small (maps ha)
      rw [h.2.2.2,pow_succ'] at w
      exact (mul_lt_of_lt_one_right (pos ha) (pow_lt_one₀ (pos ha).le lt (by decide))).not_ge w
    have hi : q b ≤ 1 := by
      by_contra! lt
      have w : q (C b) ≤ q b := large (maps hb)
      rw [h.2.2.2,pow_succ'] at w
      exact (lt_mul_of_one_lt_right (pos hb) (one_lt_pow₀ lt (by decide))).not_ge w
    exact le_antisymm (le_trans (large e) hi) (le_trans lo (small e))
  funext x
  by_cases z : x = 0
  · subst x
    have e := h.2.2.1 0 0 le_rfl
    rw [zero_smul,zero_mul] at e
    exact e.trans norm_zero.symm
  have nz := norm_ne_zero_iff.mpr z
  have u : ‖x‖⁻¹ • x ∈ S := (mem _).mpr (by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ nz])
  have v := unit u
  rw [h.2.2.1 _ _ (inv_nonneg.mpr (norm_nonneg _))] at v
  exact mul_left_cancel₀ (inv_ne_zero nz) (v.trans (inv_mul_cancel₀ nz).symm)

end Gauge

universe u
variable {X Y : Type u} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem cube_norm (A : Space X Y) : ‖cube A‖ = ‖A‖^3 := by
  by_cases z : A = 0
  · subst A
    simp only [cube,triple,Matrix.zero_mul,norm_zero,zero_pow (by decide : 3 ≠ 0)]
  have sq := l2_opNorm_conjTranspose_mul_self A
  apply le_antisymm
  · rw [cube,triple,Matrix.mul_assoc]
    refine le_trans (l2_opNorm_mul _ _) ?_
    rw [sq,pow_succ',pow_two]
  · have e := l2_opNorm_conjTranspose_mul_self (Aᴴ * A)
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,sq] at e
    have bound := l2_opNorm_mul Aᴴ (cube A)
    rw [l2_opNorm_conjTranspose] at bound
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr z)).mp
    simp only [cube,triple,Matrix.mul_assoc] at bound
    simp only [mul_assoc] at e
    rw [pow_succ',pow_two,← e]
    simp only [cube,triple,Matrix.mul_assoc]
    exact bound

theorem response_size (q : Space X Y → ℝ) : Gauge cube q ↔ q = (‖·‖) :=
  gauge_iff cube_norm q

theorem samples_size {T : Law X Y} (s : Superposes T) (p : Measured T) (q : Space X Y → ℝ) :
    Gauge (response T) q ↔ q = (‖·‖) := by
  have e : response T = cube := funext fun A => ((measured_iff _).mp p).all s A
  rw [e,response_size]

#print axioms gauge_iff
#print axioms cube_norm
#print axioms response_size
#print axioms samples_size

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order
