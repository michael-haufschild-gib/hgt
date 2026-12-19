import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.Translation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp

/-!
# A bounded duration from separated samples of a phase vector

The empty coordinate of a diagonal trajectory is the reference for
the global phase. Comparing all entries with it costs twice the
target tolerance. At error 7/20 the resulting balls are disjoint if
even one coordinate changes by a quarter turn or more.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open MeasureTheory Set Real
open scoped ComplexConjugate

variable {I : Type*}

/-- The scalar evolution of an energy eigenstate. -/
def phase (e t : ℝ) := Complex.exp ((↑(-(t*e)) : ℂ)*Complex.I)

theorem phase_norm (e t : ℝ) : ‖phase e t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_zero (t : ℝ) : phase 0 t = 1 := by simp [phase]

private theorem chord (x y : ℝ) :
    ‖Complex.exp (x*Complex.I) - Complex.exp (y*Complex.I)‖^2 = 2-2*cos (x-y) := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_im,cos_sub]
  linarith only [sin_sq_add_cos_sq x,sin_sq_add_cos_sq y]

theorem phase_chord (e t u : ℝ) :
    ‖phase e t - phase e (t+u)‖^2 = 2-2*cos (u*e) := by
  rw [phase,phase,chord,show -(t*e) - -((t+u)*e) = u*e by ring]

/-- Removing the same scalar phase from all matrix entries costs
only the error of the reference coordinate. -/
theorem anchored {z b w c : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1)
    (hb : ‖1-z*b‖ ≤ 7/20) (hc : ‖c-z*w‖ ≤ 7/20) :
    ‖c-conj b*w‖ ≤ 7/10 := by
  have eq : 1-z*b = z*(conj z-b) := by
    rw [mul_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  rw [eq,norm_mul,hz,one_mul] at hb
  have q : ‖z-conj b‖ ≤ 7/20 := by
    rw [← Complex.norm_conj,map_sub,starRingEnd_self_apply]
    exact hb
  have r : ‖z*w-conj b*w‖ ≤ 7/20 := by
    rw [← sub_mul,norm_mul]
    exact (mul_le_mul q hw (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
  exact (norm_sub_le_norm_sub_add_norm_sub c (z*w) (conj b*w)).trans
    ((add_le_add hc r).trans_eq (by norm_num))

/-- Coverage by a single vector of complex targets. -/
def dates (E : I → ℝ) (b : I → ℂ) : Set ℝ :=
  ⋂ i, {t | ‖phase (E i) t - b i‖ ≤ 7/10}

/-- One quarter-turn witness per shift suffices. -/
theorem phase_duration {p : ℕ} {h : ℝ} (hp : 0 < p) (hh : 0 ≤ h)
    (E : I → ℝ) (sep : ∀ k : ℕ, 0 < k → k < p → ∃ i, cos (k*h*E i) ≤ 0)
    (b : I → ℂ) (a : ℝ) : volume.real (dates E b ∩ Icc a (a + p*h)) ≤ h := by
  have hm : IsClosed (dates E b) := by
    apply isClosed_iInter
    intro i
    apply isClosed_le _ continuous_const
    unfold phase
    fun_prop
  refine packet_duration hm.measurableSet hp hh (fun t ht k l q hu => ?_) a
  obtain ⟨i,r⟩ := sep k l q
  have s : ‖phase (E i) t - b i‖ ≤ 7/10 := mem_iInter.mp ht i
  have f : ‖phase (E i) (t + k*h) - b i‖ ≤ 7/10 := mem_iInter.mp hu i
  rw [norm_sub_rev] at f
  have d := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add s f)
  have v := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [phase_chord] at v
  linarith only [v,r]

#print axioms anchored
#print axioms phase_duration

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
