import Mathlib.Topology.Path
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! # A real detour above a crossing -/

open unitInterval Filter Topology
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section

def arc (c t : ℝ) (s : I) : ℝ × ℝ :=
  (c + (2*(s:ℝ)-1)*t, ((s:ℝ)*(1-(s:ℝ)))*t)

theorem continuous_arc (c t : ℝ) : Continuous (arc c t) := by unfold arc; fun_prop

@[simp] theorem arc_left (c t : ℝ) : arc c t 0 = (c-t,0) := by simp [arc,sub_eq_add_neg]
@[simp] theorem arc_right (c t : ℝ) : arc c t 1 = (c+t,0) := by simp [arc]; ring

theorem arc_mixing {c t : ℝ} (ht : 0 < t) (s : I) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    (arc c t s).2 ≠ 0 := by
  have h : 0 < (s:ℝ) := lt_of_le_of_ne s.2.1 (fun he => h0 (Subtype.ext he.symm))
  have h' : (s:ℝ) < 1 := lt_of_le_of_ne s.2.2 (fun he => h1 (Subtype.ext he))
  exact (mul_pos (mul_pos h (sub_pos.mpr h')) ht).ne'

/-- Every open neighborhood of the crossing contains such an arc, with
both endpoints on the axis and all interior points above it. -/
theorem small_arc {c : ℝ} {P : ℝ × ℝ → Prop} (h : ∀ᶠ p in 𝓝 (c,(0:ℝ)), P p) :
    ∃ t > 0, ∀ s : I, P (arc c t s) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  let t := r/2
  have ht : 0 < t := half_pos hr
  refine ⟨t,ht,fun s => hb ?_⟩
  have h₀ := s.2.1
  have h₁ := s.2.2
  have hx : |2*(s:ℝ)-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith only [h₀,h₁])
  have hy : |(s:ℝ)*(1-(s:ℝ))| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg h₀ (sub_nonneg.mpr h₁))]
    exact (mul_le_of_le_one_right h₀ (sub_le_self _ h₀)).trans h₁
  rw [Metric.mem_ball,Prod.dist_eq]
  simp only [arc,Real.dist_eq,add_sub_cancel_left,sub_zero]
  rw [abs_mul _ t,abs_mul _ t,abs_of_pos ht]
  exact max_lt ((mul_le_of_le_one_left ht.le hx).trans_lt (half_lt_self hr))
    ((mul_le_of_le_one_left ht.le hy).trans_lt (half_lt_self hr))

end
end GaloisForLFunctions.HTGeometry.PathMonodromy
