import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Affine
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Orbit.Words

/-! # A pivot for eliminating an arbitrary drift of the clock

Among the charges which become small after retiming, take one with
largest energy reading. Subtracting its appropriate multiple removes
the clock, with multiplier of absolute value at most one. A charge
missing the pivot coordinate remains uniformly detectable. -/

open Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {n : ℕ}
open Matrix FirstGate.ResponseWeights
variable {K : ℕ}

abbrev Charge (K : ℕ) := Fin K → ℤ
abbrev Labels (n : ℕ) := Fin (n+2) → (Fin (n+2) → Bool)

/-- The coefficient bound survives subtraction of any multiple
of a short charge that uses an additional coordinate. -/
theorem survives (m u : Charge K) (hm : m ∈ Orbit.charges K)
    (hu : u ≠ 0) {i : Fin K} (hi : m i ≠ 0) (hz : u i = 0) (a : ℝ) :
    ∃ j, 1/4 ≤ |(u j:ℝ) - a*m j| := by
  by_cases ha : 1/4 ≤ |a|
  · refine ⟨i,?_⟩
    rw [hz,Int.cast_zero,zero_sub,abs_neg,abs_mul]
    exact ha.trans (le_mul_of_one_le_right (abs_nonneg _)
      (by exact_mod_cast Int.one_le_abs hi))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  have hj' : 1 ≤ |(u j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hm' : |(m j:ℝ)| ≤ 3 := by exact_mod_cast (Orbit.mem_charges m).mp hm j
  have hh : |a*(m j:ℝ)| ≤ 1/4*3 := by
    rw [abs_mul]
    exact mul_le_mul (lt_of_not_ge ha).le hm' (abs_nonneg _) (by norm_num)
  refine ⟨j,?_⟩
  linarith only [hh,hj',abs_sub_abs_le_abs_sub (u j:ℝ) (a*m j)]

def silent (S : Finset (Fin K)) (m : Charge K) := ∀ j ∈ S, m j = 0

def contrast (x : Coeff n) (f : Labels n) (m u : Charge (n+2)) (a : ℝ) : Coeff n :=
  fun l => vector x f u l-a*vector x f m l

theorem response {x : Coeff n} {f : Labels n} {S : Finset (Fin (n+2))} {c : ℝ}
    (hc : 0 ≤ c) (hctrl : Controls (sites (WithLp.toLp 2 x) f) S c)
    {m u : Charge (n+2)} (hm : m ∈ Orbit.charges (n+2)) (hu : u ≠ 0)
    (h₁ : silent S m) (h₂ : silent S u) {i : Fin (n+2)} (hi : m i ≠ 0)
    (hz : u i = 0) (a : ℝ) :
    ∃ k : Fin (n+2), c/4 ≤ |contrast x f m u a (.inl (k,2))| := by
  let v := fun j => (((u j:ℝ)-a*m j:ℝ):ℂ)
  obtain ⟨j,hj⟩ := survives m u hm hu hi hz a
  obtain ⟨k,hk⟩ := hctrl v (fun j hj => by simp [v,h₁ j hj,h₂ j hj]) j
  let l : PathLabel n := .inl (k,2)
  have he : Matrix.mulVec (sites (WithLp.toLp 2 x) f) v k = (contrast x f m u a l:ℂ) := by
    simp only [sites,Matrix.mulVec,dotProduct,Matrix.of_apply,contrast,vector,v,
      Finset.mul_sum,←sum_sub_distrib,Complex.ofReal_sum]
    refine sum_congr rfl fun b _ => ?_
    unfold l
    push_cast
    ring
  rw [he] at hk
  simp only [v,Complex.norm_real,Real.norm_eq_abs] at hk
  refine ⟨k,le_trans ?_ hk⟩
  rw [show c/4=c*(1/4) by ring]
  exact mul_le_mul_of_nonneg_left hj hc

private theorem bounded_ratio (a b : ℝ) (hab : |b| ≤ |a|) :
    |b/a| ≤ 1 ∧ b = b/a*a := by
  by_cases ha : a=0
  · rw [ha,abs_zero] at hab
    simp [ha,abs_eq_zero.mp (le_antisymm hab (abs_nonneg _))]
  rw [abs_div]
  exact ⟨(div_le_one (abs_pos.mpr ha)).mpr hab,(div_mul_cancel₀ _ ha).symm⟩

theorem eliminate {a b p q t δ : ℝ} (hab : |b| ≤ |a|)
    (h : |t*a+p| < δ) (h' : |t*b+q| < δ) : |q-(b/a)*p| < 2*δ := by
  obtain ⟨hr,he⟩ := bounded_ratio _ _ hab
  have hi : q-b/a*p = (t*b+q)-(b/a)*(t*a+p) := by
    linear_combination -t*he
  rw [hi]
  apply (abs_sub ..).trans_lt
  rw [abs_mul,two_mul]
  exact add_lt_add h' ((mul_le_of_le_one_left (abs_nonneg _) hr).trans_lt h)

#print axioms response
#print axioms eliminate

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
