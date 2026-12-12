import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.LevelCurves.Estimates

/-! # Two-level compression of the microscopic operators

Charge each endpoint separately. A single charge bounds every
transition out of that level to a neighbor in the band. -/

namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator
open OrderedResponse Repulsion
variable {n : ℕ}

def discrepancy (x : Coeff n) (j : PathLabel n) (i k : Index n) :=
  ‖matrix x j k k - matrix x j i i‖

def defect (x : Coeff n) (i k : Index n) :=
  ∑ j, (discrepancy x j i k + ‖matrix x j k i‖)

def gapShare (b : ℝ) (x : Coeff n) (j : PathLabel n) (i : Rank n) :=
  ∑ k, expense (vary j) (regular n) b (difference (i,k)) x

def rayShare (x : Coeff n) (j : PathLabel n) (i : Rank n) :=
  ∑ Z ∈ atlas n, expense (vary j) (regular n) 4 (read Z i) x

theorem gapShare_nonneg (b : ℝ) (x : Coeff n) (j : PathLabel n) (i : Rank n) :
    0 ≤ gapShare b x j i := sum_nonneg fun _ _ => expense_nonneg ..

theorem rayShare_nonneg (x : Coeff n) (j : PathLabel n) (i : Rank n) :
    0 ≤ rayShare x j i := sum_nonneg fun _ _ => expense_nonneg ..

private theorem diagonal_at (x : Coeff n) (j : PathLabel n) (i : Rank n) (t : ℝ)
    (h : axisAt j x t ∈ regular n) :
    matrix (axisAt j x t) j (pick (axisAt j x t) i) (pick (axisAt j x t) i) =
      Complex.ofReal (deriv (branch j x i) t) :=
  (branch_root j x i t h).diagonal (field_pencil j x) (field_deriv j x t)
    (i:=pick (axisAt j x t) i) rfl

private theorem discrepancy_at {b : ℝ} (x : Coeff n) (j : PathLabel n) (i k : Rank n) (t : ℝ)
    (h : axisAt j x t ∈ regular n) (hb : |difference (i,k) (axisAt j x t)| ≤ b) :
    discrepancy (axisAt j x t) j (pick (axisAt j x t) i) (pick (axisAt j x t) k) ≤
      gapShare b (axisAt j x t) j i := by
  apply le_trans _ (single_le_sum (f:=fun r =>
    expense (vary j) (regular n) b (difference (i,r)) (axisAt j x t))
    (fun _ _ => expense_nonneg ..) (mem_univ k))
  have hd : HasDerivAt (difference (i,k) ∘ axisAt j x)
      (deriv (branch j x k) t-deriv (branch j x i) t) t :=
    (branch_root j x k t h).1.differentiableAt.hasDerivAt.fun_sub
      (branch_root j x i t h).1.differentiableAt.hasDerivAt
  have hm : t ∈ axisAt j x ⁻¹' regular n := h
  rw [discrepancy,diagonal_at _ _ _ _ h,diagonal_at _ _ _ _ h,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,expense_axis,expense_at hm,sample_eq hd,
    Function.comp_apply,if_pos hb]

private theorem rayShare_at (x : Coeff n) (j : PathLabel n) (i : Rank n) (t : ℝ)
    (h : axisAt j x t ∈ regular n) :
    count n * Real.sqrt (square (entries (speedMatrix (field j x) (branch j x i) t))) ≤
      8 * rayShare (axisAt j x t) j i := by
  let A := field j x t
  let a := branch j x i
  let P := line A (a t)
  have hp : square (entries P) ≤ 1 :=
    (magnitude_line A h (pick (axisAt j x t) i)).le
  apply (clip_speed _ _ hp).trans_eq
  apply congrArg (fun z : ℝ => 8*z)
  apply sum_congr rfl
  intro Z _
  have hd : HasDerivAt (read Z i ∘ axisAt j x)
      (test Z (speedMatrix (field j x) (branch j x i) t)) t :=
    (branch_root j x i t h).test_speed (field_pencil j x) Z
  have hm : t ∈ axisAt j x ⁻¹' regular n := h
  rw [expense_axis,expense_at hm,sample_eq hd]
  rfl

/-- Every transition from the same eigenline uses the same velocity
bound, with its own gap as a prefactor. -/
private theorem transition_at {b : ℝ} (x : Coeff n) (j : PathLabel n) (i k : Rank n) (t : ℝ)
    (h : axisAt j x t ∈ regular n) (hne : i ≠ k)
    (hb : |difference (i,k) (axisAt j x t)| ≤ b) :
    ‖matrix (axisAt j x t) j (pick (axisAt j x t) k) (pick (axisAt j x t) i)‖ ≤
      (8*b/count n)*rayShare (axisAt j x t) j i := by
  let y := axisAt j x t
  have ht := (branch_root j x i t h).transition (field_pencil j x) (field_deriv j x t)
    (i:=pick y i) rfl (show pick y k ≠ pick y i from (pick y).injective.ne hne.symm)
  have he : |E (field j x t) (pick y i)-E (field j x t) (pick y k)| ≤ b := by
    rw [abs_sub_comm]
    exact hb
  have hb' := (abs_nonneg _).trans he
  apply ht.trans
  apply (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)).trans
  have hl := mul_le_mul_of_nonneg_left (rayShare_at x j i t h) hb'
  rw [div_mul_eq_mul_div,le_div_iff₀ (count_pos n)]
  linarith only [hl]

def rankCharge (b : ℝ) (x : Coeff n) (i : Rank n) :=
  ∑ j, (gapShare b x j i+(8*b/count n)*rayShare x j i)

theorem rank_bound {b : ℝ} {x : Coeff n} (h : x ∈ regular n)
    {i k : Rank n} (hne : i ≠ k) (hb : |difference (i,k) x| ≤ b) :
    defect x (pick x i) (pick x k) ≤ rankCharge b x i := by
  apply sum_le_sum
  intro j _
  have hh : axisAt j x (x j) ∈ regular n := by rwa [axis_self]
  have hg : |difference (i,k) (axisAt j x (x j))| ≤ b := by rwa [axis_self]
  have he := add_le_add (discrepancy_at x j i k (x j) hh hg)
    (transition_at x j i k (x j) hh hne hg)
  rwa [axis_self] at he

def charge (b : ℝ) (x : Coeff n) (i : Index n) := rankCharge b x ((pick x).symm i)

theorem charge_nonneg {b : ℝ} (hb : 0 ≤ b) (x : Coeff n) (i : Index n) :
    0 ≤ charge b x i :=
  sum_nonneg fun j _ => add_nonneg (gapShare_nonneg ..)
    (mul_nonneg (div_nonneg (by positivity) (count_pos n).le) (rayShare_nonneg ..))

theorem compression {b : ℝ} {x : Coeff n} (h : x ∈ regular n)
    {i k : Index n} (hne : i ≠ k) (hb : |energies x i - energies x k| ≤ b) :
    defect x i k ≤ charge b x i := by
  have he : |difference ((pick x).symm i,(pick x).symm k) x| ≤ b := by
    change |energies x (pick x ((pick x).symm k)) - energies x (pick x ((pick x).symm i))| ≤ b
    rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply,abs_sub_comm]
  have ht := rank_bound h ((pick x).symm.injective.ne hne) he
  rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at ht
end

/-! ## Uniform local invisibility on narrow bands

One charge per energy bounds the defect against any close neighbor.
The total charge is linear in bandwidth. -/

noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator
open OrderedResponse Repulsion
variable {n : ℕ}

theorem charge_sum (b : ℝ) (x : Coeff n) :
    ∑ i, charge b x i = flux b x + (8*b/count n)*lengthCost x := by
  have hg (j : PathLabel n) : ∑ i, gapShare b x j i = gaps b j x := by
    rw [gaps,Fintype.sum_prod_type]
    rfl
  have hl (j : PathLabel n) : ∑ i, rayShare x j i = ∑ Z ∈ atlas n, rays Z j x := by
    unfold rayShare rays
    rw [sum_comm]
  unfold charge
  rw [Equiv.sum_comp (pick x).symm (rankCharge b x)]
  unfold rankCharge
  rw [sum_comm]
  simp only [sum_add_distrib,←mul_sum,hg,hl]
  rw [lengthCost,sum_comm (s:=atlas n)]
  rfl

def bound (n r : ℕ) (b : ℝ) := 66*b*allowance n*factor n r

theorem total {x : Coeff n} {b : ℕ → ℝ} (h : RegularAt x b)
    {r : ℕ} (hb : 0 < b r) :
    ∑ i, charge (b r) x i ≤ bound n r (b r) := by
  have hc := count_pos n
  have ha := allowance_pos n
  rw [charge_sum]
  have hl := h.2.1.trans (mul_le_mul_of_nonneg_left (base_le n r)
    (show 0 ≤ count n*(allowance n*(2*4)) by positivity))
  apply (add_le_add (h.2.2 r hb) (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 8*b r/count n by positivity))).trans_eq
  unfold bound
  field_simp
  ring

def Covered (x : Coeff n) (b W : ℝ) : Prop :=
  ∃ C : Index n → ℝ, (∀ i, 0 ≤ C i) ∧ (∑ i, C i) ≤ W ∧
    ∀ i k, i ≠ k → |energies x i - energies x k| ≤ b → defect x i k ≤ C i

theorem RegularAt.cover {x : Coeff n} {b : ℕ → ℝ} (h : RegularAt x b)
    {r : ℕ} (hb : 0 < b r) : Covered x (b r) (bound n r (b r)) :=
  ⟨_,charge_nonneg hb.le x,total h hb,fun _ _ => compression h.1⟩

/-- The bandwidth may be read from any prescribed countable menu.
At every retained level the two-level error bound holds against
every other level in the band. -/
theorem gaussian_compressions (b : ℕ → ℕ → ℝ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      ∀ r : ℕ, 0 < b k r → Covered (draw (k+1) ω) (b k r) (bound (k+1) r (b k r)) := by
  filter_upwards [gaussian_costs b] with ω hω
  filter_upwards [hω] with k hk r hr
  exact hk.cover hr
end

#print axioms compression
#print axioms charge_sum
#print axioms gaussian_compressions
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
