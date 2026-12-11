import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Compression

/-! # Smooth positive germs through the common bidiagonal pencil -/

open Matrix Finset Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section
variable {K r : ℕ} {n : WithTop ℕ∞}

@[simp] theorem masses_zero (T : Finset (Fin K)) : masses T 0 = 1 := by
  ext k
  simp [masses]

theorem masses_pos (T : Finset (Fin K)) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < masses T t i := by
  filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht i
  by_cases hi : i ∈ T <;> simp [masses,mask,hi]
  linarith only [ht]

theorem smooth_even (d : Fin K → ℝ) (T : Finset (Fin K)) (i j : Fin K) :
    ContDiffAt ℝ n (fun t => evenRows d (masses T t) i j) 0 := by
  simp only [even_entry]
  have hm : ContDiffAt ℝ n (fun t => masses T t j) 0 :=
    contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
  exact contDiffAt_const.mul (hm.sqrt (by simp))

theorem smooth_odd (d : Fin K → ℝ) (T : Finset (Fin K)) (i j : Fin K) :
    ContDiffAt ℝ n (fun t => oddRows d (masses T t) i j) 0 := by
  simp only [oddRows,mul_diagonal]
  exact (smooth_even d T i j).mul contDiffAt_const

private theorem smooth_corner {A : ℝ → Square K} (h : r ≤ K) (ha : (A 0).det ≠ 0)
    (hs : ∀ i j, ContDiffAt ℝ n (fun t => A t i j) 0) :
    ContDiffAt ℝ n (fun t => (corner h (lower (A t))).det) 0 := by
  have ht (t : ℝ) : (corner h (lower (A t))).BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact lower_zero _ (i := Fin.castLE h i) (j := Fin.castLE h j) hij
  simp_rw [fun t => det_of_lowerTriangular _ (ht t)]
  exact contDiffAt_prod fun _ _ => smooth_lower ha hs _ _

theorem smooth_normalization (h : r ≤ K) {d : Fin K → ℝ} (hd : ∀ i, 0 < d i)
    (hi : Function.Injective fun i => d i ^ 2) (T : Finset (Fin K)) :
    ContDiffAt ℝ n (fun t => normalization h d (masses T t)) 0 := by
  have hw := (masses_pos T).self_of_nhds
  exact (smooth_corner (A := fun t => evenRows d (masses T t)) h (det_even hi hw) (smooth_even d T)).mul
    (smooth_corner (A := fun t => oddRows d (masses T t)) h (det_odd hd hi hw) (smooth_odd d T))

theorem smooth_jacobi {d : Fin K → ℝ} (hd : ∀ i, 0 < d i)
    (hi : Function.Injective fun i => d i ^ 2) (T : Finset (Fin K)) (i j : Fin K) :
    ContDiffAt ℝ n (fun t => jacobi d (masses T t) i j) 0 := by
  have hw := (masses_pos T).self_of_nhds
  have he := smooth_frame (n := n) (A := fun t => evenRows d (masses T t))
    (det_even hi hw) (smooth_even d T)
  have ho := smooth_frame (n := n) (A := fun t => oddRows d (masses T t))
    (det_odd hd hi hw) (smooth_odd d T)
  simp only [jacobi,transfer,Matrix.mul_apply,transpose_apply,diagonal_apply]
  exact ContDiffAt.sum fun k _ =>
    (ContDiffAt.sum fun l _ => (he i l).mul contDiffAt_const).mul (ho j k)

#print axioms smooth_jacobi
#print axioms smooth_normalization
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
