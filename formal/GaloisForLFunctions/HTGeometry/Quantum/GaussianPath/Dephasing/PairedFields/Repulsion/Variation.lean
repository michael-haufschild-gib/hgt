import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Rayleigh

/-! # Second variation without differentiating sorted eigenvalues

The signed sum over pairs is a lower bound even when levels cross.
The two perturbations use separate trial bases. -/

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

def test (E : I → ℝ) (Y : Mat I) (a b : ℝ) :=
  score E (response E Y a b (slope (tangent E Y) b))

theorem test_tends (E : I → ℝ) {Y : Mat I} (hy : Y.IsHermitian)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝[≠] 0)) :
    Tendsto (fun n => test E Y (a n) (b n)) atTop (𝓝 (score E (shift E Y))) := by
  exact tendsto_finsetSum _ fun i _ => (response_limit E hy ha hb i).const_mul (position E i)

omit [DecidableEq I] in
private theorem score_formula (E f v : I → ℝ) (a b : ℝ) :
    2*score E (fun i => a*E i+b*f i+b^2*v i) =
      a*spread E + 2*b*score E f + 2*b^2*score E v := by
  rw [←contact E]
  simp only [score,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

def trial (E : I → ℝ) (Y : Mat I) (a b : ℝ) (W : unitaryGroup I ℂ) (i : I) :=
  ((W.val*(a • levels E+b • Y)*W.valᴴ) i i).re

/-- A single signed displacement can be tested in a frame
chosen from the unperturbed spectrum and the perturbation alone. -/
theorem test_bound (E : I → ℝ) {Y : Mat I} (hy : Y.IsHermitian)
    (a b s : ℝ) (hb : b ≠ 0) (hs : ∀ W, spread (trial E Y a b W) ≤ s) :
    a*spread E+2*b*score E (fun i => (Y i i).re)+2*b^2*test E Y a b ≤ s := by
  let W := rotation (tangent_skew E hy) b
  have he : trial E Y a b W = fun i => a*E i+b*(Y i i).re+
      b^2*response E Y a b (slope (tangent E Y) b) i :=
    funext (trial_row E Y a b W _ (rotation_sub _ hb))
  apply le_trans _ ((supports E _).trans (hs W))
  rw [he,score_formula]
  exact le_rfl

def certificate (E : I → ℝ) (Y : Mat I) (a b : ℝ) :=
  test E Y a b + test E Y a (-b)

theorem certificate_bound (E : I → ℝ) {Y : Mat I} (hy : Y.IsHermitian)
    {a b s t : ℝ} (hb : b ≠ 0) (hs : ∀ W, spread (trial E Y a b W) ≤ s)
    (ht : ∀ W, spread (trial E Y a (-b) W) ≤ t) :
    certificate E Y a b ≤ (s+t-2*a*spread E)/(2*b^2) := by
  rw [le_div_iff₀ (by positivity),certificate]
  linarith only [test_bound E hy a b s hb hs,test_bound E hy a (-b) t (neg_ne_zero.mpr hb) ht]

theorem certificate_limit (E : I → ℝ) {Y : Mat I} (hy : Y.IsHermitian)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝[≠] 0)) :
    Tendsto (fun n => certificate E Y (a n) (b n)) atTop (𝓝 (stress E Y)) := by
  have hm : Tendsto (fun n => -b n) atTop (𝓝[≠] 0) := by
    obtain ⟨h,h'⟩ := tendsto_nhdsWithin_iff.mp hb
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa only [neg_zero] using h.neg,h'.mono fun _ hn => neg_ne_zero.mpr hn⟩
  rw [←stress_eq E hy,two_mul]
  exact (test_tends E hy ha hb).add (test_tends E hy ha hm)

#print axioms certificate_limit
#print axioms certificate_bound

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
