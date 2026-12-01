import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.AngularWindings.PhysicalTubes.Progressions.Lift
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.AngularWindings.PhysicalTubes.Laboratory
import GaloisForLFunctions.HTGeometry.CircleEmbeddingBiLipschitz

/-! # Sharp scalar lag bound from a progression of physical fits -/

open Matrix Real Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.AngularWindings.PhysicalTubes.Progressions
open SharpOccupation
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

private theorem chord {u y : ℝ} (hu : |u|≤y) (hy : y≤1/2) :
    ‖Complex.exp (((2*π*u:ℝ):ℂ)*Complex.I)-1‖≤2*sin (π*y) := by
  push_cast
  rw [norm_exp_two_pi_sub_one]
  have hy₀ := (abs_nonneg u).trans hu
  have h₀ := mul_nonneg pi_pos.le (abs_nonneg u)
  have hl := mul_le_mul_of_nonneg_left hu pi_pos.le
  have hh := mul_le_mul_of_nonneg_left hy pi_pos.le
  have hs := Real.strictMonoOn_sin.monotoneOn
    (show π*|u|∈Icc (-(π/2)) (π/2) by constructor <;> linarith only [h₀,hl,hh,pi_pos])
    (show π*y∈Icc (-(π/2)) (π/2) by constructor <;> linarith only [h₀,hl,hh,pi_pos]) hl
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith only [hl,hh,pi_pos])
  have he : |sin (π*u)|=sin (π*|u|) := by
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h] at hsin ⊢
      exact abs_of_nonneg hsin
    · rw [abs_of_nonpos h,mul_neg,Real.sin_neg] at hsin ⊢
      exact abs_of_nonpos (by linarith only [hsin])
  rw [he]
  linarith only [hs]

/-- If one target fits an entire progression, the scalar angular radius
of its step is at most twice the fitting radius divided by the step count. -/
theorem laboratory_progression (H : selfAdjoint (Mat I)) (W : unitary (Mat I))
    {e : ℝ} (he : e ∈ Ioo (0 : ℝ) (sqrt 2)) (hx : 4 * physicalArc e < 1)
    (a h : ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ j ≤ m, a + (j : ℝ) * h ∈ laboratoryDates H W e) :
    h∈laboratoryDates H 1 (zeroGateArcTolerance (2*physicalArc e/(m:ℝ))) := by
  let A (i : I) := -H.2.isHermitian.eigenvalues i/(2*π)
  let V := H.2.isHermitian.eigenvectorUnitary
  let R := V⁻¹*W*V
  let x := physicalArc e
  have lift (j : ℕ) : ∃ z : I → ℤ, ∃ p : ℝ, ∀ i,
      |(a+((min j m:ℕ):ℝ)*h)*A i-(circuitTurns R i+(z i:ℝ))-p|≤x/2 := by
    have ht := hf (min j m) (min_le_right ..)
    rw [laboratoryDates_eq] at ht
    obtain ⟨n,p,hp,_⟩ := (date_iff_lift R A he).mp ht
    exact ⟨n,p,hp⟩
  choose z p hp using lift
  obtain ⟨β,n,hn⟩ := lag_lift A (circuitTurns R) p z a h x m hm hx
    (fun j hj => by simpa only [min_eq_left hj] using hp j)
  rw [laboratoryDates_eq]
  simp only [mul_one,inv_mul_cancel]
  refine ⟨β,?_⟩
  rw [←packet_lift A n h β]
  change ‖diagonal (fun i => Complex.exp (((2*π*(h*A i-(n i:ℝ)-β):ℝ):ℂ)*Complex.I))-1‖≤_
  rw [←Matrix.diagonal_one,Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  have hx₀ := (physicalArc_spec he.1 he.2).1.1.le
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
  have hy : x/(m:ℝ)≤1/2 := by
    rw [div_le_iff₀ (by positivity)]
    change 4*x<1 at hx
    linarith only [hx,hm']
  have heq : zeroGateArcTolerance (2*physicalArc e/(m:ℝ))=2*sin (π*(x/(m:ℝ))) := by
    unfold zeroGateArcTolerance
    congr 2
    dsimp only [x]
    ring
  rw [heq]
  have hpos : 0 ≤ 2*sin (π*(x/(m:ℝ))) := by
    have h₀ : 0≤π*(x/(m:ℝ)) := mul_nonneg pi_pos.le (div_nonneg hx₀ (Nat.cast_nonneg _))
    have hle := mul_le_mul_of_nonneg_left hy pi_pos.le
    exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith only [hle,pi_pos]))
  exact (pi_norm_le_iff_of_nonneg hpos).2 (fun i => chord (hn i) hy)

#print axioms laboratory_progression
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.AngularWindings.PhysicalTubes.Progressions
