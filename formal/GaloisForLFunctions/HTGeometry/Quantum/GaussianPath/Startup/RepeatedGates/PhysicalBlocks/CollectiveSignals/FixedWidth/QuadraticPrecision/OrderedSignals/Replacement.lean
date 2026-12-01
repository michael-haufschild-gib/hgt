import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.SandwichMean

/-! # Replacing evolved output probes by supported unitaries -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ
private abbrev U (I : Type*) [Fintype I] [DecidableEq I] := unitary (Mat I)

/-- For the same input flips, a replacement of each output unitary
pays its operator error multiplied by its inclusion probability. -/
theorem replace_probes (p : ℝ) (hp : p∈Set.Icc (0:ℝ) 1) (L : List (U I × U I × U I)) :
    let f (j : U I × U I × U I) := (j.1,j.2.2)
    let g (j : U I × U I × U I) := (j.2.1,j.2.2)
    ‖sandwichMean p (L.map f) 1-sandwichMean p (L.map g) 1‖≤
      p*(L.map (fun j => ‖j.1.val-j.2.1.val‖)).sum := by
  intro f g
  induction L with
  | nil => simp [sandwichMean]
  | cons a L ih =>
    let X := sandwichMean p (L.map f) 1
    let Y := sandwichMean p (L.map g) 1
    let A := a.1.val
    let B := a.2.1.val
    let Q := a.2.2.val
    have hY : ‖Y‖≤1 := (sandwich_contractive p hp (L.map g) 1).trans_eq norm_one
    have hd : ‖A*X*Q-B*Y*Q‖≤‖X-Y‖+‖A-B‖ := by
      rw [←sub_mul,CStarRing.norm_mul_mem_unitary _ a.2.2.2]
      have h := norm_sub_le_norm_sub_add_norm_sub (A*X) (A*Y) (B*Y)
      rw [←mul_sub,←sub_mul,CStarRing.norm_mem_unitary_mul _ a.1.2] at h
      exact h.trans (add_le_add le_rfl ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hY)))
    change ‖(((1-p:ℝ):ℂ) • X+(p:ℂ) • (A*X*Q))-(((1-p:ℝ):ℂ) • Y+(p:ℂ) • (B*Y*Q))‖≤_
    rw [add_sub_add_comm,←smul_sub,←smul_sub]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hp.2),
      Real.norm_of_nonneg hp.1]
    change (1-p)*‖X-Y‖+p*‖A*X*Q-B*Y*Q‖≤p*(‖A-B‖+(L.map (fun j => ‖j.1.val-j.2.1.val‖)).sum)
    change ‖X-Y‖≤_ at ih
    linarith only [ih,mul_le_mul_of_nonneg_left hd hp.1]

#print axioms replace_probes
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
