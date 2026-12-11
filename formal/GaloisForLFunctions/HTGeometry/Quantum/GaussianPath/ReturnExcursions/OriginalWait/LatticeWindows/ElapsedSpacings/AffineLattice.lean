import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.FullRank
import GaloisForLFunctions.HTGeometry.SmithNormalFormDVR

/-! # Homogeneous coordinates for translated winding errors -/

open Finset Matrix
open GaloisForLFunctions.HTGeometry.KleinbockMargulis
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.ElapsedSpacings
noncomputable section

private def extend {m : ℕ} (a : ℝ) (c : Fin m→ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons a fun _ => 0) fun i => Fin.cons (c i) (M i))

private theorem det_extend {m : ℕ} (a : ℝ) (c : Fin m→ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    (extend a c M).det=a*M.det := by
  rw [det_of_firstRow _ (fun j => by simp [extend])]
  congr 1
  · simp [extend]
  · congr 1; ext i j; simp [extend]

private theorem apply_extend {m : ℕ} (a : ℝ) (c : Fin m→ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (n : ℝ) (q : Fin m→ℝ) : (extend a c M).mulVec (Fin.cons n q) =
      Fin.cons (a*n) (fun i => c i*n+M.mulVec q i) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [extend,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  | succ i => simp [extend,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

/-- Integer points with first coordinate one form the translated simultaneous
approximation problem. The winding is the second integer coordinate. -/
def affineLattice {m : ℕ} (b a : ℝ) (w γ y : Fin m→ℝ) :=
  extend b (Fin.cons 0 fun i => w i*γ i) (extend a (fun i => w i*y i) (Matrix.diagonal w))

theorem det_affineLattice {m : ℕ} (b a : ℝ) (w γ y : Fin m→ℝ) :
    (affineLattice b a w γ y).det=b*(a*∏ i,w i) := by
  rw [affineLattice,det_extend,det_extend,Matrix.det_diagonal]

/-- The short vector has first integer coordinate one. Its transverse
coordinates are exactly the scaled affine errors, including their signs. -/
theorem short_affine_vector {m : ℕ} (b a : ℝ) (w γ y : Fin m→ℝ) (n : ℤ) (q : Fin m→ℤ)
    {R : ℝ} (hR : 0<R) (hb : |b|<R) (ha : |a*n|<R)
    (hw : ∀ i, |w i*((n:ℝ)*y i+γ i-q i)|<R) :
    ∃ z : Fin (m+2)→ℤ, z 0=1 ∧ z (Fin.succ 0)=n ∧
      ‖(affineLattice b a w γ y).mulVec (intToReal z)‖<R ∧ latticeDelta (affineLattice b a w γ y)<R := by
  let z := Fin.cons (1:ℤ) (Fin.cons n fun i => -q i)
  have hz : intToReal z=Fin.cons (1:ℝ) (Fin.cons (n:ℝ) fun i => -(q i:ℝ)) := by
    funext i
    induction i using Fin.cases with
    | zero => simp [z,intToReal]
    | succ i => induction i using Fin.cases <;> simp [z,intToReal]
  have he : (affineLattice b a w γ y).mulVec (intToReal z) =
      Fin.cons b (Fin.cons (a*n) fun i => w i*((n:ℝ)*y i+γ i-q i)) := by
    rw [hz,affineLattice,apply_extend,apply_extend]
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp [Matrix.mulVec_diagonal]; ring
  have hn : ‖(affineLattice b a w γ y).mulVec (intToReal z)‖<R := by
    rw [he,pi_norm_lt_iff hR]
    intro i
    induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero,Real.norm_eq_abs] using hb
    | succ i =>
      induction i using Fin.cases with
      | zero => simpa only [Fin.cons_succ,Fin.cons_zero,Real.norm_eq_abs] using ha
      | succ i => simpa only [Fin.cons_succ,Real.norm_eq_abs] using hw i
  have h1 : z 0=1 := by simp [z]
  have hne : z≠0 := fun h => one_ne_zero (h1.symm.trans (congrFun h 0))
  exact ⟨z,h1,by simp [z],hn,(latticeDelta_le _ hne).trans_lt hn⟩

#print axioms det_affineLattice
#print axioms short_affine_vector
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.ElapsedSpacings
