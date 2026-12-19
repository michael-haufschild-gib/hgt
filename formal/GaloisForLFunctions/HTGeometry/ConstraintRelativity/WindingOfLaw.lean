import GaloisForLFunctions.HTGeometry.MatrixWienerHopfIndex
import GaloisForLFunctions.HilbertMetric.Kernels.CircleFrame

/-!
# The index of a law

Restrict the canonical polynomial frame to the unit circle and
transpose it. Its Wiener–Hopf operator is Fredholm, of index the
number of missing real readings. The same integer is the winding
of the determinant of this based unitary loop.
-/
namespace HilbertMetric.PolynomialFrame.Boundary
noncomputable section
open GaloisForLFunctions.HTGeometry
open Polynomial Matrix Module
open scoped InnerProductSpace

variable {n N m : ℕ} {L H U : Family (Fin n)}

/-- Real polynomial functional calculus on the circle. -/
def signal : ℝ[X] →ₐ[ℝ] C(UnitCircle, ℂ) := aeval circleCoord

theorem signal_at (p : ℝ[X]) (z : UnitCircle) :
    signal p z = eval₂ Complex.ofRealHom z.val p :=
  (Polynomial.aeval_algHom_apply (ContinuousMap.evalStarAlgHom ℝ ℂ z) circleCoord p).symm

def symbol (Y : PolyMatrix (Fin n) (Fin n)) : Matrix (Fin n) (Fin n) C(UnitCircle, ℂ) :=
  Yᵀ.map signal

theorem point (Y : PolyMatrix (Fin n) (Fin n)) (z : UnitCircle) :
    evalMat (symbol Y) z = (atDisk z.val Y)ᵀ := Matrix.ext fun i j => signal_at (Y j i) z

theorem boundary_unitary {Y : PolyMatrix (Fin n) (Fin n)} (h : InnerRows Y) :
    star (symbol Y) * symbol Y = 1 := by
  apply star_mul_self_of_evalMat
  intro z
  rw [point,Matrix.mem_unitaryGroup_iff']
  have e := congrArg Matrix.transpose (h z.val (norm_coe_unitCircle z))
  rw [Matrix.transpose_mul,Matrix.transpose_one] at e
  exact e

theorem det_symbol {Y : PolyMatrix (Fin n) (Fin n)} {d : ℕ}
    (e : Y.det = X^d) : (symbol Y).det = circleCoord ^ d := by
  have hd := signal.toRingHom.map_det Yᵀ
  rw [Matrix.det_transpose,e,map_pow] at hd
  exact hd.symm.trans (congrArg (fun x => x^d) (aeval_X (R := ℝ) circleCoord))

theorem coordinate_index (d : ℕ) : circleWinding (circleCoord ^ d) = d := by
  have hu : star circleCoord * circleCoord = 1 := by
    apply ContinuousMap.ext
    intro z
    change star (z : ℂ) * (z : ℂ) = 1
    rw [mul_comm,Complex.star_def,Complex.mul_conj',norm_coe_unitCircle,Complex.ofReal_one,one_pow]
  have hv : star (circleCoord^d) * circleCoord^d = 1 := by
    rw [star_pow,← mul_pow,hu,one_pow]
  have h := (fredholmIndex_wienerHopfLift_circlePow d).2
  rw [circlePow,if_pos (Int.natCast_nonneg _),Int.toNat_natCast] at h
  exact (fredholmIndex_wienerHopfLift_eq_circleWinding hv).2.symm.trans h

def lift (Y : PolyMatrix (Fin n) (Fin n)) := matWH (symbol Y)

/-- The sign is fixed by the Cayley coordinate of index +1. -/
theorem index_of_power {Y : PolyMatrix (Fin n) (Fin n)} {d : ℕ}
    (h : InnerRows Y) (e : Y.det = X^d) :
    IsFredholmOp (lift Y) ∧ fredholmIndex (lift Y) = d ∧ circleWinding (symbol Y).det = d := by
  obtain ⟨hf,he⟩ := fredholmIndex_matWH (boundary_unitary h)
  have hw := (congrArg circleWinding (det_symbol e)).trans (coordinate_index d)
  exact ⟨hf,he.trans hw,hw⟩

theorem frame_index (h : Depth N L) :
    IsFredholmOp (lift (frame N L)) ∧ fredholmIndex (lift (frame N L)) = loss L ∧
      circleWinding (symbol (frame N L)).det = loss L :=
  index_of_power (frame_inner _ _) (frame_det h)

end
end HilbertMetric.PolynomialFrame.Boundary
