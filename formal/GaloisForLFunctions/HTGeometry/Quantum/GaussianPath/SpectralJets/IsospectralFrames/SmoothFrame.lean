import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.RowFrame
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth dependence of orthogonal frames on the ordered rows -/

open Matrix Finset InnerProductSpace
open scoped RealInnerProductSpace
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section

variable {K : ℕ} {n : WithTop ℕ∞} {t : ℝ}

private theorem smooth_aux {f : ℝ → Fin K → EuclideanSpace ℝ (Fin K)}
    (hf : ∀ i, ContDiffAt ℝ n (fun s => f s i) t) (hi : LinearIndependent ℝ (f t)) (i : Fin K) :
    ContDiffAt ℝ n (fun s => gramSchmidt ℝ (f s) i) t := by
  apply wellFounded_lt.induction i
  intro i ih
  have he (s : ℝ) : gramSchmidt ℝ (f s) i = f s i -
      ∑ j ∈ Iio i, (⟪gramSchmidt ℝ (f s) j, f s i⟫ /
        ‖gramSchmidt ℝ (f s) j‖ ^ 2) • gramSchmidt ℝ (f s) j := by
    exact eq_sub_iff_add_eq.mpr (gramSchmidt_def'' ℝ (f s) i).symm
  simp_rw [he]
  refine (hf i).sub (ContDiffAt.sum ?_)
  intro j hj
  have h := ih j (mem_Iio.mp hj)
  have hn := gramSchmidt_ne_zero j hi
  exact ((h.inner ℝ (hf i)).div ((h.norm ℝ hn).pow 2)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))).smul h

/-- No loss of smoothness before a row dependence. -/
theorem smooth_frame {A : ℝ → Square K} (ha : (A t).det ≠ 0)
    (h : ∀ i j, ContDiffAt ℝ n (fun s => A s i j) t) (i j : Fin K) :
    ContDiffAt ℝ n (fun s => frame (A s) i j) t := by
  have hf (i) : ContDiffAt ℝ n (fun s => rows (A s) i) t :=
    (contDiffAt_piLp 2).mpr (h i)
  have hg := smooth_aux (f := fun s => rows (A s)) hf (independent_rows ha) i
  have hn := gramSchmidt_ne_zero i (independent_rows ha)
  have hu : ContDiffAt ℝ n (fun s => gramSchmidtNormed ℝ (rows (A s)) i) t :=
    ((hg.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hg
  exact (contDiffAt_piLp 2).mp hu j

theorem smooth_lower {A : ℝ → Square K} (ha : (A t).det ≠ 0)
    (h : ∀ i j, ContDiffAt ℝ n (fun s => A s i j) t) (i j : Fin K) :
    ContDiffAt ℝ n (fun s => lower (A s) i j) t := by
  simp only [lower,Matrix.mul_apply,transpose_apply]
  exact ContDiffAt.sum fun k _ => (h i k).mul (smooth_frame ha h j k)

#print axioms smooth_frame
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
