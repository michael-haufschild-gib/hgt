import GaloisForLFunctions.HTGeometry.Distinctions.FreeRates
import GaloisForLFunctions.HTGeometry.ConstraintFrameRelativity.BernoulliBooleanGibbs

/-!
# The Boolean Gibbs law from stable tests

Total erasure of a point population gives the Boolean product
weight. Its diagonal covariance follows from the existing
linear-statistic identity. No input ensemble was selected.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

open _root_.HTGeometry.ConstraintFrameRelativity

variable {I : Type*} [Fintype I] [DecidableEq I] {C : Set (Set I)} {S : Set I}
  {F : Set I → (Set I → ℝ) → Set I → ℝ}

theorem Random.gibbs (p : Random C F) (s : S ∈ C) (T : Finset I) :
    F ∅ (pointMass S 1) (T : Set I) =
      bernoulliWeight (rate (F ∅ (pointMass S 1))) T := by
  rw [p.point s,bernoulliWeight]
  rw [← Finset.prod_mul_prod_compl T (factorAt (rate (F ∅ (pointMass S 1))) (T : Set I))]
  congr 1
  · exact Finset.prod_congr rfl fun i h => if_pos (show i ∈ (T : Set I) from h)
  exact Finset.prod_congr rfl fun i h =>
    if_neg (show i ∉ (T : Set I) from Finset.mem_compl.mp h)

def average (μ : Set I → ℝ) (f : Finset I → ℝ) := ∑ T : Finset I, μ (T : Set I) * f T

theorem Random.as_average (p : Random C F) (s : S ∈ C) (f : Finset I → ℝ) :
    average (F ∅ (pointMass S 1)) f = bernoulliExp (rate (F ∅ (pointMass S 1))) f :=
  Finset.sum_congr rfl fun T _ => congrArg (fun t => t * f T) (p.gibbs s T)

theorem Random.covariance (p : Random C F) (s : S ∈ C) (a b : I → ℝ) :
    let μ := F ∅ (pointMass S 1)
    average μ (fun T => linearStat a T * linearStat b T)
      - average μ (linearStat a) * average μ (linearStat b) =
      ∑ i, a i * b i * (rate μ i * (1 - rate μ i)) := by
  dsimp only
  rw [p.as_average s,p.as_average s,p.as_average s]
  exact bernoulliCov_linearStat _ _ _

#print axioms Random.gibbs
#print axioms Random.as_average
#print axioms Random.covariance

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
