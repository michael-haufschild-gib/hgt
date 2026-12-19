import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactTree
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.UltrametricJets

/-!
# All integral ultrametrics in one fibre on three sites

Only three sites are needed, independently of the cardinality of
the finite ultrametric. The proper projections, all principal volume
orders and the rank of an optimal scalar sensor remain fixed. The
codimension of the sum reads off each distance.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

open Polynomial HilbertMetric.PolynomialFrame HilbertMetric.PolynomialFrame.Memory
namespace Contacts
variable {N k h t : ℕ} {r s : ℝ[X]} {I J : Ideal ℝ[X]}

open HilbertMetric.PolynomialFrame.Deletion
variable {S : Finset (Fin 3)} {i j : Fin 3}
variable {κ : Type*} [Fintype κ] {d : κ → κ → ℕ}

def experiment (hn : 0 < N) (d : κ → κ → ℕ) (i : κ) : Family (Fin 3) :=
  family (good_of_pos N (Balls.positive d i hn))

theorem observations (hn : 0 < N) (d : κ → κ → ℕ) (i : κ) :
    Depth (2*N) (experiment hn d i) ∧
    AlgebraMetric (metric (2*N) (experiment hn d i)) ∧
    height (experiment hn d i) = N ∧ loss (experiment hn d i) = 3*N ∧
    relationCount (experiment hn d i) = 3*N ∧
    (∀ j, loss (outside j (experiment hn d i)) = N) := by
  let g := good_of_pos N (Balls.positive d i hn)
  have he : N+0+N = 2*N := by omega
  refine ⟨he ▸ depth g,he ▸ algebra g,tree_height g,?_,?_,?_⟩
  · exact (colength g).trans (by omega)
  · exact (optimum g).trans (by omega)
  intro j
  fin_cases j
  · exact (principal g).2.2
  · exact (principal g).2.1
  · exact (principal g).1

theorem experiment_fixed (hn : 0 < N) (d : κ → κ → ℕ) (i j : κ) :
    Same (experiment hn d i) (experiment hn d j) :=
  fixed (good_of_pos N (Balls.positive d i hn)) (good_of_pos N (Balls.positive d j hn))

theorem all_projections (hn : 0 < N) (d : κ → κ → ℕ)
    (i j : κ) (S : Finset (Fin 3)) (hs : S ≠ Finset.univ) :
    onSites (experiment hn d i) S = onSites (experiment hn d j) S :=
  all_proper (experiment_fixed hn d i j) S hs

theorem exact_distance (hn : 0 < N)
    (z : ∀ i, d i i = 0) (s : ∀ i j, d i j = d j i)
    (u : ∀ i j l, d i l ≤ max (d i j) (d j l))
    (b : ∀ i j, d i j ≤ N) (i j : κ) :
    lag (experiment hn d i) (experiment hn d j) = d i j := by
  have test (m) : lag (experiment hn d i) (experiment hn d j) ≤ m ↔ d i j ≤ m := by
    unfold experiment
    rw [delay_level,Balls.realizes z s u b j i m,s j i]
  exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)

theorem measured_distance (hn : 0 < N)
    (z : ∀ i, d i i = 0) (s : ∀ i j, d i j = d j i)
    (u : ∀ i j l, d i l ≤ max (d i j) (d j l))
    (b : ∀ i j, d i j ≤ N) (i j : κ) :
    d i j + loss (experiment hn d i ⊔ experiment hn d j) = 3*N := by
  have hi := observations hn d i
  have e := distance hi.1 (observations hn d j).1 (experiment_fixed hn d i j 0)
  rwa [exact_distance hn z s u b,hi.2.2.2.1] at e

end Contacts

end
end HTGeometry.ConstraintRelativity.ThreeBranches
