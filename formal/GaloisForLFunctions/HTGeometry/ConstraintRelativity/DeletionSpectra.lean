import GaloisForLFunctions.HTGeometry.ConstraintRelativity.UltrametricExperiments
import GaloisForLFunctions.HilbertMetric.Kernels.DeletionUltrametric
import GaloisForLFunctions.HTGeometry.Thermofield.TreeProducts

/-!
# Measuring the deletion tree by composition

On any finite set of equal-colength laws sharing one deletion,
the multiplication at zero through 2N−2 copies measures the tree
up to scale when all delays are bounded by N ≥ 2. Sharpness
already holds for three alternatives on three sites with the
same proper images and the same optimal observation ranks.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

open HilbertMetric.PolynomialFrame HilbertMetric.PolynomialFrame.Deletion
open GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {N m n : ℕ}

theorem level_metric {A : κ → Family ι} (h : ∀ i, Depth m (A i)) (o : ι)
    (e : ∀ i j, outside o (A i) = outside o (A j)) (f : ∀ i j, loss (A i) = loss (A j)) :
    Ultra (lags A) := by
  have t (i j k : κ) := ultrametric (h i) (h j) (h k) (e i j) (e j k) (f i j) (f j k)
  exact ⟨fun i => (t i i i).1.mpr rfl,fun i j => (t i j i).2.1,
    fun i j k => (t i j k).2.2.1⟩

variable [Fintype κ]

theorem compare_levels {A B : κ → Family ι}
    (h : ∀ i, Depth m (A i)) (k : ∀ i, Depth n (B i)) (o : ι)
    (e : ∀ i j, outside o (A i) = outside o (A j)) (f : ∀ i j, loss (A i) = loss (A j))
    (g : ∀ i j, outside o (B i) = outside o (B j)) (s : ∀ i j, loss (B i) = loss (B j))
    (hn : 2 ≤ N) (ha : ∀ i j, lag (A i) (A j) ≤ N) (hb : ∀ i j, lag (B i) (B j) ≤ N) :
    Tables (2*N-2) (lags A) (lags B) ↔ Proportional (lags A) (lags B) :=
  products_recover (level_metric h o e f) (level_metric k o g s) hn ha hb

namespace Contacts

theorem exact_table (hn : 0 < N) {d : κ → κ → ℕ} (h : Ultra d)
    (b : ∀ i j, d i j ≤ N) : lags (experiment hn d) = d :=
  funext fun i => funext fun j => exact_distance hn h.1 h.2.1 h.2.2 b i j

theorem sharp_levels (hn : 2 ≤ N) :
    ∃ A B : Fin 3 → Family (Fin 3),
      (∀ i j, Same (A i) (B j)) ∧
      (∀ L ∈ ({A,B} : Set (Fin 3 → Family (Fin 3))), ∀ i,
        Depth (2*N) (L i) ∧ AlgebraMetric (metric (2*N) (L i)) ∧
        height (L i) = N ∧ loss (L i) = 3*N ∧
        Memory.relationCount (L i) = 3*N ∧ (∀ j, loss (outside j (L i)) = N)) ∧
      (∀ n < 2*N-2, output (lags A) n = output (lags B) n) ∧
        product (lags A) (2*N-2) ≠ product (lags B) (2*N-2) := by
  have h₁ : 1 ≤ N-1 := by omega
  have h₂ : 0 < N := by omega
  refine ⟨experiment h₂ (fork (N-1)),experiment h₂ (fork N),
    fun _ _ => fixed _ _,?_,?_⟩
  · rintro L (rfl|e)
    · exact observations _ _
    rw [Set.mem_singleton_iff] at e
    subst L
    exact observations _ _
  rw [exact_table h₂ (fork_ultra h₁) (fun i j => (fork_bound h₁ i j).trans (by omega)),
    exact_table h₂ (fork_ultra h₂) (fork_bound h₂)]
  exact sharp_product hn

end Contacts

end
end HTGeometry.ConstraintRelativity.ThreeBranches
