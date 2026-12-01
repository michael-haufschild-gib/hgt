import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.ParabolicCellOrder
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.FiniteCellPrefixes
import Mathlib.Topology.LocallyClosed

/-! Parabolic double cosets form a finite stratification by locally closed
cells ordered so that their initial unions are open. -/

noncomputable section

open Matrix Set DoubleCoset

namespace GlobalTheory.GLp

variable {F : Type} [Field F] {n k : ℕ} (β γ : Fin n → ℕ)

def parabolicCell (w : Equiv.Perm (Fin n)) : Set (GL (Fin n) F) :=
  doubleCoset (blockPermMatrix F w) (blockParabolic F β : Set (GL (Fin n) F)) (blockParabolic F γ)

theorem parabolicCell_mul_mem {w : Equiv.Perm (Fin n)} {x : GL (Fin n) F}
    (hx : x ∈ parabolicCell (F := F) β γ w) (q : blockParabolic F γ) :
    x * q.val ∈ parabolicCell (F := F) β γ w := by
  obtain ⟨p, hp, r, hr, rfl⟩ := mem_doubleCoset.1 hx
  exact mem_doubleCoset.2 ⟨p, hp, r * q.val, (blockParabolic F γ).mul_mem hr q.2,
    mul_assoc _ _ _⟩

theorem parabolicCellUnion_mul_mem (w : Fin k → Equiv.Perm (Fin n)) (j : ℕ)
    (x : GL (Fin n) F) (hx : x ∈ cellUnion (parabolicCell β γ ∘ w) j)
    (q : blockParabolic F γ) : x * q.val ∈ cellUnion (parabolicCell β γ ∘ w) j := by
  obtain ⟨l, hl, hx⟩ := (mem_cellUnion _).mp hx
  exact (mem_cellUnion _).mpr ⟨l, hl, parabolicCell_mul_mem β γ hx q⟩

variable [TopologicalSpace F] [IsTopologicalRing F] [T1Space F]

theorem isClosed_blockParabolic :
    IsClosed (blockParabolic F β : Set (GL (Fin n) F)) := by
  have h : (blockParabolic F β : Set (GL (Fin n) F)) =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : β j < β i, {g : GL (Fin n) F | g.val i j = 0} := by
    ext g
    change g.val.BlockTriangular β ↔ _
    simp only [Matrix.BlockTriangular, mem_iInter, mem_setOf_eq]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

theorem exists_parabolicCellFiltration :
    ∃ (k : ℕ) (w : Fin k → Equiv.Perm (Fin n)),
      (∀ g : GL (Fin n) F, ∃! j, g ∈ parabolicCell β γ (w j)) ∧
      (∀ i, IsOpen (cellUnion (parabolicCell (F := F) β γ ∘ w) i)) ∧
      (∀ j, closure (parabolicCell (F := F) β γ (w j)) ∩
        cellUnion (parabolicCell β γ ∘ w) ((j : ℕ) + 1) = parabolicCell β γ (w j)) := by
  obtain ⟨k, w, hcov, hanti⟩ := exists_cellEnumeration (F := F) β γ
  let C := parabolicCell (F := F) β γ ∘ w
  have hd : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    refine disjoint_left.2 fun x hi hj => ?_
    obtain ⟨l, -, hl⟩ := hcov x
    exact hij ((hl i hi).trans (hl j hj).symm)
  have hc : ∀ j, closure (C j) ⊆ ⋃ l : Fin k, ⋃ (_ : j ≤ l), C l :=
    closure_doubleCoset_subset_of_antitone hcov hanti
  exact ⟨k, w, hcov, isOpen_cellUnion hd (fun x => (hcov x).exists) hc,
    closure_inter_cellUnion_succ hd hc⟩

theorem isLocallyClosed_parabolicCell (w : Equiv.Perm (Fin n)) :
    IsLocallyClosed (parabolicCell (F := F) β γ w) := by
  obtain ⟨k, u, hcov, hopen, hclosure⟩ := exists_parabolicCellFiltration (F := F) β γ
  obtain ⟨j, hj, -⟩ := hcov (blockPermMatrix F w)
  have heq : parabolicCell (F := F) β γ w = parabolicCell β γ (u j) :=
    doubleCoset_eq_of_mem hj
  rw [heq]
  refine ⟨_, closure (parabolicCell (F := F) β γ (u j)),
    hopen ((j : ℕ) + 1), isClosed_closure, ?_⟩
  rw [inter_comm, hclosure j]

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_parabolicCellFiltration
#print axioms GlobalTheory.GLp.isLocallyClosed_parabolicCell
