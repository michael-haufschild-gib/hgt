import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.ColumnSelection
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.Kernel

/-! # Compressing all phase readings of one diagonal layer -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
noncomputable section
variable {I J B L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype B] [Nonempty B]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- A label records one position and one phase per block. -/
def sampledReading (e : J × B ≃ I) (W V : Mat I) (p : L → ℂ) (f : J → B × L) :
    EuclideanSpace ℂ I :=
  ∑ j, (Fintype.card B:ℝ) • column W V (p (f j).2) (e (j,(f j).1))

private theorem sum_blocks {M : Type*} [AddCommMonoid M] (e : J × B ≃ I) (g : I → M) :
    (∑ j, ∑ b, g (e (j,b)))=∑ i, g i := by
  exact (Fintype.sum_prod_type (fun t : J × B => g (e t))).symm.trans (e.sum_comp g)

/-- For q columns per block and phase alphabet L, the
(q·|L|)^(D/q) readings approximate every quantized diagonal layer.
The squared Euclidean error is at most qκD if the largest squared
overlap in the output frame is at most κ. -/
theorem compress_layer (e : J × B ≃ I) (W V : Mat I) (hV : V∈unitary _)
    (p : L → ℂ) (hp : ∀ l, ‖p l‖=1) (w : I → L) {κ : ℝ} (hW : ∀ i j, ‖W i j‖^2≤κ) :
    ∃ f : J → B × L, ‖sampledReading e W V p f-∑ i, column W V (p (w i)) i‖^2 ≤
      (Fintype.card B:ℝ)*(κ*Fintype.card I) := by
  let v (i : I) := column W V (p (w i)) i
  obtain ⟨f,hf⟩ := select_columns (fun j b => v (e (j,b)))
  refine ⟨fun j => (f j,w (e (j,f j))),?_⟩
  rw [sum_blocks e v,sum_blocks e (fun i => ‖v i‖^2)] at hf
  exact hf.trans (mul_le_mul_of_nonneg_left (column_energy W V hV _ (fun i => hp (w i)) hW) (Nat.cast_nonneg _))

#print axioms compress_layer
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
