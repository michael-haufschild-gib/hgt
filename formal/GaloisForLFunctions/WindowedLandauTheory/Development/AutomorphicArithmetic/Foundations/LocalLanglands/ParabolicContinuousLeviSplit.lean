import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockParabolicSplitting
import Mathlib.Topology.Algebra.Group.Matrix

/-! The projection onto the diagonal blocks and the diagonal section
are continuous homomorphisms. The kernel identifies with the block
unipotent radical. -/

noncomputable section

open Matrix

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {n m : ℕ} {d : Fin m → ℕ} (e : (Σ i : Fin m, Fin (d i)) ≃ Fin n)

local notation "Q" => blockParabolic K (parabolicLabel d e)

def blockDiagonalParabolicHom : (∀ i : Fin m, GL (Fin (d i)) K) →* Q where
  toFun := blockDiagonalParabolicOver e
  map_one' := Subtype.ext (map_one (blockDiagonalGL e))
  map_mul' g h := Subtype.ext (map_mul (blockDiagonalGL e) g h)

theorem coordinateLeviOver_leftInverse :
    Function.LeftInverse (coordinateLeviOver d e : Q →* (∀ i : Fin m, GL (Fin (d i)) K)) (blockDiagonalParabolicHom e) := by
  intro g
  funext a
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Matrix.blockDiagonal' (fun c => (g c).val)
    (e.symm (e ⟨a, i⟩)) (e.symm (e ⟨a, j⟩)) = (g a).val i j
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq]

theorem continuous_coordinateLeviOver : Continuous (coordinateLeviOver d e : Q → (∀ i : Fin m, GL (Fin (d i)) K)) := by
  apply continuous_pi
  intro a
  have h : Continuous fun p : Q => (coordinateLeviOver d e p a).val :=
    continuous_matrix fun i j => by
      change Continuous fun p : Q => p.val.val ((blockCoordinate d e a i).val) ((blockCoordinate d e a j).val)
      exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _
  apply Units.continuous_iff.mpr
  refine ⟨h, ?_⟩
  convert h.comp (continuous_inv : Continuous (Inv.inv : Q → Q)) using 1
  funext p
  change ((coordinateLeviOver d e p a)⁻¹).val = (coordinateLeviOver d e p⁻¹ a).val
  rw [map_inv, Pi.inv_apply]

theorem continuous_blockDiagonalParabolicHom : Continuous (blockDiagonalParabolicHom e : (∀ i : Fin m, GL (Fin (d i)) K) → Q) := by
  classical
  have h : Continuous fun g : (∀ i : Fin m, GL (Fin (d i)) K) => (blockDiagonalGL e g).val := by
    apply continuous_matrix
    intro i j
    obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective j
    change Continuous fun g : (∀ i : Fin m, GL (Fin (d i)) K) => Matrix.blockDiagonal' (fun c => (g c).val)
      (e.symm (e ⟨a, i⟩)) (e.symm (e ⟨b, j⟩))
    simp only [Equiv.symm_apply_apply]
    by_cases hab : a = b
    · subst b
      simp only [Matrix.blockDiagonal'_apply_eq]
      exact (Units.continuous_val.comp (continuous_apply a)).matrix_elem _ _
    · simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
      exact continuous_const
  have h' : Continuous (blockDiagonalGL e : (∀ i : Fin m, GL (Fin (d i)) K) → GL (Fin n) K) := by
    apply Units.continuous_iff.mpr
    refine ⟨h, ?_⟩
    convert h.comp (continuous_inv : Continuous (Inv.inv : (∀ i : Fin m, GL (Fin (d i)) K) → (∀ i : Fin m, GL (Fin (d i)) K))) using 1
    funext g
    change ((blockDiagonalGL e g)⁻¹).val = (blockDiagonalGL e g⁻¹).val
    rw [map_inv]
  exact h'.subtype_mk _

theorem mem_coordinateLeviOver_ker_iff (p : Q) :
    p ∈ (coordinateLeviOver d e).ker ↔ p.val ∈ blockUnipotentRadical K (parabolicLabel d e) := by
  constructor
  · intro h
    have he : blockDiagonalPart e p = 1 := by
      change blockDiagonalParabolicHom e (coordinateLeviOver d e p) = 1
      rw [show coordinateLeviOver d e p = 1 from h, map_one]
    simpa only [he, inv_one, one_mul] using blockDiagonalPart_inv_mul_mem_radical e p
  · intro h
    have he : blockDiagonalPart e p = 1 := by
      apply Subtype.ext
      apply Units.ext
      ext i j
      rw [blockDiagonalPart_apply]
      split_ifs with h'
      · exact sub_eq_zero.mp (mem_blockUnipotentRadical.mp h i j h'.ge)
      · exact (Matrix.one_apply_ne (fun hij => h' (congrArg (parabolicLabel d e) hij))).symm
    change coordinateLeviOver d e p = 1
    rw [← coordinateLeviOver_leftInverse e (coordinateLeviOver d e p)]
    change coordinateLeviOver d e (blockDiagonalPart e p) = 1
    rw [he, map_one]

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.continuous_coordinateLeviOver
#print axioms GlobalTheory.GLp.continuous_blockDiagonalParabolicHom
#print axioms GlobalTheory.GLp.mem_coordinateLeviOver_ker_iff
