import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Diagonal.MultiplexedPhases.UnitaryCompiler
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Subregister.Evolution
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SpectralSorting.WrapPhase

/-! # Synthesis of a basis permutation acting on one side of a wire cut -/

namespace GaloisForLFunctions.HTGeometry.SeparablePhases
noncomputable section
open Matrix DiagonalSynthesis DiagonalSynthesis.MultiplexedPhases Subregister
variable {K m : ℕ} {S : Finset (Fin K)}

def blockSplit (e : Fin m ≃ S) :
    Config K ≃ Config m × OutsideConfiguration (fun _ : Fin K => Bool) S :=
  (configurationSplitEquiv (fun _ : Fin K => Bool) S).trans
    ((Equiv.arrowCongr e.symm (Equiv.refl Bool)).prodCongr (Equiv.refl _))

def blockPermutation (e : Fin m ≃ S) (p : Equiv.Perm (Config m)) :
    Equiv.Perm (Config K) :=
  ((blockSplit e).trans (p.prodCongr (Equiv.refl _))).trans (blockSplit e).symm

theorem blockSplit_perm (e : Fin m ≃ S) (p : Equiv.Perm (Config m)) (x : Config K) :
    blockSplit e (blockPermutation e p x) = (p (blockSplit e x).1, (blockSplit e x).2) :=
  (blockSplit e).apply_symm_apply _

/-- A permutation of the small register is implemented once, in quadratic
small-register dimension; the full-register complement remains idle. -/
theorem realizes_block_permutation (e : Fin m ≃ S) (hm : 2 ≤ m)
    (p : Equiv.Perm (Config m)) :
    Realizes (35*(2^m)^2) ((blockPermutation e p).permMatrix ℂ) := by
  classical
  have hu : p.permMatrix ℂ ∈ Matrix.unitaryGroup (Config m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have hp := realizes_place e (quadratic_unitary_gate_cap hm ⟨_,hu⟩)
  have he : place e (p.permMatrix ℂ) = (blockPermutation e p).permMatrix ℂ := by
    ext x y
    have hxy : blockPermutation e p x = y ↔
        p (blockSplit e x).1 = (blockSplit e y).1 ∧
          (blockSplit e x).2 = (blockSplit e y).2 := by
      rw [← (blockSplit e).injective.eq_iff, blockSplit_perm, Prod.mk.injEq]
    let lx := (blockSplit e x).1
    let ly := (blockSplit e y).1
    by_cases hout : restrictOutsideConfiguration S x = restrictOutsideConfiguration S y
    · change (if _ then (p.permMatrix ℂ) lx ly else 0) = _
      rw [if_pos hout]
      by_cases hloc : p lx = ly
      · have hall := hxy.mpr ⟨hloc, hout⟩
        simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_some_iff, hloc, hall, if_true]
      · have hall : blockPermutation e p x ≠ y := fun h => hloc (hxy.mp h).1
        simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, hloc, hall]
    · have hall : blockPermutation e p x ≠ y := fun h => hout (hxy.mp h).2
      change (if _ then (p.permMatrix ℂ) lx ly else 0) = _
      rw [if_neg hout]
      simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, hall]
  exact he ▸ hp

/-- Conjugating one synthesized diagonal by a small-register permutation changes
only its labeling and pays for two small-register circuits. -/
theorem realizes_block_relabel (e : Fin m ≃ S) (hm : 2 ≤ m)
    (p : Equiv.Perm (Config m)) {P : ℕ} {a : Config K → ℝ} (ha : Realizes P (phases a)) :
    Realizes (35*(2^m)^2 + P + 35*(2^m)^2) (phases (a ∘ blockPermutation e p)) := by
  have hp := realizes_block_permutation e hm p
  have h := (hp.mul ha).mul hp.adjoint
  unfold phases at ha h ⊢
  rw [SpectralSorting.relabel_diagonal] at h
  exact h

#print axioms realizes_block_relabel
end
end GaloisForLFunctions.HTGeometry.SeparablePhases
