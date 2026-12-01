import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.OrderedParabolicBruhat
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Fin.Tuple.Sort

/-! Reordering the block coordinates reduces arbitrary parabolic double
cosets to the ordered case. -/

noncomputable section

open Matrix DoubleCoset GaloisForLFunctions.HTGeometry

namespace GlobalTheory.GLp

variable {n : ℕ} {k : Type} [Field k]

variable (k) in

noncomputable def blockPermMatrix : Equiv.Perm (Fin n) →* GL (Fin n) k :=
  (Matrix.permMatrixHom (n := Fin n) (R := k)).toHomUnits

lemma blockPermMatrix_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (blockPermMatrix k σ : Matrix (Fin n) (Fin n) k) i j = if i = σ j then 1 else 0 := by
  simp only [blockPermMatrix, MonoidHom.coe_toHomUnits, permMatrixHom_apply, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.Perm.inv_eq_iff_eq]

lemma mul_blockPermMatrix_apply (M : Matrix (Fin n) (Fin n) k) (σ : Equiv.Perm (Fin n)) (r c : Fin n) :
    (M * (blockPermMatrix k σ : Matrix (Fin n) (Fin n) k)) r c = M r (σ c) := by
  simp [mul_apply, blockPermMatrix_apply]

lemma blockPermMatrix_mul_apply (M : Matrix (Fin n) (Fin n) k) (σ : Equiv.Perm (Fin n)) (r c : Fin n) :
    ((blockPermMatrix k σ : Matrix (Fin n) (Fin n) k) * M) r c = M (σ⁻¹ r) c := by
  rw [mul_apply, Fintype.sum_eq_single (σ⁻¹ r)]
  · simp [blockPermMatrix_apply]
  · intro a ha
    rw [blockPermMatrix_apply, if_neg, zero_mul]
    rintro rfl
    exact ha (by simp)

private theorem blockPermMatrix_eq_monomial (w : Equiv.Perm (Fin n)) :
    blockPermMatrix k w = matrixMonomialUnit w (fun _ => 1) := by
  apply Units.ext
  ext i j
  rw [blockPermMatrix_apply]
  rfl

section Reindex

variable {F : Type} [Field F]

theorem conj_blockPermMatrix_mem_blockUpper_iff {β : Fin n → ℕ}
    (s : Equiv.Perm (Fin n)) {g : GL (Fin n) F} :
    blockPermMatrix F s * g * (blockPermMatrix F s)⁻¹ ∈ blockParabolic F β ↔ g ∈ blockParabolic F (β ∘ s) := by
  have key : ∀ r c, ((blockPermMatrix F s * g * (blockPermMatrix F s)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) r c =
      (g : Matrix (Fin n) (Fin n) F) (s⁻¹ r) (s⁻¹ c) := by
    intro r c
    rw [← map_inv, Units.val_mul, Units.val_mul, mul_blockPermMatrix_apply, blockPermMatrix_mul_apply]
  constructor
  · intro h i j hij
    have := h (i := s i) (j := s j) hij
    rw [key] at this
    simpa using this
  · intro h r c hrc
    show ((blockPermMatrix F s * g * (blockPermMatrix F s)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) r c = 0
    rw [key]
    apply h
    simpa using hrc

theorem exists_blockParabolic_doubleCoset_perm (β γ : Fin n → ℕ) (g : GL (Fin n) F) :
    ∃ w : Equiv.Perm (Fin n),
      g ∈ doubleCoset (blockPermMatrix F w) (blockParabolic F β : Set (GL (Fin n) F)) (blockParabolic F γ) := by
  let s := Tuple.sort β
  let t := Tuple.sort γ
  let h := (blockPermMatrix F s)⁻¹ * g * blockPermMatrix F t
  obtain ⟨w, hw⟩ := exists_ordered_blockParabolic_doubleCoset_perm (β ∘ s) (γ ∘ t)
    (Tuple.monotone_sort β) (Tuple.monotone_sort γ) h
  rw [← blockPermMatrix_eq_monomial] at hw
  obtain ⟨b₁, hb₁, b₂, hb₂, heq⟩ := (DoubleCoset.eq _ _ _ _).mp hw
  refine ⟨s * w * t⁻¹, mem_doubleCoset.mpr
    ⟨blockPermMatrix F s * b₁ * (blockPermMatrix F s)⁻¹, (conj_blockPermMatrix_mem_blockUpper_iff s).mpr hb₁,
      blockPermMatrix F t * b₂ * (blockPermMatrix F t)⁻¹, (conj_blockPermMatrix_mem_blockUpper_iff t).mpr hb₂, ?_⟩⟩
  have hg : g = blockPermMatrix F s * h * (blockPermMatrix F t)⁻¹ := by dsimp [h]; group
  rw [hg, heq, map_mul, map_mul, map_inv]
  group

end Reindex

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_blockParabolic_doubleCoset_perm
