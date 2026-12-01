import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockParabolicDoubleCosets
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Ranks of southwest submatrices classify the double cosets of two
block parabolics. For permutation representatives they recover the
multiplicities in each pair of blocks. -/

noncomputable section

open Matrix Topology Set DoubleCoset

namespace GlobalTheory.GLp

variable {F : Type} [Field F] {n : ℕ}

section Invariants

variable (β γ : Fin n → ℕ)

def cellRank (g : GL (Fin n) F) (a b : ℕ) : ℕ :=
  ((g : Matrix (Fin n) (Fin n) F).submatrix (fun i : {i : Fin n // a ≤ β i} => (i : Fin n))
    (fun j : {j : Fin n // γ j ≤ b} => (j : Fin n))).rank

variable {β γ}

theorem submatrix_mul_of_mem_blockUpper {p : GL (Fin n) F} (hp : p ∈ blockParabolic F β)
    (M : Matrix (Fin n) (Fin n) F) {ι : Type*} (c : ι → Fin n) (a : ℕ) :
    ((p : Matrix (Fin n) (Fin n) F) * M).submatrix (fun i : {i : Fin n // a ≤ β i} => (i : Fin n)) c =
      (p : Matrix (Fin n) (Fin n) F).submatrix (fun i : {i : Fin n // a ≤ β i} => (i : Fin n))
          (fun i : {i : Fin n // a ≤ β i} => (i : Fin n)) *
        M.submatrix (fun i : {i : Fin n // a ≤ β i} => (i : Fin n)) c := by
  ext i j
  simp only [submatrix_apply, mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => a ≤ β k)]
  have h0 : ∑ k : {k : Fin n // ¬ a ≤ β k}, (p : Matrix (Fin n) (Fin n) F) i k * M k (c j) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      have hk : β k < β i := lt_of_lt_of_le (not_le.1 k.2) i.2
      rw [hp hk, zero_mul]
  rw [h0, add_zero]

theorem mul_submatrix_of_mem_blockUpper {q : GL (Fin n) F} (hq : q ∈ blockParabolic F γ)
    (M : Matrix (Fin n) (Fin n) F) {ι : Type*} (r : ι → Fin n) (b : ℕ) :
    (M * (q : Matrix (Fin n) (Fin n) F)).submatrix r (fun j : {j : Fin n // γ j ≤ b} => (j : Fin n)) =
      M.submatrix r (fun j : {j : Fin n // γ j ≤ b} => (j : Fin n)) *
        (q : Matrix (Fin n) (Fin n) F).submatrix (fun j : {j : Fin n // γ j ≤ b} => (j : Fin n))
          (fun j : {j : Fin n // γ j ≤ b} => (j : Fin n)) := by
  ext i j
  simp only [submatrix_apply, mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => γ k ≤ b)]
  have h0 : ∑ k : {k : Fin n // ¬ γ k ≤ b}, M (r i) k * (q : Matrix (Fin n) (Fin n) F) k j = 0 :=
    Finset.sum_eq_zero fun k _ => by
      have hk : γ j < γ k := lt_of_le_of_lt j.2 (not_le.1 k.2)
      rw [hq hk, mul_zero]
  rw [h0, add_zero]

theorem isUnit_det_submatrix_of_mem_blockUpper {p : GL (Fin n) F} (hp : p ∈ blockParabolic F β)
    (a : ℕ) :
    IsUnit ((p : Matrix (Fin n) (Fin n) F).submatrix (fun i : {i : Fin n // a ≤ β i} => (i : Fin n))
      (fun i : {i : Fin n // a ≤ β i} => (i : Fin n))).det := by
  classical
  apply Matrix.isUnit_det_of_right_inverse (B := ((p⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).submatrix
    (fun i : {i : Fin n // a ≤ β i} => (i : Fin n)) (fun i : {i : Fin n // a ≤ β i} => (i : Fin n)))
  rw [← submatrix_mul_of_mem_blockUpper hp, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  exact Matrix.submatrix_one _ Subtype.val_injective

theorem isUnit_det_submatrix_of_mem_blockUpper' {q : GL (Fin n) F} (hq : q ∈ blockParabolic F γ)
    (b : ℕ) :
    IsUnit ((q : Matrix (Fin n) (Fin n) F).submatrix (fun j : {j : Fin n // γ j ≤ b} => (j : Fin n))
      (fun j : {j : Fin n // γ j ≤ b} => (j : Fin n))).det := by
  classical
  apply Matrix.isUnit_det_of_left_inverse (B := ((q⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).submatrix
    (fun j : {j : Fin n // γ j ≤ b} => (j : Fin n)) (fun j : {j : Fin n // γ j ≤ b} => (j : Fin n)))
  rw [← mul_submatrix_of_mem_blockUpper hq, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  exact Matrix.submatrix_one _ Subtype.val_injective

theorem cellRank_mul_mul {p q : GL (Fin n) F} (hp : p ∈ blockParabolic F β)
    (hq : q ∈ blockParabolic F γ) (g : GL (Fin n) F) (a b : ℕ) :
    cellRank β γ (p * g * q) a b = cellRank β γ g a b := by
  classical
  unfold cellRank
  rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, submatrix_mul_of_mem_blockUpper hp,
    mul_submatrix_of_mem_blockUpper hq,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_submatrix_of_mem_blockUpper hp a),
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_submatrix_of_mem_blockUpper' hq b)]

theorem cellRank_of_mem_doubleCoset {g x : GL (Fin n) F}
    (hx : x ∈ doubleCoset g (blockParabolic F β : Set (GL (Fin n) F)) (blockParabolic F γ)) (a b : ℕ) :
    cellRank β γ x a b = cellRank β γ g a b := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_doubleCoset.1 hx
  exact cellRank_mul_mul hp hq g a b

end Invariants

section Permutations

variable {β γ : Fin n → ℕ}

theorem cellRank_blockPermMatrix (w : Equiv.Perm (Fin n)) (a b : ℕ) :
    cellRank β γ (blockPermMatrix F w) a b = (Finset.univ.filter fun j => γ j ≤ b ∧ a ≤ β (w j)).card := by
  classical
  unfold cellRank
  set X := ((blockPermMatrix F w : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).submatrix
    (fun i : {i : Fin n // a ≤ β i} => (i : Fin n)) (fun j : {j : Fin n // γ j ≤ b} => (j : Fin n))
    with hX
  rw [Matrix.rank_eq_finrank_span_cols]
  let v : {j : Fin n // γ j ≤ b ∧ a ≤ β (w j)} → ({i : Fin n // a ≤ β i} → F) :=
    fun t => Pi.single ⟨w t, t.2.2⟩ 1
  have hv : LinearIndependent F v := by
    have := (Pi.basisFun F {i : Fin n // a ≤ β i}).linearIndependent.comp
      (fun t : {j : Fin n // γ j ≤ b ∧ a ≤ β (w j)} => (⟨w t, t.2.2⟩ : {i : Fin n // a ≤ β i}))
      (fun s t hst => Subtype.ext (w.injective (congrArg Subtype.val hst)))
    convert this using 1
    funext t
    simp [v, Pi.basisFun_apply]
  have hspan : Submodule.span F (Set.range Xᵀ) = Submodule.span F (Set.range v) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases h : a ≤ β (w j)
      · apply Submodule.subset_span
        refine ⟨⟨j, j.2, h⟩, ?_⟩
        funext i
        simp only [hX, v, transpose_apply, submatrix_apply, blockPermMatrix_apply, Pi.single_apply,
          Subtype.ext_iff]
      · have h0 : Xᵀ j = 0 := by
          funext i
          simp only [hX, transpose_apply, submatrix_apply, blockPermMatrix_apply, Pi.zero_apply]
          rw [if_neg]
          intro hi
          exact h (hi ▸ i.2)
        rw [h0]
        exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      apply Submodule.subset_span
      refine ⟨⟨t, t.2.1⟩, ?_⟩
      funext i
      simp only [hX, v, transpose_apply, submatrix_apply, blockPermMatrix_apply, Pi.single_apply,
        Subtype.ext_iff]
  rw [show Set.range X.col = Set.range Xᵀ from rfl, hspan, finrank_span_eq_card hv,
    Fintype.card_subtype]

theorem blockPermMatrix_mem_blockUpper {u : Equiv.Perm (Fin n)} (hu : ∀ x, β (u x) = β x) :
    blockPermMatrix F u ∈ blockParabolic F β := by
  intro i j hij
  show ((blockPermMatrix F u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = 0
  rw [blockPermMatrix_apply, if_neg]
  rintro rfl
  rw [hu] at hij
  exact lt_irrefl _ hij

theorem blockPermMatrix_mem_doubleCoset_of_card {w w' : Equiv.Perm (Fin n)}
    (h : ∀ a b, (Finset.univ.filter fun j => γ j ≤ b ∧ a ≤ β (w j)).card =
      (Finset.univ.filter fun j => γ j ≤ b ∧ a ≤ β (w' j)).card) :
    blockPermMatrix F w' ∈ doubleCoset (blockPermMatrix F w) (blockParabolic F β : Set (GL (Fin n) F))
      (blockParabolic F γ) := by
  classical
  have h1 : ∀ a b, (Finset.univ.filter fun j => γ j = b ∧ a ≤ β (w j)).card =
      (Finset.univ.filter fun j => γ j = b ∧ a ≤ β (w' j)).card := by
    intro a b
    cases b with
    | zero => simpa using h a 0
    | succ b =>
      have key : ∀ u : Equiv.Perm (Fin n),
          (Finset.univ.filter fun j => γ j ≤ b + 1 ∧ a ≤ β (u j)).card =
            (Finset.univ.filter fun j => γ j = b + 1 ∧ a ≤ β (u j)).card +
              (Finset.univ.filter fun j => γ j ≤ b ∧ a ≤ β (u j)).card := by
        intro u
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          omega
        · rw [Finset.disjoint_filter]
          intro j _ h1 h2
          omega
      have := h a (b + 1)
      rw [key w, key w', h a b] at this
      omega
  have h2 : ∀ a b, (Finset.univ.filter fun j => γ j = b ∧ β (w j) = a).card =
      (Finset.univ.filter fun j => γ j = b ∧ β (w' j) = a).card := by
    intro a b
    have key : ∀ u : Equiv.Perm (Fin n),
        (Finset.univ.filter fun j => γ j = b ∧ a ≤ β (u j)).card =
          (Finset.univ.filter fun j => γ j = b ∧ β (u j) = a).card +
            (Finset.univ.filter fun j => γ j = b ∧ a + 1 ≤ β (u j)).card := by
      intro u
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      · rw [Finset.disjoint_filter]
        intro j _ h1 h2
        omega
    have := h1 a b
    rw [key w, key w', h1 (a + 1) b] at this
    omega

  have hcard : ∀ c : ℕ × ℕ, Fintype.card {j : Fin n // (β (w j), γ j) = c} =
      Fintype.card {j : Fin n // (β (w' j), γ j) = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have e1 : (Finset.univ.filter fun j => (β (w j), γ j) = c) =
        Finset.univ.filter fun j => γ j = c.2 ∧ β (w j) = c.1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
      tauto
    have e2 : (Finset.univ.filter fun j => (β (w' j), γ j) = c) =
        Finset.univ.filter fun j => γ j = c.2 ∧ β (w' j) = c.1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
      tauto
    rw [e1, e2, h2]
  let v : Fin n ≃ Fin n := Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hcard c)
  have hv : ∀ j, (β (w' (v j)), γ (v j)) = (β (w j), γ j) := fun j =>
    Equiv.ofFiberEquiv_map (fun c => Fintype.equivOfCardEq (hcard c)) j
  have hvβ : ∀ j, β (w' (v j)) = β (w j) := fun j => (Prod.ext_iff.1 (hv j)).1
  have hvγ : ∀ j, γ (v j) = γ j := fun j => (Prod.ext_iff.1 (hv j)).2
  let u : Equiv.Perm (Fin n) := w' * v * w⁻¹
  have hu : ∀ x, β (u x) = β x := by
    intro x
    simp only [u, Equiv.Perm.mul_apply]
    rw [hvβ]
    simp
  have hv' : ∀ x, γ ((v⁻¹ : Equiv.Perm (Fin n)) x) = γ x := by
    intro x
    have := hvγ ((v⁻¹ : Equiv.Perm (Fin n)) x)
    have h' : v ((v⁻¹ : Equiv.Perm (Fin n)) x) = x := Equiv.apply_symm_apply v x
    rw [h'] at this
    exact this.symm
  refine mem_doubleCoset.2 ⟨blockPermMatrix F u, blockPermMatrix_mem_blockUpper hu, blockPermMatrix F v⁻¹,
    blockPermMatrix_mem_blockUpper hv', ?_⟩
  rw [← map_mul, ← map_mul]
  congr 1
  simp only [u]
  group


end Permutations

variable {β γ : Fin n → ℕ}

theorem mem_doubleCoset_of_cellRank_eq {g x : GL (Fin n) F}
    (h : ∀ a b, cellRank β γ x a b = cellRank β γ g a b) :
    x ∈ doubleCoset g (blockParabolic F β : Set (GL (Fin n) F)) (blockParabolic F γ) := by
  obtain ⟨w, hw⟩ := exists_blockParabolic_doubleCoset_perm β γ g
  obtain ⟨w', hw'⟩ := exists_blockParabolic_doubleCoset_perm β γ x
  have hcnt : ∀ a b, (Finset.univ.filter fun j => γ j ≤ b ∧ a ≤ β (w j)).card =
      (Finset.univ.filter fun j => γ j ≤ b ∧ a ≤ β (w' j)).card := by
    intro a b
    rw [← cellRank_blockPermMatrix (F := F), ← cellRank_blockPermMatrix (F := F), ← cellRank_of_mem_doubleCoset hw,
      ← cellRank_of_mem_doubleCoset hw', h]
  have hww' := blockPermMatrix_mem_doubleCoset_of_card (F := F) hcnt
  rw [doubleCoset_eq_of_mem hw, ← doubleCoset_eq_of_mem hww']
  exact hw'

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.mem_doubleCoset_of_cellRank_eq
