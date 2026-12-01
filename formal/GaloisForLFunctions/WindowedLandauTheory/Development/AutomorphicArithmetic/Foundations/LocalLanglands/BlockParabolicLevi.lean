import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockUnipotentRadicals

/-! A block parabolic acts on the successive pieces of its flag
by the diagonal blocks. The kernel of this Levi map is the
strict block unipotent radical. -/

noncomputable section

open Matrix
open scoped Classical

namespace GlobalTheory.GLp

variable (k : Type) [Field k] {n : ℕ} (b : Fin n → ℕ)

def blockParabolic : Subgroup (GL (Fin n) k) where
  carrier := {g | g.val.BlockTriangular b}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' h₁ h₂ := h₁.mul h₂
  inv_mem' := fun {g} hg => by
    letI := g.invertible
    change (g⁻¹).val.BlockTriangular b
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

variable {k b}

private theorem squareBlock_mul {M N : Matrix (Fin n) (Fin n) k}
    (hM : M.BlockTriangular b) (hN : N.BlockTriangular b) (j : ℕ) :
    (M * N).toSquareBlock b j = M.toSquareBlock b j * N.toSquareBlock b j := by
  apply Matrix.ext
  intro i a
  let f (t : Fin n) := M i.val t * N t a.val
  change (∑ t, f t) = ∑ t : {t // b t = j}, f t.val
  calc
    _ = ∑ t ∈ Finset.univ.filter (fun t => b t = j), f t := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro t _ ht
      have hne : b t ≠ j := fun he => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      rcases lt_or_gt_of_ne hne with h | h
      · have ht : b t < b i.val := by rw [i.prop]; exact h
        change M i.val t * N t a.val = 0
        rw [hM ht, zero_mul]
      · have ht : b a.val < b t := by rw [a.prop]; exact h
        change M i.val t * N t a.val = 0
        rw [hN ht, mul_zero]
    _ = _ := Finset.sum_subtype _ (by simp) f

private theorem squareBlock_one (j : ℕ) :
    (1 : Matrix (Fin n) (Fin n) k).toSquareBlock b j = 1 := by
  apply Matrix.ext
  intro i t
  change (1 : Matrix (Fin n) (Fin n) k) i.val t.val = _
  simp only [Matrix.one_apply, Subtype.val_inj]

/-- The Levi projection to the invertible diagonal blocks. -/
def blockLevi : blockParabolic k b →* (∀ j : ℕ, GL {i : Fin n // b i = j} k) where
  toFun g j :=
    { val := g.val.val.toSquareBlock b j
      inv := (g⁻¹).val.val.toSquareBlock b j
      val_inv := by
        rw [← squareBlock_mul g.prop (g⁻¹).prop, ← Units.val_mul, ← Subgroup.coe_mul,
          mul_inv_cancel, Subgroup.coe_one, Units.val_one, squareBlock_one]
      inv_val := by
        rw [← squareBlock_mul (g⁻¹).prop g.prop, ← Units.val_mul, ← Subgroup.coe_mul,
          inv_mul_cancel, Subgroup.coe_one, Units.val_one, squareBlock_one] }
  map_one' := by
    funext j
    exact Units.ext (squareBlock_one j)
  map_mul' g z := by
    funext j
    exact Units.ext (squareBlock_mul g.prop z.prop j)

theorem blockLevi_ker_mem_iff (g : blockParabolic k b) :
    g ∈ (blockLevi (k := k) (b := b)).ker ↔ g.val ∈ blockUnipotentRadical k b := by
  rw [MonoidHom.mem_ker, mem_blockUnipotentRadical]
  constructor
  · intro he i j hij
    by_cases heq : b i = b j
    · let u : {t : Fin n // b t = b j} := ⟨i, heq⟩
      let v : {t : Fin n // b t = b j} := ⟨j, rfl⟩
      have hh := congrArg (fun f : ∀ t : ℕ, GL {i : Fin n // b i = t} k =>
        (f (b j)).val u v) he
      have h1 : (1 : Matrix {t : Fin n // b t = b j} {t : Fin n // b t = b j} k) u v =
          (1 : Matrix (Fin n) (Fin n) k) i j := by
        simp only [Matrix.one_apply, Subtype.ext_iff, u, v]
      exact sub_eq_zero.mpr (hh.trans h1)
    · have hlt := lt_of_le_of_ne hij (Ne.symm heq)
      have hne : i ≠ j := fun h => heq (congrArg b h)
      change g.val.val i j - (1 : Matrix (Fin n) (Fin n) k) i j = 0
      rw [g.prop hlt, Matrix.one_apply_ne hne, sub_zero]
  · intro hu
    funext q
    apply Units.ext
    apply Matrix.ext
    intro i j
    have he := hu i.val j.val (by rw [i.prop, j.prop])
    change g.val.val i.val j.val = (1 : Matrix {t : Fin n // b t = q} {t : Fin n // b t = q} k) i j
    change g.val.val i.val j.val - (1 : Matrix (Fin n) (Fin n) k) i.val j.val = 0 at he
    rw [sub_eq_zero.mp he]
    simp only [Matrix.one_apply, Subtype.val_inj]

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.blockLevi_ker_mem_iff
