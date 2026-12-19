import GaloisForLFunctions.HilbertMetric.Kernels.MetricComparison

/-!
# Order and constant directions of a polynomial metric

For a family at finite depth, take the Gram matrix of its orthogonal
frame. Inclusion is exactly pointwise Loewner order. A constant vector
belongs to the family if and only if the metric fixes it. Neither test
requires marked columns of the frame.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {L H : Family ι} {n : ℕ}

/-- The squared lengths of all real linear combinations of the rows. -/
def metric (N : ℕ) (L : Family ι) := gram (frame N L)

omit [Fintype ι] [DecidableEq ι] in
theorem sym_gram [Fintype κ] (A : PolyMatrix ι κ) : (gram A)ᵀ = gram A := by
  rw [gram,transpose_mul,transpose_transpose]

theorem polarize {G : PolyMatrix ι ι} (hg : Gᵀ = G) (t : ℝ) (i j : ι) :
    form G t (Pi.single i 1 + Pi.single j 1) = form G t (Pi.single i 1) +
      form G t (Pi.single j 1) + 2 * eval t (G i j) := by
  have hs : G j i = G i j := congrArg (fun M : PolyMatrix ι ι => M i j) hg
  simp only [form,mulVec_add,mulVec_single_one,add_dotProduct,dotProduct_add,single_dotProduct,
    one_mul,col_apply,atScale,Matrix.map_apply,hs]
  change (eval t (G i i) + eval t (G i j)) + (eval t (G i j) + eval t (G j j)) =
    eval t (G i i) + eval t (G j j) + 2 * eval t (G i j)
  ring

theorem Below.antisymm {G H : PolyMatrix ι ι} (h : Below G H) (h' : Below H G)
    (hg : Gᵀ = G) (hh : Hᵀ = H) : G = H := by
  apply Matrix.ext
  intro i j
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.Icc_infinite (show (-1:ℝ) < 1 by norm_num))
  intro t ht
  have he (x) : form G t x = form H t x := le_antisymm
    ((below_one _ _).mp h t (abs_le.mpr ht) x) ((below_one _ _).mp h' t (abs_le.mpr ht) x)
  have hp := polarize hg t i j
  rw [he,he,he,polarize hh] at hp
  exact (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (add_left_cancel hp)).symm

/-- The target uses a square basis. The source may have extra columns. -/
theorem test_columns [Fintype κ] {A : PolyMatrix ι ι} {B : PolyMatrix ι κ} {d : ℕ}
    (hr : Represents A L) (hd : A.det = X^d) (ha : InnerRows A) (hb : InnerRows B) :
    Below (gram B) (gram A) ↔ ∀ j, B.col j ∈ L := by
  rw [comparison_iff hd ha hb,solve_columns]
  exact forall_congr' fun j => (hr _).symm

theorem order (h : Depth N L) (k : Depth n H) :
    Below (metric n H) (metric N L) ↔ H ≤ L := by
  rw [metric,metric,comparison_iff (frame_det h) (frame_inner _ _) (frame_inner _ _),
    ← bounded_transform (frame_det h)]
  exact inclusion (represents h) (represents k) (frame_det h)

theorem metric_eq (h : Depth N L) (k : Depth n H) :
    metric n H = metric N L ↔ H = L := by
  constructor
  · intro e
    apply le_antisymm
    · rw [← order h k,e,below_one]
      exact fun _ _ _ => le_rfl
    · rw [← order k h,e,below_one]
      exact fun _ _ _ => le_rfl
  · rintro rfl
    exact ((order h k).mpr le_rfl).antisymm ((order k h).mpr le_rfl)
      (sym_gram _) (sym_gram _)

/-- Equality for an arbitrary boundary-normalized polynomial basis. -/
theorem of_basis {M : PolyMatrix ι ι} {d : ℕ} (h : Depth N L) (hm : Represents M L)
    (hd : M.det = X^d) (hi : InnerRows M) : metric N L = gram M := by
  apply Below.antisymm _ _ (sym_gram _) (sym_gram _)
  · exact (comparison_iff hd hi (frame_inner _ _)).mpr (divides hm (represents h))
  · exact (comparison_iff (frame_det h) (frame_inner _ _) hi).mpr (divides (represents h) hm)

theorem fixed_symm (W : Direction ι) : (fixed W)ᵀ = fixed W := by
  rw [fixed,← Matrix.transpose_map,symmetric]

theorem step_symm (W : Direction ι) : (step W)ᵀ = step W := by
  rw [step,transpose_add,transpose_smul,transpose_sub,transpose_one,fixed_symm]

theorem fixed_constant (W : Direction ι) (v : ι → ℝ) :
    fixed W *ᵥ (C ∘ v) = C ∘ (projector W *ᵥ v) :=
  (funext (C.map_mulVec (projector W) v)).symm

theorem constant_step {W : Direction ι} {v : ι → ℝ} (h : v ∈ W) :
    step W *ᵥ (C ∘ v) = C ∘ v := by
  rw [step,add_mulVec,smul_mulVec,sub_mulVec,one_mulVec,fixed_constant,proj_eq W h,
    sub_self,smul_zero,add_zero]

theorem frame_fixes (N : ℕ) {v : ι → ℝ} (hv : C ∘ v ∈ L) :
    frame N L *ᵥ (C ∘ v) = C ∘ v ∧ (frame N L)ᵀ *ᵥ (C ∘ v) = C ∘ v := by
  induction N generalizing L with
  | zero => rw [frame,transpose_one,one_mulVec];exact ⟨rfl,rfl⟩
  | succ n ih =>
    have hv₀ : v ∈ value L := ⟨_,hv,funext fun _ => eval_C⟩
    have hs := constant_step hv₀
    have hp : C ∘ v ∈ peel L := (in_peel _ _).mpr (hs.symm ▸ hv)
    rw [frame,transpose_mul,← mulVec_mulVec,← mulVec_mulVec,step_symm,hs,(ih hp).1]
    exact ⟨hs,(ih hp).2⟩

theorem metric_fixed (h : Depth N L) (v : ι → ℝ) :
    metric N L *ᵥ (C ∘ v) = C ∘ v ↔ C ∘ v ∈ L := by
  rw [metric,gram,← mulVec_mulVec]
  constructor
  · exact fun he => (represents h _).mpr ⟨_,he⟩
  · intro hv
    rw [(frame_fixes N hv).2,(frame_fixes N hv).1]

end
end HilbertMetric.PolynomialFrame
