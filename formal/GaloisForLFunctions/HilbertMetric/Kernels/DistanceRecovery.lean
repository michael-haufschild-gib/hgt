import GaloisForLFunctions.HilbertMetric.Kernels.ConstantSamples

/-!
# Labelled distances determine the embedded law

The unit fixes the center of the configuration. All squared pairwise
distances in the same realization recover its Gram matrix. At precision
N ≥ 2, N−1 different interior scales therefore suffice for the full law,
including its coupling of different orders.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι]

def distanceSq (G : PolyMatrix ι ι) (t : ℝ) (i j : ι) :=
  form G t (Pi.single i 1 - Pi.single j 1)

theorem distance_entries {G : PolyMatrix ι ι} (hg : Gᵀ = G) (t : ℝ) (i j : ι) :
    distanceSq G t i j =
      atScale t G i i + atScale t G j j - 2 * atScale t G i j := by
  have he : atScale t G j i = atScale t G i j := by
    have hs : (atScale t G)ᵀ = atScale t G := by rw [← scale_transpose,hg]
    exact congrArg (fun M : Matrix ι ι ℝ => M i j) hs
  simp only [distanceSq,form,mulVec_sub,mulVec_single_one,sub_dotProduct,dotProduct_sub,
    single_dotProduct,one_mul,col_apply,he]
  ring

omit [DecidableEq ι] in
theorem center_unique (D : Matrix ι ι ℝ) (hr : ∀ i, ∑ j, D i j = 0)
    (hp : ∀ i j, 2 * D i j = D i i + D j j) : D = 0 := by
  have ht (i : ι) : (Fintype.card ι:ℝ) * D i i + ∑ j, D j j = 0 := by
    have he : ∑ j, 2 * D i j = ∑ j, (D i i + D j j) :=
      Finset.sum_congr rfl (fun j _ => hp i j)
    rw [← Finset.mul_sum,hr,mul_zero,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul] at he
    exact he.symm
  ext i j
  haveI : Nonempty ι := ⟨i⟩
  have hn : (Fintype.card ι:ℝ) ≠ 0 := by positivity
  have hd (j : ι) : D j j = D i i :=
    mul_left_cancel₀ hn (add_right_cancel ((ht j).trans (ht i).symm))
  have hc (j : ι) : D i j = D i i := by
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [hp,hd j,two_mul]
  have hz := hr i
  have ht' : ∑ j, D i j = ∑ _j : ι, D i i := Finset.sum_congr rfl fun j _ => hc j
  rw [ht',Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
  rw [hc j,(mul_eq_zero.mp hz).resolve_left hn]
  rfl

theorem gram_of_distances {G H : PolyMatrix ι ι} (hg : Gᵀ = G) (hh : Hᵀ = H)
    (t : ℝ) (ug : atScale t G *ᵥ 1 = 1) (uh : atScale t H *ᵥ 1 = 1)
    (he : ∀ i j, distanceSq G t i j = distanceSq H t i j) : atScale t G = atScale t H := by
  apply sub_eq_zero.mp
  apply center_unique
  · intro i
    have hx : (atScale t G - atScale t H) *ᵥ 1 = 0 := by rw [sub_mulVec,ug,uh,sub_self]
    simpa only [mulVec,dotProduct,Pi.one_apply,mul_one,Pi.zero_apply] using congrFun hx i
  · intro i j
    have hp := he i j
    rw [distance_entries hg,distance_entries hh] at hp
    simp only [Matrix.sub_apply]
    linarith only [hp]

variable {A B : Subalgebra ℝ (Orders ι N)}

theorem center (ha : ∀ u, (fun _ : ι => u) ∈ A) (t : ℝ) : atScale t (curve A) *ᵥ 1 = 1 := by
  apply metric_constant (lift_depth A ha)
  rw [show C ∘ (1:ι → ℝ) = (1:VectorPolys ι) from funext fun _ => map_one C,lifted,map_one]
  exact A.one_mem

theorem initial_sample (ha : ∀ u, (fun _ : ι => u) ∈ A)
    {t : ℝ} (ht : |t| < 1) (v : ι → ℝ) :
    form (curve A) t v = v ⬝ᵥ v ↔ v ∈ value (liftLaw A) := by
  rw [curve,full_length (lift_depth A ha) ht]
  exact ⟨fun hv => ⟨_,hv,funext fun _ => eval_C⟩,law_constants A v⟩

theorem zero_sample (ha : ∀ u, (fun _ : ι => u) ∈ A) (hb : ∀ u, (fun _ : ι => u) ∈ B)
    {t : ℝ} (ht : |t| < 1) (he : atScale t (curve A) = atScale t (curve B)) :
    atScale 0 (curve A) = atScale 0 (curve B) := by
  have hv : value (liftLaw A) = value (liftLaw B) := by
    ext v
    rw [← initial_sample ha ht,← initial_sample hb ht,form,form,he]
  rw [curve,curve,value_at_zero (lift_depth A ha) (law_constants A),
    value_at_zero (lift_depth B hb) (law_constants B),hv]

/-- All distances refer to rows of the one common normalized frame.
Computing the canonical frame of each pair independently loses data. -/
theorem distances_determine (ha : ∀ u, (fun _ : ι => u) ∈ A)
    (hb : ∀ u, (fun _ : ι => u) ∈ B) (S : Finset ℝ) (hS : S.Nonempty)
    (hs : ∀ t ∈ S, 0 < t ∧ t < 1) (hn : N ≤ S.card + 1)
    (he : ∀ t ∈ S, ∀ i j, distanceSq (curve A) t i j = distanceSq (curve B) t i j) :
    A = B := by
  have hv (t : ℝ) (ht : t ∈ S) : atScale t (curve A) = atScale t (curve B) :=
    gram_of_distances (sym_gram _) (sym_gram _) _ (center ha t) (center hb t) (he t ht)
  obtain ⟨t,ht⟩ := hS
  have hu : |t| < 1 := by rw [abs_of_pos (hs _ ht).1];exact (hs _ ht).2
  exact curve_injective ha hb (with_zero (metric_reciprocal _ _) (metric_reciprocal _ _)
    S hs hn (zero_sample ha hb hu (hv t ht)) hv)

end
end HilbertMetric.PolynomialFrame
