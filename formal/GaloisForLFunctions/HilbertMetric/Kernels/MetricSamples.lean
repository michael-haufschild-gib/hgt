import GaloisForLFunctions.HilbertMetric.Kernels.ScaleDistortion
import GaloisForLFunctions.Bottcher.MonodromyObstruction

/-!
# A finite set of scales determines the entire metric

N distinct points of (0,1) suffice for a general reciprocal metric of
degree ≤ 2N. If the value at zero is known, one needs at most N−1.
Each observation also gives the inverse scale, and the two boundary
values equal the identity.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {G H : PolyMatrix ι ι}

theorem at_minus_one (h : Reciprocal N G) : atScale (-1) G = 1 := by
  obtain ⟨L,_,rfl,_⟩ := realize_metric h
  have he := reciprocal_frame N L (by norm_num : (-1:ℝ) ≠ 0)
  rw [inv_neg,inv_one] at he
  rw [metric,gram_scale]
  exact he

theorem inverse_sample (hg : Reciprocal N G) (hh : Reciprocal N H)
    {t : ℝ} (ht : t ≠ 0) (h : atScale t G = atScale t H) : atScale t⁻¹ G = atScale t⁻¹ H := by
  have he := mul_eq_one_comm.mp (hg.2.2.1 _ ht)
  rw [h] at he
  calc
    _ = atScale t⁻¹ G * (atScale t H * atScale t⁻¹ H) := by rw [hh.2.2.1 _ ht,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,he,one_mul]

theorem from_values (hg : Reciprocal N G) (hh : Reciprocal N H)
    (S : Finset ℝ) (hn : 2*N < S.card) (he : ∀ t ∈ S, atScale t G = atScale t H) : G = H := by
  apply Matrix.ext
  intro i j
  apply sub_eq_zero.mp
  apply Bottcher.eq_zero_of_card_roots_gt_natDegree _ S _ (lt_of_le_of_lt
    ((natDegree_sub_le _ _).trans (max_le (hg.2.2.2 i j) (hh.2.2.2 i j))) hn)
  intro t ht
  rw [eval_sub]
  exact sub_eq_zero.mpr (congrArg (fun M : Matrix ι ι ℝ => M i j) (he t ht))

theorem extend_samples (hg : Reciprocal N G) (hh : Reciprocal N H)
    (S : Finset ℝ) (hs : ∀ t ∈ S, 0 < t ∧ t < 1)
    (he : ∀ t ∈ S, atScale t G = atScale t H) :
    ∃ U : Finset ℝ, U.card = 2*S.card + 2 ∧ (0:ℝ) ∉ U ∧ ∀ t ∈ U, atScale t G = atScale t H := by
  classical
  let V := S ∪ S.image Inv.inv
  have hi (t : ℝ) (ht : t ∈ S.image Inv.inv) : 1 < t := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    exact one_lt_inv_iff₀.mpr (hs x hx)
  have hd : Disjoint S (S.image Inv.inv) :=
    Finset.disjoint_left.mpr fun t ht ht' => (hs t ht).2.not_ge (hi t ht').le
  have hc : V.card = 2*S.card := by
    unfold V
    rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ inv_injective,two_mul]
  have hv (t : ℝ) (ht : t ∈ V) : 0 < t ∧ t ≠ 1 := by
    rcases Finset.mem_union.mp ht with h|h
    · exact ⟨(hs t h).1,(hs t h).2.ne⟩
    · exact ⟨zero_lt_one.trans (hi t h),(hi t h).ne'⟩
  have h1 : 1 ∉ V := fun h => (hv 1 h).2 rfl
  have hm : -1 ∉ insert (1:ℝ) V := by
    rw [Finset.mem_insert]
    exact not_or.mpr ⟨by norm_num,fun h => (hv _ h).1.not_ge (by norm_num)⟩
  refine ⟨insert (-1) (insert 1 V),?_,?_,?_⟩
  · rw [Finset.card_insert_of_notMem hm,Finset.card_insert_of_notMem h1,hc]
  · simp only [Finset.mem_insert]
    exact not_or.mpr ⟨by norm_num,not_or.mpr ⟨zero_ne_one,fun h => (hv _ h).1.ne rfl⟩⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · rw [at_minus_one hg,at_minus_one hh]
    rcases Finset.mem_insert.mp ht with rfl|ht
    · rw [unit_value hg,unit_value hh]
    rcases Finset.mem_union.mp ht with ht|ht
    · exact he _ ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    exact inverse_sample hg hh (hs _ hx).1.ne' (he _ hx)

theorem samples (hg : Reciprocal N G) (hh : Reciprocal N H) (S : Finset ℝ)
    (hs : ∀ t ∈ S, 0 < t ∧ t < 1) (hn : N ≤ S.card)
    (he : ∀ t ∈ S, atScale t G = atScale t H) : G = H := by
  obtain ⟨U,hc,_,hu⟩ := extend_samples hg hh S hs he
  exact from_values hg hh U (by omega) hu

theorem with_zero (hg : Reciprocal N G) (hh : Reciprocal N H) (S : Finset ℝ)
    (hs : ∀ t ∈ S, 0 < t ∧ t < 1) (hn : N ≤ S.card + 1)
    (hz : atScale 0 G = atScale 0 H) (he : ∀ t ∈ S, atScale t G = atScale t H) : G = H := by
  obtain ⟨U,hc,h0,hu⟩ := extend_samples hg hh S hs he
  apply from_values hg hh (insert 0 U)
  · rw [Finset.card_insert_of_notMem h0];omega
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact hz
    · exact hu _ ht

end
end HilbertMetric.PolynomialFrame
