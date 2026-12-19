import GaloisForLFunctions.HilbertMetric.Kernels.OneFreeDirection

/-!
# A real family of distinct updates

Two independent directions in the free space give a pencil of
reflecting lines. The negative eigenspace of each reflection
distinguishes its parameter from every other one.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

open LinearMap.BilinForm
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {b : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V}

theorem different_lines {v w : V} (h : LinearIndependent ℝ ![v,w]) {s t k : ℝ}
    (e : k • (v+t • w) = v+s • w) : s = t := by
  have hz : ∑ i : Fin 2, ![k-1,k*t-s] i • ![v,w] i = 0 := by
    rw [Fin.sum_univ_two]
    change (k-1) • v + (k*t-s) • w = 0
    rw [sub_smul,one_smul,sub_smul,mul_smul,← add_sub_add_comm,← smul_add,e,sub_self]
  have h₁ : k-1 = 0 := Fintype.linearIndependent_iff.mp h _ hz 0
  have h₂ : k*t-s = 0 := Fintype.linearIndependent_iff.mp h _ hz 1
  rw [sub_eq_zero.mp h₁,one_mul] at h₂
  exact (sub_eq_zero.mp h₂).symm

theorem plane_motion [FiniteDimensional ℝ V] (hs : ∀ x y, b x y = b y x)
    (hd : ∀ x, b x x = 0 → x = 0) (hn : 1 < finrank ℝ V) :
    ∃ f : ℝ → Motion b, Function.Injective f := by
  haveI := finrank_pos_iff.mp (show 0 < finrank ℝ V by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨w,hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank hn hv
  have hm (s : ℝ) : b (v+s • w) (v+s • w) ≠ 0 := by
    intro he
    have he' := hd _ he
    have hne : (-s) • w ≠ v := (linearIndependent_fin2.mp hw).2 (-s)
    exact hne (by rw [neg_smul,← eq_neg_of_add_eq_zero_left he'])
  refine ⟨fun t => ⟨reflectIn b (v+t • w),reflect_keeps hs (hm t)⟩,?_⟩
  intro s t he
  obtain ⟨_,h⟩ := reflect_line (w := v+t • w) (hm s) (congrArg Subtype.val he)
  exact different_lines hw h

end Memory

end
end HilbertMetric.PolynomialFrame
