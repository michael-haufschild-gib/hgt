import GaloisForLFunctions.HilbertMetric.Kernels.OmittedSites

/-!
# Sharp amount hidden by omitting sites

Compare polynomial families at precision 2N which have contact at
least N between every two labels. If the images on a nonempty set
coincide, their losses differ by at most N times the number of
omitted sites. Equality describes both conditional families exactly.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
open HTGeometry.ConstraintRelativity.Detector.Jets

theorem Depth.raise_order {U : Family ι} (h : Depth N U) {m : ℕ} (hm : N ≤ m) : Depth m U := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨h.1,fun x => ?_⟩
  rw [pow_add,mul_smul]
  exact h.2 _

variable [Fintype ι] {U V : Family ι}

theorem loss_anti (h : Depth N U) (k : Depth N V) (he : U ≤ V) : loss V ≤ loss U := by
  letI := finite_jet (D := ℝ) ℝ N
  have hl : jets N U ≤ jets N V := Submodule.map_mono he
  have hm := Submodule.finrank_mono hl
  have hc := h.size
  have hd := k.size
  omega

theorem loss_strict (h : Depth N U) (k : Depth N V) (he : U < V) : loss V < loss U := by
  letI := finite_jet (D := ℝ) ℝ N
  have hl : jets N U < jets N V := by
    refine lt_of_le_not_ge (Submodule.map_mono he.le) (fun f => he.not_ge ?_)
    exact fun x hx => (h.mem x).mp (f ((k.mem x).mpr hx))
  have hm : finrank ℝ (jets N U) < finrank ℝ (jets N V) :=
    Submodule.finrank_strictMono hl
  have hc := h.size
  have hd := k.size
  omega

namespace Omission
open Contact

def Congruent (N : ℕ) (V : Family ι) :=
  ∀ x ∈ V, ∀ i j, (X:ℝ[X])^N ∣ x j - x i

omit [Fintype ι] in
theorem congruent (ρ : Test ι κ) (L : Family κ) (N : ℕ) :
    Congruent N (cover ρ N L) := by
  rintro _ ⟨p,y,_,rfl⟩ i j
  refine ⟨y j-y i,?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,common]
  ring

variable [DecidableEq ι] {S : Finset ι}

theorem changes_le (hc : Congruent N V) (hs : S.Nonempty) :
    changes V S ≤ bottom ↥(Sᶜ) N := by
  intro x hx
  obtain ⟨i,hi⟩ := hs
  have hd (j : ↥(Sᶜ)) : (X:ℝ[X])^N ∣ x j := by
    have he := hc _ hx i j.val
    change X^N ∣ put S x j.val - put S x i at he
    rwa [put_at _ hi,sub_zero,put_away] at he
  choose y hy using hd
  exact (low _ _).mpr ⟨y,funext hy⟩

theorem width_bound (h : Depth (2*N) U) (k : Depth (2*N) V)
    (hc : Congruent N V) (hs : S.Nonempty) (he : onSites U S = onSites V S) :
    loss U ≤ loss V + (Fintype.card ι - S.card) * N := by
  have ha := (depth h S).size
  have hb := (low_depth ↥(Sᶜ) N).raise_order (show N ≤ 2*N by omega)
  have hl := loss_anti (depth k S) hb (changes_le hc hs)
  rw [bottom_size,Fintype.card_coe,Finset.card_compl] at hl
  rw [Fintype.card_coe,Finset.card_compl,two_mul,mul_add] at ha
  rw [split_loss h S,split_loss k S,he]
  omega

theorem equality (h : Depth (2*N) U) (k : Depth (2*N) V)
    (hc : Congruent N V) (hs : S.Nonempty) (he : onSites U S = onSites V S) :
    loss U = loss V + (Fintype.card ι - S.card) * N ↔
      changes U S = bottom ↥(Sᶜ) (2*N) ∧ changes V S = bottom ↥(Sᶜ) N := by
  rw [split_loss h S,split_loss k S,he]
  have hb := (low_depth ↥(Sᶜ) N).raise_order (show N ≤ 2*N by omega)
  have hi := low_le (depth h S)
  have hj := changes_le hc hs
  have ha := loss_anti (low_depth _ _) (depth h S) hi
  have hh := loss_anti (depth k S) hb hj
  have hu := bottom_size ↥(Sᶜ) (2*N)
  have hv := bottom_size ↥(Sᶜ) N
  rw [Fintype.card_coe,Finset.card_compl,two_mul,mul_add,← two_mul N] at hu
  rw [Fintype.card_coe,Finset.card_compl] at hv
  constructor
  · intro hm
    constructor
    · by_contra hn
      have := loss_strict (low_depth _ _) (depth h S) (lt_of_le_of_ne hi (Ne.symm hn))
      omega
    · by_contra hn
      have := loss_strict (depth k S) hb (lt_of_le_of_ne hj hn)
      omega
  · rintro ⟨hn,hf⟩
    rw [hn,hf,hu,hv]
    omega

end Omission

end
end HilbertMetric.PolynomialFrame
