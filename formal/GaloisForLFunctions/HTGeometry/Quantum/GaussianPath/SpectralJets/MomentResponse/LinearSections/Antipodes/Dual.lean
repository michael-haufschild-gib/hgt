import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Words
import Mathlib.Analysis.Normed.Module.HahnBanach
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Condition

/-! # Fields dual to selected level velocities

A lower bound on linear combinations of the selected response
columns gives a bounded readout of each coefficient. Extend this
readout to ambient field space and evaluate on the unit vectors. -/

open Finset Filter Topology MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates
variable {K : ℕ}
open Matrix
variable {S : Finset (Fin K)} {c : ℝ}

private theorem readout (L : (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ)) (j : Fin K)
    (hc : 0 < c) (hn : ∀ v, c * ‖v j‖ ≤ ‖L v‖) :
    ∃ g : (Fin K → ℝ) →L[ℝ] ℝ, ‖g‖ ≤ c⁻¹ ∧ ∀ v, g (L v) = v j := by
  have eq (v w : Fin K → ℝ) (h : L v = L w) : v j = w j := by
    have h₁ := hn (v-w)
    rw [map_sub,h,sub_self,norm_zero,Pi.sub_apply] at h₁
    by_contra hne
    exact h₁.not_gt (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have lift (x : LinearMap.range L) : ∃ v, L v = x.val := x.property
  choose a ha using lift
  let f : LinearMap.range L →ₗ[ℝ] ℝ :=
    { toFun := fun x => a x j
      map_add' := by
        intro x y
        exact eq _ (a x+a y) (by rw [ha,map_add,ha,ha]; rfl)
      map_smul' := by
        intro r x
        change a (r • x) j = (r • a x) j
        exact eq _ _ (by rw [ha,map_smul,ha]; rfl) }
  have hb (x : LinearMap.range L) : ‖f x‖ ≤ c⁻¹ * ‖x‖ := by
    rw [le_inv_mul_iff₀ hc]
    change c * ‖a x j‖ ≤ ‖x.val‖
    exact (hn _).trans_eq (congrArg norm (ha x))
  obtain ⟨g,hg,hn'⟩ := exists_extension_norm_eq (LinearMap.range L) (f.mkContinuous c⁻¹ hb)
  refine ⟨g,hn'.le.trans (f.mkContinuous_norm_le (inv_nonneg.mpr hc.le) hb),fun v => ?_⟩
  let x : LinearMap.range L := ⟨L v, v, rfl⟩
  exact (hg x).trans (eq (a x) v (ha x))

private theorem expand (x : Fin K → ℝ) (g : (Fin K → ℝ) →L[ℝ] ℝ) :
    ∑ i, g (Pi.single i 1) * x i = g x := by
  have he : ∑ i, x i • (Pi.single i 1 : Fin K → ℝ) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [←he,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

/-- The j-th dual field vanishes on all other retained columns. -/
theorem dual (M : Matrix (Fin K) (Fin K) ℝ) (hc : 0 < c)
    (h : Controls (M.map Complex.ofReal) S c) (j : Kept S) :
    ∃ w : Fin K → ℝ, (∀ i, |w i| ≤ c⁻¹) ∧
      ∀ k : Kept S, (∑ i, w i * M i k.val) = if j=k then 1 else 0 := by
  classical
  let A : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i a => if a ∈ S then 0 else M i a
  have hn (v : Fin K → ℝ) : c * ‖v j.val‖ ≤ ‖A.mulVecLin v‖ := by
    let u : Fin K → ℂ := fun a => if a ∈ S then 0 else (v a:ℂ)
    obtain ⟨i,hi⟩ := h u (fun a ha => if_pos ha) j.val
    have hw : ((M.map Complex.ofReal) *ᵥ u) i = ((A.mulVecLin v i : ℝ):ℂ) := by
      simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Complex.ofReal_sum]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ S <;> simp [u,A,ha]
    rw [hw,Complex.norm_real,show u j.val = (v j.val:ℂ) from if_neg j.property,
      Complex.norm_real] at hi
    exact hi.trans (norm_le_pi_norm _ i)
  obtain ⟨g,hg,he⟩ := readout A.mulVecLin j.val hc hn
  refine ⟨fun i => g (Pi.single i 1),fun i => ?_,fun k => ?_⟩
  · have h' := g.le_opNorm (Pi.single i 1)
    rw [Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs] at h'
    exact h'.trans hg
  have hv : (fun i => M i k.val) = A.mulVecLin (Pi.single k.val 1) := by
    funext i
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,A,k.property]
  exact (expand (fun i => M i k.val) g).trans (by
    rw [hv,he,Pi.single_apply,Subtype.val_inj])

#print axioms dual

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
