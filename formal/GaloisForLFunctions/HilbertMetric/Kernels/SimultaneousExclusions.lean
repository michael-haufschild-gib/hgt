import GaloisForLFunctions.HilbertMetric.Kernels.BranchCriterion

/-!
# Simultaneous exclusions at a prescribed distance

Allow extra required signals in H. Provided that the tests on the
isolated sites still pass, one realization can omit any finite list
of signals outside H at once. This identifies the intersection of
the entire stratum, including under positive observations.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n r : ℕ} {i : ι}
variable [Fintype κ]

/-- A scalar output can detect any finite list of nonzero states
in addition to all the nonzero last vectors. -/
theorem extra_marks (h : Depth N H) (w : κ → State H) (hw : ∀ j, w j ≠ 0) :
    ∃ z, HitsEnds H z ∧ ∀ j, z (w j) ≠ 0 := by
  classical
  let v : ι ⊕ κ → State H := Sum.elim (fun i => last H (mark i)) w
  let S := Finset.univ.filter fun j => v j ≠ 0
  let c := fun j => scalar h (v j)
  have hc (j) (hj : j ∈ S) : c j ≠ 0 := by
    intro he
    exact (Finset.mem_filter.mp hj).2 ((scalar_definite h _).mp (LinearMap.congr_fun he _))
  obtain ⟨x,hx⟩ := GaloisForLFunctions.HTGeometry.exists_forall_mem_apply_ne_zero c S hc
  have good (j) (hj : v j ≠ 0) : scalar h x (v j) ≠ 0 := by
    rw [scalar_symm]
    exact hx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  exact ⟨scalar h x,fun i hi => good (.inl i) (last_ne h _ hi),fun j => good (.inr j) (hw j)⟩

theorem avoid (h : Depth N U) {o : ι} (v : Contains o r U H) (e : H ≤ U)
    (hf : ∀ i, level i H = r + level i U)
    (w : κ → VectorPolys ι) (hw : ∀ j, w j ∉ H) :
    ∃ L, Layer U r L ∧ H ≤ L ∧ ∀ j, w j ∉ L := by
  have k := contains_depth h v
  obtain ⟨z,hz,hn⟩ := extra_marks k (fun j => H.mkQ (w j)) fun j he =>
    hw j ((Submodule.Quotient.mk_eq_zero H).mp he)
  refine ⟨_,silent_relative h v e hf hz,below_silent k e z,fun j hj => hn j ?_⟩
  simpa only [one_smul] using hj.2 1

theorem avoid_iff (h : Depth N U) {o : ι} (v : Contains o r U H) (e : H ≤ U)
    (w : κ → VectorPolys ι) :
    (∃ L, Layer U r L ∧ H ≤ L ∧ ∀ j, w j ∉ L) ↔
      (∀ i, level i H = r + level i U) ∧ ∀ j, w j ∉ H := by
  refine ⟨?_,fun ⟨hf,hw⟩ => avoid h v e hf w hw⟩
  rintro ⟨L,f,hl,hw⟩
  refine ⟨fun i => ?_,fun j hj => hw j (hl hj)⟩
  have k := contains_depth h v
  refine le_antisymm (lateness_le ?_) ((f.level h i).symm.le.trans (level_anti k i hl))
  rw [pow_add,mul_smul]
  exact v.2.2.2 _ (at_lateness h (mark i))

omit [Fintype κ] in
theorem forced_iff (h : Depth N U) {o : ι} (v : Contains o r U H) (e : H ≤ U)
    (hf : ∀ i, level i H = r + level i U) (x : VectorPolys ι) :
    (∀ L, Layer U r L → H ≤ L → x ∈ L) ↔ x ∈ H := by
  refine ⟨fun q => ?_,fun hx _ _ hl => hl hx⟩
  by_contra hn
  obtain ⟨L,f,hl,hw⟩ := avoid h v e hf (fun _ : Unit => x) (fun _ => hn)
  exact hw () (q L f hl)

omit [Fintype κ] in
theorem common_iff (h : Depth N U) (a : AlgebraMetric (metric N U))
    (hc : 3 ≤ Fintype.card ι) (o : ι) (e : ∃ L, Layer U r L) (x : VectorPolys ι) :
    (∀ L, Layer U r L → x ∈ L) ↔ x ∈ base o r U := by
  have hf := (layer_iff h a hc o r).mp e
  refine ⟨fun q => ?_,fun hx _ f => f.contains hc o hx⟩
  exact (forced_iff h (spans o r U) (base_below h a o r) hf x).mp (fun L f _ => q L f)

end Deletion

end
end HilbertMetric.PolynomialFrame
