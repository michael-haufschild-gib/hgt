import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.EntryCount

/-! # Counting the positive pairwise phase collisions before a deadline -/

open Set
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.PrecisionResponse
open EmptyVisitFlux
noncomputable section

/-- Positive multiples of a single beat period up to the deadline. An
ordered pair with nonpositive relative velocity contributes no dates. -/
private def beatDates (g T : ℝ) : Finset ℝ :=
  ((Finset.Icc 1 ⌊T*max 0 g⌋₊).image fun m : ℕ => (m:ℝ)/g)

/-- Coincidences of two distinct energy velocities, counting a common date once. -/
def collisionDates {I : Type*} [Fintype I] (w : I → ℝ) (T : ℝ) : Finset ℝ :=
  (Finset.univ : Finset (I×I)).biUnion fun p => beatDates (w p.1-w p.2) T

/-- The count is at most the total number of full relative turns completed. -/
theorem card_collisionDates {I : Type*} [Fintype I] (w : I → ℝ) (T : ℝ) :
    (collisionDates w T).card ≤ ∑ p : I×I, ⌊T*max 0 (w p.1-w p.2)⌋₊ := by
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro p _
  apply Finset.card_image_le.trans
  simp

private theorem mem_beatDates {I : Type*} (w : I → ℝ) {i j : I} {t T : ℝ}
    (hg : w j<w i) (ht : 0<t) (hT : t≤T) (he : flow w t i=flow w t j) :
    t∈beatDates (w i-w j) T := by
  let g := w i-w j
  have hg' : 0<g := sub_pos.mpr hg
  have hz : ((t*g:ℝ):UnitAddCircle)=0 := by
    rw [show t*g=t*w i-t*w j by dsimp only [g]; ring,AddCircle.coe_sub]
    exact sub_eq_zero.mpr he
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
  rw [zsmul_eq_mul,mul_one] at hm
  have hmpos : (0:ℝ) < m := by rw [hm]; exact mul_pos ht hg'
  have hm' : 0 < m := by exact_mod_cast hmpos
  lift m to ℕ using hm'.le
  push_cast at hm
  have hmT : (m:ℝ)≤T*max 0 g := by rw [hm,max_eq_right hg'.le]; exact mul_le_mul_of_nonneg_right hT hg'.le
  refine Finset.mem_image.mpr ⟨m,Finset.mem_Icc.mpr ⟨?_,Nat.le_floor hmT⟩,?_⟩
  · omega
  · exact (div_eq_iff hg'.ne').mpr hm

/-- Off this list all spectral phases are distinct, simultaneously for
every choice of tolerance and every observation origin. -/
theorem injective_off_collisionDates {I : Type*} [Fintype I] (w : I → ℝ)
    (hw : Function.Injective w) {t T : ℝ} (ht : 0<t) (hT : t≤T)
    (hmiss : t∉collisionDates w T) : Function.Injective (flow w t) := by
  intro i j he
  by_contra hne
  rcases lt_or_gt_of_ne (hw.ne hne) with h|h
  · exact hmiss (Finset.mem_biUnion.mpr ⟨(j,i),Finset.mem_univ _,mem_beatDates w h ht hT he.symm⟩)
  · exact hmiss (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,mem_beatDates w h ht hT he⟩)

/-- Every listed date is a genuine collision, and every genuine collision
lies on the positive full-turn clock of its faster level. -/
theorem mem_collisionDates {I : Type*} [Fintype I] (w : I → ℝ)
    (hw : Function.Injective w) {t T : ℝ} (hT : 0≤T) :
    t∈collisionDates w T ↔ 0<t ∧ t≤T ∧ ¬Function.Injective (flow w t) := by
  constructor
  · intro ht
    obtain ⟨p,_,h⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨m,hm,hdate⟩ := Finset.mem_image.mp h
    let g := w p.1-w p.2
    obtain ⟨hn,hm⟩ := Finset.mem_Icc.mp hm
    have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hbound : (m:ℝ)≤T*max 0 g := (Nat.cast_le.mpr hm).trans (Nat.floor_le (mul_nonneg hT (le_max_left ..)))
    have hg : 0<g := by
      by_contra! hn
      rw [max_eq_left hn,mul_zero] at hbound
      exact hmpos.not_ge hbound
    rw [max_eq_right hg.le] at hbound
    change (m:ℝ)/g=t at hdate
    refine ⟨hdate ▸ div_pos hmpos hg,hdate ▸ (div_le_iff₀ hg).mpr hbound,?_⟩
    intro hi
    have he : flow w t p.1=flow w t p.2 := by
      apply sub_eq_zero.mp
      rw [flow,flow,←AddCircle.coe_sub,←mul_sub]
      change ((t*g:ℝ):UnitAddCircle)=0
      rw [←(div_eq_iff hg.ne').mp hdate]
      exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨(m:ℤ),by simp [zsmul_eq_mul]⟩
    exact (sub_pos.mp hg).ne' (congrArg w (hi he))
  · rintro ⟨ht,htT,h⟩
    by_contra hmiss
    exact h (injective_off_collisionDates w hw ht htT hmiss)

#print axioms card_collisionDates
#print axioms injective_off_collisionDates
#print axioms mem_collisionDates
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.PrecisionResponse
