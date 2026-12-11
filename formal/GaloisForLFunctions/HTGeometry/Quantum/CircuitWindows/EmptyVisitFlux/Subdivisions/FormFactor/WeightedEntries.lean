import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.GaussianLaw

/-! # Bounded weighted sums on distinct scalar entries -/
open Filter Set Topology
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
noncomputable section

private theorem union_sum_le {I X : Type*} [DecidableEq X] (F : I→Finset X) (v : X→ℝ)
    (hv : ∀ x, 0≤v x) (s : Finset I) :
    (∑ x∈s.biUnion F, v x) ≤ ∑ i∈s, ∑ x∈F i, v x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi h =>
    rw [Finset.biUnion_insert,Finset.sum_insert hi]
    have he := Finset.sum_union_inter (s₁:=F i) (s₂:=s.biUnion F) (f:=v)
    have hh := Finset.sum_nonneg (s:=(F i)∩(s.biUnion F)) (fun x _ => hv x)
    linarith only [he,hh,h]

/-- Losing a repeated label costs at most M for each redundant record.
Thus bounded observables pass from the flux summed by ordered pairs to
the mean over distinct real entry dates. -/
theorem merged_entry_mean {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]
    (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) (r : ℝ) (hr : 0<r) (hs : r<1/2)
    (w : ℝ→ℝ) (M p : ℝ) (hw : ∀ t, w t∈Icc 0 M)
    (hpair : ∀ i j, Tendsto (fun T : ℝ => (∑ t∈markedDates E i j r (forwardUnitArc r) T, w t)/T)
      atTop (𝓝 (p*(r^(Fintype.card I-2)*(max 0 (E i-E j)/(2*Real.pi)))))) :
    Tendsto (fun T : ℝ => (∑ t∈entryDates E r T, w t)/(entryDates E r T).card) atTop (𝓝 p) := by
  let F (i : I×I) (T : ℝ) := markedDates E i.1 i.2 r (forwardUnitArc r) T
  let V (T : ℝ) := entryDates E r T
  let a (i : I×I) := r^(Fintype.card I-2)*(max 0 (E i.1-E i.2)/(2*Real.pi))
  let b := r^(Fintype.card I-2)*pairTurnRate E
  have hsum : ∑ i, a i=b := by dsimp only [a,b,pairTurnRate]; rw [Finset.mul_sum]
  have hb : 0<b := mul_pos (pow_pos hr _) (pair_rate_pos E hi)
  have hc := entry_count_rate E hi hr hs
  have hf : Tendsto (fun T : ℝ => (∑ i, ((F i T).card:ℝ))/T) atTop (𝓝 b) := by
    simp_rw [Finset.sum_div,←hsum]
    exact tendsto_finsetSum _ fun i _ => markedDates_rate E hi i.1 i.2 ⟨r,hr.le,hs.le⟩ _ (Or.inr rfl)
  have htop : Tendsto (fun T : ℝ => (∑ i, ∑ t∈F i T, w t)/T) atTop (𝓝 (p*b)) := by
    simp_rw [Finset.sum_div,←hsum,Finset.mul_sum]
    apply tendsto_finsetSum
    intro i _
    simpa only [F,a,Finset.sum_div] using hpair i.1 i.2
  have hlow := ((hc.sub hf).const_mul M).add htop
  change Tendsto _ _ (𝓝 (M*(b-b)+p*b)) at hlow
  rw [sub_self,mul_zero,zero_add] at hlow
  have hval : Tendsto (fun T : ℝ => (∑ t∈V T, w t)/T) atTop (𝓝 (p*b)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow htop
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      have hh := union_sum_le (fun i => F i T) (fun t => M-w t) (fun t => sub_nonneg.mpr (hw t).2) Finset.univ
      simp_rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hh
      rw [←Finset.sum_mul] at hh
      change M*(((V T).card:ℝ)/T-(∑ i, ((F i T).card:ℝ))/T)+(∑ i, ∑ t∈F i T, w t)/T ≤ _
      rw [←sub_div,←mul_div_assoc,←add_div]
      apply div_le_div_of_nonneg_right _ hT.le
      change (V T).card*M-(∑ t∈V T,w t) ≤ _ at hh
      linarith only [hh]
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      exact div_le_div_of_nonneg_right (union_sum_le (fun i => F i T) w (fun t => (hw t).1) Finset.univ) hT.le
  have hd := hval.div hc hb.ne'
  rw [mul_div_cancel_right₀ _ hb.ne'] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact div_div_div_cancel_right₀ hT.ne' _ _

#print axioms merged_entry_mean
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
