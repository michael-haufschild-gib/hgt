import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.RankFraction
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.Sharpness
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.GlobalPhase.PhaseCubes
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.ProductMoment

/-! # Mean and concentration of the discarded rank under Haar energy phases -/
open Matrix Metric MeasureTheory Filter Finset Set Real ProbabilityTheory
open scoped Matrix.Norms.L2Operator Topology ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.PhysicalTimes.PlateauRanks
open Bulk.SparseProbes.RankWindows SharpOccupation.UnitaryBalls
open private basis from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.SpectralLaw
open private phase_unitary from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AngularError.Products
noncomputable section
private abbrev Bits (N : ℕ) := Fin N→Bool
private abbrev Reg (N : ℕ) := Matrix (Bits N) (Bits N) ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
variable {N d : ℕ}

/-- Every strict excess among finitely many spectral displacements survives
some common positive enlargement of the tolerance. -/
private theorem enlarge (U : unitary (Reg N)) (e : ℝ) :
    ∃ δ>e, tailRank U δ=tailRank U e := by
  have hall : ∀ᶠ k : ℕ in atTop, ∀ i : Fin N→Bool, e<‖1-values U i‖ →
      e+1/((k:ℝ)+1)<‖1-values U i‖ := by
    apply eventually_all.mpr
    intro i
    by_cases h : e<‖1-values U i‖
    · have ht : Tendsto (fun k : ℕ => e+1/((k:ℝ)+1)) atTop (𝓝 e) :=
        by simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add e
      exact (ht.eventually_lt_const h).mono fun _ hk _ => hk
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  obtain ⟨k,hk⟩ := hall.exists
  have hpos : 0<1/((k:ℝ)+1) := by positivity
  refine ⟨_,lt_add_of_pos_right _ hpos,?_⟩
  unfold tailRank
  congr 1
  ext i
  simp only [mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun hh => (lt_add_of_pos_right e hpos).trans hh,hk i⟩

/-- The exact rank sublevel is a closed distance sublevel in operator norm. -/
theorem closed_tail_le (e : ℝ) (he : 0≤e) (r : ℕ) :
    IsClosed {U : unitary (Reg N) | tailRank U e≤r} := by
  let S := {B : Reg N | B.rank≤r}
  have hS : S.Nonempty := ⟨0,by simp [S]⟩
  have heq : {U : unitary (Reg N) | tailRank U e≤r} =
      {U | infDist (1-U.val) S≤e} := by
    ext U
    change tailRank U e≤r ↔ infDist (1-U.val) S≤e
    constructor
    · intro h
      obtain ⟨B,hB,hfit⟩ := (tailRank_exact U he r).mpr h
      exact (infDist_le_dist_of_mem (show B∈S from hB)).trans (by rwa [dist_eq_norm])
    · intro h
      obtain ⟨δ,hδ,hk⟩ := enlarge U e
      obtain ⟨B,hB,hh⟩ := (infDist_lt_iff hS).mp (lt_of_le_of_lt h hδ)
      rw [dist_eq_norm] at hh
      rw [←hk]
      exact (tailRank_exact U (he.trans hδ.le) r).mp ⟨B,hB,hh.le⟩
  rw [heq]
  exact isClosed_le ((continuous_infDist_pt _).comp (continuous_const.sub continuous_subtype_val)) continuous_const

theorem measurable_tail (e : ℝ) (he : 0≤e) :
    Measurable (fun U : unitary (Reg N) => (tailRank U e:ℝ)) := by
  apply (measurable_from_nat : Measurable ((↑) : ℕ→ℝ)).comp
  apply measurable_to_countable'
  intro j
  cases j with
  | zero =>
    convert (closed_tail_le (N:=N) e he 0).measurableSet using 1
    ext U
    change tailRank U e=0 ↔ tailRank U e≤0
    omega
  | succ j =>
    have heq : (fun U : unitary (Reg N) => tailRank U e) ⁻¹' {j+1} =
        {U | tailRank U e≤j+1} \ {U | tailRank U e≤j} := by
      ext U
      change (tailRank U e=j+1) ↔ tailRank U e≤j+1 ∧ ¬tailRank U e≤j
      omega
    change MeasurableSet ((fun U : unitary (Reg N) => tailRank U e) ⁻¹' {j+1})
    rw [heq]
    exact (closed_tail_le e he _).measurableSet.diff (closed_tail_le e he _).measurableSet

/-- Changing the physical matrix on k directions changes the tail by at
most k, even when the two relative spectra have unrelated eigenvectors. -/
theorem tail_le_add_rank (C X Y : unitary (Reg N)) (e : ℝ) (he : 0≤e) :
    tailRank (C⁻¹*Y) e ≤ tailRank (C⁻¹*X) e+(Y.val-X.val).rank := by
  obtain ⟨R,hr,hfit⟩ := (physical_rank_iff X C he _).mpr (le_refl _)
  apply (physical_rank_iff Y C he _).mp
  refine ⟨R+(Y.val-X.val),(rank_add_le_rank_add_rank ..).trans (Nat.add_le_add_right hr _),?_⟩
  rwa [show Y.val-C.val-(R+(Y.val-X.val))=X.val-C.val-R by abel]

private theorem tolerance_nonneg {x : ℝ} (hx : x∈Ico (0:ℝ) 1) : 0≤zeroGateArcTolerance x := by
  apply mul_nonneg zero_le_two (sin_nonneg_of_nonneg_of_le_pi
    (div_nonneg (mul_nonneg pi_pos.le hx.1) zero_le_two) ?_)
  linarith only [mul_le_mul_of_nonneg_left hx.2.le pi_pos.le,pi_pos]

private theorem scalar_ball {x : ℝ} (hx : x∈Ico (0:ℝ) 1) :
    volume {t : UnitAddCircle | ‖1-(t.toCircle:ℂ)‖≤zeroGateArcTolerance x}=ENNReal.ofReal x := by
  let S := {t : UnitAddCircle | ‖1-(t.toCircle:ℂ)‖≤zeroGateArcTolerance x}
  have he : {z : UnitAddTorus Unit | ‖packet 0-packet z‖≤zeroGateArcTolerance x} =
      univ.pi (fun _ => S) := by
    ext z
    simp only [mem_setOf_eq,packet,Matrix.diagonal_sub,l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (tolerance_nonneg hx),mem_univ_pi,S,Pi.zero_apply,
      AddCircle.toCircle_zero,Circle.coe_one]
  have h := volume_diagonal_ball (0 : UnitAddTorus Unit) hx
  rw [he,volume_pi_pi] at h
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_unit,pow_one] using h

private def shift {N : ℕ} (U : unitary (Reg N)) (t : UnitAddCircle) : unitary (Reg N) :=
  ⟨_,phase_unitary U.2 (Circle.norm_coe t.toCircle)⟩

private theorem phase_count {N : ℕ} (U : unitary (Reg N)) (t : UnitAddCircle) (e : ℝ) (he : 0≤e) :
    tailRank (shift U t) e=(univ.filter fun i => e<‖1-(t.toCircle:ℂ)*values U i‖).card := by
  let W := basis U
  let d (i : Fin N→Bool) := (t.toCircle:ℂ)*values U i
  have hu : W.val*diagonal d*star W.val=(shift U t).val := by
    have hd : diagonal d=(t.toCircle:ℂ) • diagonal (values U) :=
      diagonal_smul (t.toCircle:ℂ) (values U)
    rw [hd,←(values_spec U).2,Matrix.mul_smul,Matrix.smul_mul]
    change _ • (W.val*(star W.val*U.val*W.val)*star W.val)=_ • U.val
    simp only [mul_assoc,←mul_assoc W.val (star W.val),W.2.2,one_mul,mul_one]
  have hh (r : ℕ) := corrected_diagonal_iff W d r he
  have eqle (r : ℕ) : tailRank (shift U t) e≤r ↔ (univ.filter fun i => e<‖1-d i‖).card≤r := by
    rw [←tailRank_exact _ he]
    simpa only [hu] using hh r
  exact le_antisymm ((eqle _).mpr le_rfl) ((eqle _).mp le_rfl)

/-- Rotating the whole spectrum puts each eigenline in the same arc for
exactly x turns. The eigenbasis and the starting spectrum are arbitrary. -/
theorem circle_mean {N : ℕ} (U : unitary (Reg N)) {x : ℝ} (hx : x∈Ico (0:ℝ) 1) :
    (∫ t : UnitAddCircle, (tailRank (shift U t) (zeroGateArcTolerance x):ℝ))=(2:ℝ)^N*(1-x) := by
  classical
  let e := zeroGateArcTolerance x
  let E (i : Fin N→Bool) := {t : UnitAddCircle | e<‖1-(t.toCircle:ℂ)*values U i‖}
  have hm i : MeasurableSet (E i) := isOpen_lt continuous_const
    ((continuous_const.sub (((continuous_subtype_val.comp AddCircle.continuous_toCircle).mul continuous_const))).norm) |>.measurableSet
  have hvol (i : Fin N→Bool) : volume.real (E i)=1-x := by
    let w : Circle := ⟨values U i,mem_sphere_zero_iff_norm.mpr ((values_spec U).1 i)⟩
    obtain ⟨b,hb⟩ := (AddCircle.homeomorphCircle (T:=1) one_ne_zero).surjective w
    rw [AddCircle.homeomorphCircle_apply] at hb
    let S := {t : UnitAddCircle | ‖1-(t.toCircle:ℂ)‖≤e}
    have hS : MeasurableSet S := (isClosed_le
      ((continuous_const.sub (continuous_subtype_val.comp AddCircle.continuous_toCircle)).norm) continuous_const).measurableSet
    have hco : E i=((fun t : UnitAddCircle => t+b) ⁻¹' S)ᶜ := by
      ext t
      change (e<‖1-(t.toCircle:ℂ)*values U i‖) ↔ ¬‖1-((t+b).toCircle:ℂ)‖≤e
      rw [not_le,AddCircle.toCircle_add,Circle.coe_mul,hb]
    have hpre : MeasurableSet ((fun t : UnitAddCircle => t+b) ⁻¹' S) :=
      hS.preimage (measurePreserving_add_right volume b).measurable
    rw [hco,measureReal_compl hpre,probReal_univ,
      (measurePreserving_add_right volume b).measureReal_preimage hS.nullMeasurableSet,measureReal_def,
      scalar_ball hx,ENNReal.toReal_ofReal hx.1]
  have hc (t : UnitAddCircle) : (tailRank (shift U t) e:ℝ) =
      ∑ i, (E i).indicator (fun _ => (1:ℝ)) t := by
    rw [phase_count _ _ _ (tolerance_nonneg hx),Finset.card_filter]
    push_cast
    apply sum_congr rfl
    intro i _
    by_cases h : zeroGateArcTolerance x<‖1-(t.toCircle:ℂ)*values U i‖ <;>
      simp [E,e,Set.indicator,h]
  change (∫ t : UnitAddCircle, (tailRank (shift U t) e:ℝ))=_
  let F (i : Bits N) := (E i).indicator (fun _ => (1:ℝ))
  have hF i : Integrable (F i) volume := (integrable_const 1).indicator (hm i)
  have avg i : (∫ t, F i t)=1-x := by
    change (∫ t, (E i).indicator (fun _ => (1:ℝ)) t)=1-x
    rw [integral_indicator (hm i),setIntegral_const,smul_eq_mul,mul_one,hvol]
  calc _ = ∫ t, ∑ i, F i t := integral_congr_ae (Eventually.of_forall hc)
       _ = ∑ i, ∫ t, F i t := integral_finsetSum _ (fun i _ => hF i)
       _ = _ := by simp only [avg,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,
                              Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

private def absolute (i : Bits N ≃ Fin d) (z : UnitAddTorus (Fin d)) : unitary (Reg N) :=
  ⟨packet (z ∘ i),StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general _
    (fun _ => Circle.norm_coe _)⟩

/-- Minimum rank removed when fitting a specified unitary in the energy basis. -/
def discarded (i : Bits N ≃ Fin d) (C : unitary (Reg N)) (e : ℝ) (z : UnitAddTorus (Fin d)) : ℝ :=
  tailRank (C⁻¹*absolute i z) e

private theorem measurable_discarded (i : Bits N ≃ Fin d) (C : unitary (Reg N)) (e : ℝ) (he : 0≤e) :
    Measurable (discarded i C e) := by
  have h : Continuous (absolute i) := (packet_continuous.comp (continuous_pi fun j => continuous_apply (i j))).subtype_mk _
  exact (measurable_tail e he).comp ((continuous_const.mul h).measurable)

private theorem bound (i : Bits N ≃ Fin d) (C : unitary (Reg N)) (e : ℝ) (z : UnitAddTorus (Fin d)) :
    discarded i C e z∈Icc (0:ℝ) (2^N) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  have h := (univ.filter fun j => e<‖1-values (C⁻¹*absolute i z) j‖).card_le_univ
  simpa only [discarded,tailRank,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ)).mpr h

private theorem mean_discarded (i : Bits N ≃ Fin d) (C : unitary (Reg N)) {x : ℝ} (hx : x∈Ico (0:ℝ) 1) :
    (∫ z, discarded i C (zeroGateArcTolerance x) z)=(2:ℝ)^N*(1-x) := by
  let f := discarded i C (zeroGateArcTolerance x)
  let g (p : UnitAddTorus (Fin d) × UnitAddCircle) := p.1 + fun _ => p.2
  have hg : Continuous g := continuous_fst.add (continuous_pi fun _ => continuous_snd)
  have hmeas := (measurable_discarded i C _ (tolerance_nonneg hx)).comp hg.measurable
  have hi : Integrable (fun p => f (g p)) (volume.prod volume) := Integrable.of_mem_Icc 0 ((2:ℝ)^N)
    hmeas.aemeasurable (Eventually.of_forall fun p => bound i C _ (g p))
  have he (z : UnitAddTorus (Fin d)) (t : UnitAddCircle) : C⁻¹*absolute i (g (z,t))=shift (C⁻¹*absolute i z) t := by
    apply Subtype.ext
    change star C.val*diagonal (fun j => ((z (i j)+t).toCircle:ℂ))=
      (t.toCircle:ℂ) • (star C.val*diagonal (fun j => ((z (i j)).toCircle:ℂ)))
    rw [←Matrix.mul_smul,←Matrix.diagonal_smul]
    congr 2
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,AddCircle.toCircle_add,Circle.coe_mul,mul_comm]
  have hmean (z : UnitAddTorus (Fin d)) : (∫ t, f (g (z,t)))=(2:ℝ)^N*(1-x) := by
    change (∫ t, (tailRank (C⁻¹*absolute i (g (z,t))) _:ℝ))=_
    simp only [he,circle_mean _ hx]
  have ht (t : UnitAddCircle) : (∫ z, f (g (z,t)))=∫ z, f z :=
    integral_add_right_eq_self f (fun _ => t)
  have hh := integral_integral_swap (f:=fun z t => f (g (z,t))) hi
  simpa only [hmean,ht,integral_const,probReal_univ,one_smul] using hh.symm

private theorem single_change (i : Bits N ≃ Fin d) (C : unitary (Reg N)) {e : ℝ} (he : 0≤e)
    (j : Fin d) (z w : UnitAddTorus (Fin d)) (h : ∀ k, k≠j → z k=w k) :
    discarded i C e z-discarded i C e w≤1 := by
  classical
  have hr : ((absolute i z).val-(absolute i w).val).rank≤1 := by
    change (Matrix.diagonal (fun k : Bits N => ((z (i k)).toCircle:ℂ))-
      Matrix.diagonal (fun k : Bits N => ((w (i k)).toCircle:ℂ))).rank≤1
    rw [diagonal_sub,rank_diagonal,Fintype.card_subtype]
    apply (card_le_card (t:={i.symm j}) _).trans_eq (card_singleton _)
    intro k hk
    by_contra hn
    have hd : i k≠j := fun heq => hn (mem_singleton.mpr (i.eq_symm_apply.mpr heq))
    exact (mem_filter.mp hk).2 (by simp only [h (i k) hd,sub_self])
  have H := (tail_le_add_rank C (absolute i w) (absolute i z) e he).trans (Nat.add_le_add_left hr _)
  apply sub_le_iff_le_add.mpr
  rw [add_comm (1:ℝ)]
  unfold discarded
  exact_mod_cast H

/-- For every fixed comparison unitary the rank has mean D(1−x) and
subgaussian variance proxy D/4. Each independent phase changes it by at most one. -/
theorem fixed_target_rank_moment (i : Bits N ≃ Fin d) (C : unitary (Reg N)) {x : ℝ} (hx : x∈Ico (0:ℝ) 1) :
    HasSubgaussianMGF (fun z => discarded i C (zeroGateArcTolerance x) z-(2:ℝ)^N*(1-x))
      (d*((1:NNReal)/2)^2) volume := by
  have h := PhaseFluctuations.product_moment (volume : Measure UnitAddCircle) 1 d
    (discarded i C (zeroGateArcTolerance x)) (measurable_discarded i C _ (tolerance_nonneg hx))
    (bound i C _) (fun j z w => single_change i C (tolerance_nonneg hx) j z w)
  change HasSubgaussianMGF (fun z => discarded i C (zeroGateArcTolerance x) z -
    ∫ y, discarded i C (zeroGateArcTolerance x) y) (d*((1:NNReal)/2)^2) volume at h
  rwa [mean_discarded i C hx] at h

#print axioms circle_mean
#print axioms fixed_target_rank_moment
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.PhysicalTimes.PlateauRanks
