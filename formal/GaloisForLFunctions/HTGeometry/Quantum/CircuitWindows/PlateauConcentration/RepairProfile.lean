import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.DimensionBounds.HaarMoment
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.Sharpness
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitCellAverage
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ResonantDraws.FirstPassageSelection.PhaseWeights.Fluctuations.MaximumClearance
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.CriticalClearance

/-! # Near-maximum occupation after exact repairs of exceptional eigenphases -/

open Matrix Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration
open PhaseFluctuations AccuracyScales.TenthPlateau AccuracyScales.MaximumIntervals SharpOccupation
open private replace_coordinate_linear from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.DimensionBounds.HaarMoment
open private chord_upper from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.Sharpness
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Tor (d : ℕ) := Fin d → UnitAddCircle
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Probability that at most r of d independent coordinates miss an interval of length x. -/
def repairProbability (d r : ℕ) (x : ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card ≤ r),
    (1-x)^S.card * x^(d-S.card)


/-- Grouping mismatch patterns by cardinality gives the usual binomial CDF. -/
theorem repairProbability_eq_binomial (d r : ℕ) (x : ℝ) :
    repairProbability d r x =
      ∑ j ∈ Finset.range (r+1), (d.choose j:ℝ)*(1-x)^j*x^(d-j) := by
  classical
  let f (S : Finset (Fin d)) := (1-x)^S.card*x^(d-S.card)
  have h := Finset.sum_fiberwise_eq_sum_filter
    (Finset.univ : Finset (Finset (Fin d))) (Finset.range (r+1)) Finset.card f
  simp only [Finset.mem_range,Nat.lt_succ_iff] at h
  change (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card≤r), f S)=_
  rw [←h]
  apply Finset.sum_congr rfl
  intro j _
  let F := (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card=j)
  have hF : F = Finset.univ.powersetCard j := by
    ext S
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard,
      Finset.subset_univ]
  change (∑ S ∈ F, f S)=_
  calc _ = ∑ _S ∈ F, (1-x)^j*x^(d-j) := by
         exact Finset.sum_congr rfl (fun S hS => by simp only [f,(Finset.mem_filter.mp hS).2])
       _ = _ := by
         rw [Finset.sum_const,nsmul_eq_mul,hF,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
         ring

private def arc (z : UnitAddCircle) (x : ℝ) :=
  (fun u : UnitAddCircle => u+(((x/2:ℝ):UnitAddCircle)-z)) ⁻¹' forwardUnitArc x

private theorem measurable_arc (z : UnitAddCircle) (x : ℝ) : MeasurableSet (arc z x) :=
  (isClosed_forwardUnitArc _).measurableSet.preimage (measurable_id.add_const _)

private theorem arc_mass (z : UnitAddCircle) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    volume.real (arc z x) = x := by
  have h := (measurePreserving_add_right volume (((x/2:ℝ):UnitAddCircle)-z)).measure_preimage
    (isClosed_forwardUnitArc x).measurableSet.nullMeasurableSet
  rw [measureReal_def,arc,h,volume_forwardUnitArc_full ⟨x,hx⟩,ENNReal.toReal_ofReal hx.1]

private theorem chord {z y : UnitAddCircle} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ arc z x) : ‖fourier 1 z - fourier 1 y‖ ≤ zeroGateArcTolerance x := by
  obtain ⟨t,ht,he⟩ := hy
  change (t:UnitAddCircle)=y+(((x/2:ℝ):UnitAddCircle)-z) at he
  have hrew : y=z+((t-x/2:ℝ):UnitAddCircle) := by rw [AddCircle.coe_sub,he]; abel
  rw [hrew,fourier_one,fourier_one]
  exact chord_upper _ hx (abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩)

private def cell {d : ℕ} (z : Tor d) (x : ℝ) (S : Finset (Fin d)) : Set (Tor d) :=
  univ.pi fun j => if j∈S then (arc (z j) x)ᶜ else arc (z j) x

private theorem cell_mass {d : ℕ} (z : Tor d) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (S : Finset (Fin d)) :
    volume.real (cell z x S)=(1-x)^S.card*x^(d-S.card) := by
  classical
  rw [measureReal_def,cell,volume_pi_pi,ENNReal.toReal_prod]
  have h (j : Fin d) :
      (volume (if j∈S then (arc (z j) x)ᶜ else arc (z j) x)).toReal =
        if j∈S then 1-x else x := by
    by_cases hj : j∈S
    · simp only [if_pos hj,←measureReal_def,measureReal_compl (measurable_arc ..),probReal_univ,arc_mass _ hx]
    · simp only [if_neg hj,←measureReal_def,arc_mass _ hx]
  simp_rw [h]
  rw [Finset.prod_ite]
  simp [Finset.filter_not,Finset.card_sdiff_of_subset (Finset.subset_univ S)]

private theorem cells_lower {d : ℕ} (z : Tor d) {x : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (r : ℕ) (B : Set (Tor d)) (hB : ∀ S : Finset (Fin d), S.card≤r → cell z x S ⊆ B) :
    repairProbability d r x ≤ volume.real B := by
  classical
  let F := Finset.univ.filter fun S : Finset (Fin d) => S.card≤r
  have hm (S : Finset (Fin d)) : MeasurableSet (cell z x S) := by
    apply MeasurableSet.univ_pi
    intro j
    split <;> first | exact (measurable_arc ..).compl | exact measurable_arc ..
  have hd : PairwiseDisjoint (↑F) (cell z x) := by
    intro S _ Q _ hne
    apply Set.disjoint_left.mpr
    intro y hS hQ
    apply hne
    ext j
    have hs := hS j (mem_univ _)
    have hq := hQ j (mem_univ _)
    by_cases hj : j∈S <;> by_cases hj' : j∈Q <;> simp [hj,hj'] at hs hq ⊢ <;> tauto
  have hU := measureReal_biUnion_finset (μ:=volume) hd (fun S _ => hm S)
  simp_rw [cell_mass z hx] at hU
  apply hU.ge.trans
  exact measureReal_mono (iUnion₂_subset fun S hS => hB S (Finset.mem_filter.mp hS).2) (measure_ne_top _ _)

private theorem repair {K d s : ℕ} (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitaryGroup (Bits K) ℂ)
    {ε : ℝ} (S : Finset (Fin d)) (a b : Tor d) (heq : ∀ j, j∉S → a j=b j)
    (h : HasProjectiveCircuitApproximation K ε s (projectiveSpectralMatrix e V a)) :
    HasProjectiveCircuitApproximation K ε (S.card*(35*2^K)+s) (projectiveSpectralMatrix e V b) := by
  induction S using Finset.induction_on generalizing b with
  | empty =>
    have he : a=b := funext fun j => heq j (Finset.notMem_empty _)
    simpa only [he,Finset.card_empty,Nat.zero_mul,Nat.zero_add] using h
  | @insert i S hi ih =>
    let c := Function.update b i (a i)
    have he j (hj : j∉S) : a j = c j := by
      by_cases hij : j=i
      · subst j; simp [c]
      · rw [show c j=b j from Function.update_of_ne hij ..]
        exact heq j (fun h => (Finset.mem_insert.mp h).elim hij hj)
    have hc := replace_coordinate_linear hK e V i (fun j hj => (Function.update_of_ne hj (a i) b).symm) (ih c he)
    rw [Finset.card_insert_of_notMem hi,Nat.add_mul,Nat.one_mul]
    convert hc using 1
    omega

private theorem spectral_chord {K d : ℕ} (e : Bits K ≃ Fin (d+1)) (V : unitaryGroup (Bits K) ℂ)
    (a b : Tor d) {η : ℝ} (hη : 0≤η) (h : ∀ j, ‖fourier 1 (a j)-fourier 1 (b j)‖≤η) :
    ‖projectiveSpectralMatrix e V a-projectiveSpectralMatrix e V b‖≤η := by
  unfold projectiveSpectralMatrix
  rw [←sub_mul,←mul_sub,show (V⁻¹).val=star V.val from rfl,l2_opNorm_unitary_conj_eq V.2,
    Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hη).mpr
  intro i
  change ‖fourier 1 (RHTower.zeroAnchoredPhase d a (e i))-fourier 1 (RHTower.zeroAnchoredPhase d b (e i))‖≤η
  refine Fin.cases ?_ (fun j => h j) (e i)
  change ‖fourier 1 (0:UnitAddCircle)-fourier 1 (0:UnitAddCircle)‖≤η
  simpa only [sub_self,norm_zero] using hη

/-- An uncovered phase at the expanded tolerance forces a binomial portion
of the torus above the original gate budget. Each missing coordinate
costs one exact eigenline rotation in the physical eigenbasis. -/
private theorem height_profile {K d : ℕ} (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitaryGroup (Bits K) ℂ)
    (s r b : ℕ) (hb : r*(35*2^K)+s≤b) (ε x : ℝ) (hx : x∈Icc (0:ℝ) 1)
    (hh : ε+zeroGateArcTolerance x < torusCriticalHeight e V b) :
    repairProbability d r x ≤ 1-volume.real (projectiveContinuousCircuitCaptureTarget e V s ε) := by
  classical
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := exists_lt_of_lt_csSup
    (range_nonempty fun w => Metric.infDist (projectiveSpectralMatrix e V w) (phaseCircuitMatrixImageAtMost K b)) hh
  let A := projectiveContinuousCircuitCaptureTarget e V s ε
  have hA : volume.real Aᶜ = 1-volume.real A := by
    rw [measureReal_compl (isClosed_projectiveContinuousCircuitCaptureTarget ..).measurableSet,probReal_univ]
  rw [←hA]
  apply cells_lower z hx
  intro S hS y hy hfit
  let w (j : Fin d) := if j∈S then z j else y j
  have hf := (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hfit
  have hrep := repair hK e V S y w (fun j hj => (if_neg hj).symm) hf
  obtain ⟨c,hc,C,hC,he⟩ := hrep
  have hη : 0≤zeroGateArcTolerance x := by
    unfold zeroGateArcTolerance
    apply mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (mul_nonneg Real.pi_pos.le hx.1) (by norm_num)) _)
    linarith only [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le,Real.pi_pos]
  have hclose := spectral_chord e V z w hη (fun j => by
    by_cases hj : j∈S
    · simpa only [w,if_pos hj,sub_self,norm_zero] using hη
    · have hyj := hy j (mem_univ _)
      rw [show w j=y j from if_neg hj]
      exact chord hx (by simpa only [if_neg hj] using hyj))
  apply hz.not_ge
  apply (hasProjectiveCircuitApproximation_iff_infDist ..).mp
  refine ⟨c,hc,C,hC.trans ((Nat.add_le_add_right (Nat.mul_le_mul_right _ hS) _).trans hb),?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (projectiveSpectralMatrix e V w) _).trans
    ((add_le_add hclose he).trans_eq (add_comm ..))

/-- Outside a fraction at most 1 minus the binomial lower bound, a whole
time window exceeds the discounted maximum at the prescribed error.
The witness fraction converges uniformly in the observation origin. -/
theorem gaussian_maximum_repair_profile :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      ∀ ε > (0:ℝ), ∃ m, IsRecurrentOrbitCircuitMaximumAt H ε m ∧
        ∀ s r : ℕ, r*(35*2^K)+s < m →
          let η := min 1 ((criticalHeight H (m-1)-ε)/3)
          0 < η ∧ ∃ p : ℝ,
            (∀ a : ℝ → ℝ, Tendsto (fun T => visitFraction H s (ε+η) (a T) (a T+T)) atTop (𝓝 p)) ∧
            repairProbability (2^K-1) r (physicalArc η) ≤ 1-p ∧
            ∀ t, t∉visitSet H s (ε+η) → ∀ u, circuitHamiltonianSpectralWidth H*|u-t|≤2*η →
              u∉visitSet H s ε := by
  filter_upwards [PhaseBoundary.gaussian_uniform_affordable_fraction,gaussian_path_all_prefixes_maximally_projective]
    with ω hocc hspec k
  intro K u H ε hε
  have hK : 2≤K := by dsimp [K]; omega
  let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  obtain ⟨m,hm⟩ := twoLocal_exists_recurrent_maximum_at hK H (hasPauliWeightAtMost_pathHamiltonian u _) ε hε
  refine ⟨m,hm,?_⟩
  intro s r hr η
  have hclear := PrescribedTimes.ResonantDraws.FirstPassageSelection.predecessor_clearance hm (by omega)
  have hη : 0<η := lt_min zero_lt_one (div_pos (sub_pos.mpr hclear) (by norm_num))
  have hηsmall : η<Real.sqrt 2 := (min_le_left ..).trans_lt (by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2])
  obtain ⟨hx,he⟩ := physicalArc_spec hη hηsmall
  refine ⟨hη,_,fun a => hocc k s (ε+η) a,?_,?_⟩
  · apply height_profile hK e V s r (m-1) (by omega) (ε+η) (physicalArc η) ⟨hx.1.le,by linarith only [hx.2]⟩
    rw [he,←criticalHeight_eq_torusCriticalHeight e H (maximallyProjectiveEnergy_equiv e.symm (hspec k))]
    have hηle : η≤(criticalHeight H (m-1)-ε)/3 := min_le_right ..
    linarith only [hηle,hclear]
  · intro t ht v hv hfit
    apply ht
    apply (hasProjectiveCircuitApproximation_iff_infDist ..).mpr
    have hc : orbitCircuitDistance H s v≤ε := (hasProjectiveCircuitApproximation_iff_infDist ..).mp hfit
    obtain ⟨L,hL,hlip⟩ := orbitCircuitDistance_lipschitz_spectralWidth H s
    have hdiff := hlip.dist_le_mul v t
    rw [Real.dist_eq,Real.dist_eq,hL] at hdiff
    change orbitCircuitDistance H s t ≤ ε+η
    linarith only [(abs_le.mp hdiff).1,hc,hv]

#print axioms gaussian_maximum_repair_profile
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration
