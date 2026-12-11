import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets.IntegralCentre
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCoordinates.GeneratorBounds
import GaloisForLFunctions.HTGeometry.GaussianProductBoxFloor

/-! # Coherent Gaussian laps at a fixed positive reciprocal detector floor -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open Set Real Matrix Filter Topology MeasureTheory ProbabilityTheory MvPolynomial PrescribedTimes
open scoped Classical Matrix.Norms.L2Operator

/-- A fixed detector floor is compatible with joint scalar approximation of order ε
on a physical set of mass at least a constant times ε^p. The same draws are affordable
all the way from the identity to the prescribed lap. -/
theorem coherent_physical_box (n : ℕ) :
    let K := n+2
    let p := Fintype.card (PrefixIndex n)
    let D := (2:ℕ)^K
    ∃ c>0, ∃ C>0, ∀ m : ℤ, ∀ ε : ℝ, 0 < ε → ε≤1 →
      (C*ε/(|(m:ℝ)|+1))^p ≤ pathPauliDisorderLaw.real
        {ω | let u := pathPauliDisorderShell ω n
          let H : selfAdjoint (SharpOccupation.Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian _⟩
          let t := 2*π*(D:ℝ)*(m:ℝ)
          c≤‖eval₂Hom GaussianInt.toComplex (fun i => (u (pathCoeffEquiv n i):ℂ)) (pathReciprocalDetector n)‖ ∧
            orbitCircuitDistance H 0 t≤ε ∧ ∀ s : ℝ, |s|≤|t| → orbitCircuitDistance H (n+1) s≤ε} := by
  intro K p D
  letI : Nonempty (PrefixIndex n) := ⟨(pathCoeffEquiv n).symm (.inl (0,0))⟩
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  obtain ⟨u₀,hu₀,hdet,hcheap,hlap⟩ := integral_centre n
  let θ := fun i => u₀ (pathCoeffEquiv n i)
  let F (x : PrefixIndex n→ℝ) := eval₂Hom GaussianInt.toComplex (fun i => (x i:ℂ)) (pathReciprocalDetector n)
  have hF : Continuous F := by
    have hc := (map GaussianInt.toComplex (pathReciprocalDetector n)).continuous_eval.comp
      (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
    simpa only [Function.comp_def,eval_map,F] using hc
  let c := ‖F θ‖/2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hdet)
  have hθ : θ∈{y | c < ‖F y‖} := by change c < ‖F θ‖; dsimp only [c]; linarith only [norm_pos_iff.mpr hdet]
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hF.norm).mem_nhds hθ)
  let v := min (r/2) 1
  have hv : 0 < v := lt_min (half_pos hr) zero_lt_one
  have hpr : (1:ℝ)≤p := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (PrefixIndex n))
  have hD : (1:ℝ)≤D := by exact_mod_cast (Nat.two_pow_pos K)
  let L := 2*π*D
  have hL : 1≤L := (by linarith only [pi_gt_three] : 1≤2*π).trans (le_mul_of_one_le_right two_pi_pos.le hD)
  let C := _root_.HTGeometry.gaussianFloorConstant*2*v/(L*p)
  have hC : 0 < C := div_pos (mul_pos (mul_pos _root_.HTGeometry.gaussianFloorConstant_pos two_pos) hv)
    (mul_pos (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hpr))
  refine ⟨c,hc,C,hC,?_⟩
  intro m ε hε hε'
  let T := L*(|(m:ℝ)|+1)
  have hT : 1≤T := hL.trans (le_mul_of_one_le_right (zero_le_one.trans hL) (by linarith only [abs_nonneg (m:ℝ)]))
  have hTp : 1≤T*p := hT.trans (le_mul_of_one_le_right (zero_le_one.trans hT) hpr)
  let δ := v*ε/(T*p)
  have hδ : 0 < δ := div_pos (mul_pos hv hε) (zero_lt_one.trans_le hTp)
  have hδv : δ≤v := (div_le_iff₀ (zero_lt_one.trans_le hTp)).mpr
    (mul_le_mul_of_nonneg_left (hε'.trans hTp) hv.le)
  have hδ₁ : δ≤1 := hδv.trans (min_le_right ..)
  let B := Set.univ.pi fun i => Icc (θ i-δ) (θ i+δ)
  let μ := Measure.pi fun _ : PrefixIndex n => gaussianReal 0 1
  let X := fun (ω : PathPauliDisorder) i => pathPauliDisorderShell ω n (pathCoeffEquiv n i)
  have hmp : MeasurePreserving X pathPauliDisorderLaw μ := gaussian_pauli_prefix_coordinates_law n
  have hmeas : MeasurableSet B := MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Icc
  have hmass := _root_.HTGeometry.measure_pi_box_ge θ (fun i => hu₀ _) δ hδ hδ₁
  have hreal := ENNReal.toReal_mono (measure_ne_top μ B) hmass
  rw [ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg _root_.HTGeometry.gaussianFloorConstant_pos.le (mul_nonneg zero_le_two hδ.le)) _)] at hreal
  have hconst : C*ε/(|(m:ℝ)|+1)=_root_.HTGeometry.gaussianFloorConstant*(2*δ) := by
    dsimp only [C,δ,T]; ring
  rw [hconst]
  conv_lhs => rw [show p=Fintype.card (ChainLabel K) from Fintype.card_fin _]
  apply (hreal.trans_eq (hmp.measureReal_preimage hmeas.nullMeasurableSet).symm).trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  let u := pathPauliDisorderShell ω n
  let H : selfAdjoint (SharpOccupation.Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian _⟩
  let t := L*(m:ℝ)
  have ht : |t|≤T := by rw [show |t|=L*|(m:ℝ)| by rw [show t=L*(m:ℝ) from rfl,abs_mul,abs_of_nonneg (zero_le_one.trans hL)]]; dsimp only [T]; linarith only [hL]
  have hbox (i) : |X ω i-θ i|≤δ := by
    have hh : X ω i∈Icc (θ i-δ) (θ i+δ) := hω i (Set.mem_univ i)
    exact abs_le.mpr ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  have hball' : X ω∈Metric.ball θ r := (dist_pi_lt_iff hr).mpr fun i => by
    rw [Real.dist_eq]; exact (hbox i).trans_lt (hδv.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr)))
  have hgen : ‖H.val-pathHamiltonian u₀‖≤(p:ℝ)*δ := by
    rw [←numberedGenerator_shell u₀,show H.val=numberedGenerator n (X ω) from (numberedGenerator_shell u).symm]
    exact numberedGenerator_box _ _ hbox
  have hprox (s : ℝ) (hs : |s|≤T) : ‖unitaryEvolution H.val s-unitaryEvolution (pathHamiltonian u₀) s‖≤ε := by
    apply ((norm_unitaryEvolution_sub_le _ _ H.2 (isSelfAdjoint_pathHamiltonian u₀) s).trans
      (mul_le_mul hs hgen (norm_nonneg _) (zero_le_one.trans hT))).trans
    calc T*((p:ℝ)*δ)=v*ε := by dsimp only [δ]; field_simp [(zero_lt_one.trans_le hT).ne',(zero_lt_one.trans_le hpr).ne']
         _ ≤ ε := mul_le_of_le_one_left hε.le (min_le_right ..)
  refine ⟨(hball hball').le,?_,fun s hs => ?_⟩
  · have hh := hprox t ht
    rw [show unitaryEvolution (pathHamiltonian u₀) t=1 from hlap m] at hh
    apply ((Metric.infDist_le_dist_of_mem (one_mem_phaseCircuitMatrixImageAtMost K 0)).trans ?_)
    simpa only [dist_eq_norm] using hh
  · obtain ⟨z,hz,C',hC',he⟩ := hcheap s
    apply (hasProjectiveCircuitApproximation_iff_infDist ..).mp
    refine ⟨z,hz,C',hC',?_⟩
    rw [←he]; exact hprox s (hs.trans ht)

#print axioms coherent_physical_box
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
