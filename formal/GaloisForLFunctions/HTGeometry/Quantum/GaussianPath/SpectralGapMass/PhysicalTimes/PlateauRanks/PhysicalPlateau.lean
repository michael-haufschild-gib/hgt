import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.PhysicalTimes.PlateauRanks.HaarRank
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.CircuitCover
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.GaussianPlateau

/-! # Sharp discarded rank on the physical complexity plateau -/
open Matrix Set MeasureTheory Filter Finset Real ProbabilityTheory
open scoped Matrix.Norms.L2Operator Topology ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.PhysicalTimes.PlateauRanks
open Bulk.SparseProbes.RankWindows SharpOccupation
open private tolerance_nonneg absolute single_change from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.PhysicalTimes.PlateauRanks.HaarRank
open private gridPhase phase_near phase_unitary from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.CircuitCover
open private shiftedLaw shifted_haar shifted_fraction from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.UniformWindows
noncomputable section
private abbrev Bits (K : ℕ) := Fin K→Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- The first energy phase is fixed to one on the projective torus. -/
def anchored {K d : ℕ} (i : Bits K ≃ Fin (d+1)) (z : UnitAddTorus (Fin d)) : unitary (Reg K) :=
  absolute i (Fin.cons 0 z)

private theorem anchored_continuous {K d : ℕ} (i : Bits K ≃ Fin (d+1)) : Continuous (anchored i) := by
  have h : Continuous (fun z : UnitAddTorus (Fin d) =>
      Fin.cons (α:=fun _ : Fin (d+1) => UnitAddCircle) 0 z) := by
    apply continuous_pi
    intro j
    induction j using Fin.cases with
    | zero => exact continuous_const
    | succ k => exact continuous_apply k
  exact ((SharpOccupation.UnitaryBalls.packet_continuous.comp
    (continuous_pi fun j => (continuous_apply (i j)).comp h))).subtype_mk _

/-- An anchored hit costs at most one further exceptional line after the
missing phase is randomized. This gives the full-dimensional Gaussian tail. -/
theorem anchored_rank_tail {K d : ℕ} (i : Bits K ≃ Fin (d+1)) (C : unitary (Reg K)) {x : ℝ}
    (hx : x∈Ico (0:ℝ) 1) (r : ℕ) {u : ℝ} (hu : 0≤u)
    (hr : (r:ℝ)+1+u≤(2:ℝ)^K*(1-x)) :
    volume.real {z : UnitAddTorus (Fin d) | tailRank (C⁻¹*anchored i z) (zeroGateArcTolerance x)≤r} ≤
      exp (-u^2/(2*((d+1:ℕ):ℝ)*((1:ℝ)/2)^2)) := by
  let f := discarded i C (zeroGateArcTolerance x)
  let A := {z : UnitAddTorus (Fin d) | tailRank (C⁻¹*anchored i z) (zeroGateArcTolerance x)≤r}
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => UnitAddCircle) 0
  have hp : MeasurePreserving E volume (volume.prod volume) := measurePreserving_piFinSuccAbove _ _
  have ha : MeasurableSet A := ((closed_tail_le _ (tolerance_nonneg hx) _).preimage
    (continuous_const.mul (anchored_continuous i))).measurableSet
  have hsub : E ⁻¹' (Set.univ ×ˢ A) ⊆ {z | u ≤ -(f z-(2:ℝ)^K*(1-x))} := by
    intro z hz
    let w := (E z).2
    have hE : z=Fin.cons ((E z).1) w := by
      calc z = E.symm (E z) := (E.symm_apply_apply z).symm
           _ = Fin.cons ((E z).1) w := by
             simp [w,E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
    have hA : f (Fin.cons 0 w)≤(r:ℝ) := Nat.cast_le.mpr hz.2
    have hch := single_change i C (tolerance_nonneg hx) 0 z (Fin.cons 0 w) (fun j =>
      Fin.cases (fun h => (h rfl).elim) (fun k _ => congrFun hE k.succ) j)
    change f z-f (Fin.cons 0 w)≤1 at hch
    change u ≤ -(f z-(2:ℝ)^K*(1-x))
    linarith only [hr,hA,hch]
  have hm := hp.measureReal_preimage (MeasurableSet.univ.prod ha).nullMeasurableSet
  have hprod : (volume.prod volume).real ((Set.univ : Set UnitAddCircle) ×ˢ A)=volume.real A := by
    simp only [measureReal_def,Measure.prod_prod,measure_univ,one_mul]
  rw [hprod] at hm
  change volume.real A≤_
  rw [←hm]
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  have h := (fixed_target_rank_moment i C hx).neg.measure_ge_le hu
  simpa only [f,Pi.neg_apply,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_natCast,
    NNReal.coe_ofNat,NNReal.coe_one,mul_assoc] using h

/-- Rank fits to a phased circuit, with either the circuit or the correction
free to depend on the observed matrix. -/
def rankFit {K : ℕ} (X : Reg K) (s r : ℕ) (e : ℝ) :=
  ∃ C : TwoQubitCircuit K, C.gateCount ≤ s ∧ ∃ z : ℂ, ‖z‖=1 ∧
    ∃ R : Reg K, R.rank≤r ∧ ‖X-z • C.eval.val-R‖≤e

private theorem anchored_matrix {K d : ℕ} (i : Bits K ≃ Fin (d+1)) (V : unitary (Reg K))
    (z : UnitAddTorus (Fin d)) :
    projectiveSpectralMatrix i V z=V.val*(anchored i z).val*star V.val := by
  have hphase (j : Fin (d+1)) : fourier 1 (RHTower.zeroAnchoredPhase d z j) =
      ((Fin.cons (α:=fun _ : Fin (d+1) => UnitAddCircle) 0 z j).toCircle:ℂ) := by
    simp only [fourier_apply,one_zsmul]
    rfl
  unfold projectiveSpectralMatrix
  simp only [hphase]
  rfl

/-- A single closed subset of the projective torus contains every fitting
date. The exponential rank tail pays for the circuit and global phase nets. -/
theorem mesh_cover {K d : ℕ} (i : Bits K ≃ Fin (d+1)) (V : unitary (Reg K))
    (s r m : ℕ) (hm : 0 < m) (hs : s≤2^K) {e δ x u : ℝ} (hδ : 0<δ)
    (hx : x∈Ico (0:ℝ) 1) (he : e+δ+2*π/m≤zeroGateArcTolerance x) (hu : 0≤u)
    (hr : (r:ℝ)+1+u≤(2:ℝ)^K*(1-x)) :
    ∃ A : Set (UnitAddTorus (Fin d)), IsClosed A ∧
      (∀ z, rankFit (projectiveSpectralMatrix i V z) s r e → z∈A) ∧
      volume.real A ≤ m*exp ((36+128/δ)*((K:ℝ)+1)*((s:ℝ)+1))*
        exp (-u^2/(2*((d+1:ℕ):ℝ)*((1:ℝ)/2)^2)) := by
  classical
  obtain ⟨F,hF,hsize⟩ := exists_budget_net K s δ hδ
  let P := Fin m × ↥F
  let W (p : P) : unitary (Reg K) := V⁻¹*⟨_,phase_unitary p.2.val (gridPhase p.1) (Complex.norm_exp_ofReal_mul_I _)⟩*V
  let B (p : P) := {z | tailRank ((W p)⁻¹*anchored i z) (zeroGateArcTolerance x)≤r}
  refine ⟨⋃ p, B p,isClosed_iUnion_of_finite (fun p => (closed_tail_le _ (tolerance_nonneg hx) r).preimage
    (continuous_const.mul (anchored_continuous i))),?_,?_⟩
  · rintro z ⟨C,hC,b,hb,R,hR,hfit⟩
    obtain ⟨L,hL,hclose⟩ := hF C hC
    obtain ⟨j,hj⟩ := phase_near hm b hb
    let p : P := (j,⟨L,hL⟩)
    have hnear : ‖b • C.eval.val-gridPhase j • L.val‖≤δ+2*π/m := by
      apply (norm_sub_le_norm_sub_add_norm_sub _ (b • L.val) _).trans
      rw [←smul_sub,←sub_smul,norm_smul,norm_smul,hb,one_mul,CStarRing.norm_of_mem_unitary L.2,mul_one]
      exact add_le_add hclose hj
    let Y := projectiveSpectralMatrix i V z
    have hnext : ‖Y-gridPhase j • L.val-R‖≤zeroGateArcTolerance x := by
      rw [show Y-gridPhase j • L.val-R=(Y-b • C.eval.val-R)+(b • C.eval.val-gridPhase j • L.val) by abel]
      exact (norm_add_le ..).trans ((add_le_add hfit hnear).trans (by linarith only [he]))
    refine mem_iUnion.mpr ⟨p,(physical_rank_iff (anchored i z) (W p) (tolerance_nonneg hx) r).mp ?_⟩
    let Q := star V.val*R*V.val
    refine ⟨Q,((rank_mul_le_left ..).trans (rank_mul_le_right ..)).trans hR,?_⟩
    have hW : V.val*(W p).val*star V.val=gridPhase j • L.val := by
      change V.val*((star V.val*(gridPhase j • L.val))*V.val)*star V.val=_
      simp only [mul_assoc,←mul_assoc V.val (star V.val),V.2.2,one_mul,mul_one]
    have hQ : V.val*Q*star V.val=R := by
      simp only [Q,mul_assoc,←mul_assoc V.val (star V.val),V.2.2,one_mul,mul_one]
    rw [←l2_opNorm_unitary_conj_eq V.2,mul_sub,mul_sub,sub_mul,sub_mul,hW,hQ,←anchored_matrix]
    exact hnext
  · apply (measureReal_iUnion_fintype_le B).trans
    have hh := sum_le_sum (s:=univ) (fun p (_ : p∈(univ:Finset P)) => anchored_rank_tail i (W p) hx r hu hr)
    apply hh.trans
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul,Nat.cast_mul,P]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hsize.trans (net_envelope_le_exp K s δ hδ hs)) (Nat.cast_nonneg _)) (exp_pos _).le

private theorem remove_scalar {K s r : ℕ} {X : Reg K} {q : ℂ} (hq : ‖q‖=1) {e : ℝ}
    (h : rankFit (q • X) s r e) : rankFit X s r e := by
  obtain ⟨C,hC,z,hz,R,hr,hfit⟩ := h
  have hn : q≠0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  refine ⟨C,hC,q⁻¹*z,by rw [norm_mul,norm_inv,hq,hz,inv_one,one_mul],q⁻¹ • R,
    (rank_smul_le _ _).trans hr,?_⟩

  have hid : q⁻¹ • (q • X-z • C.eval.val-R)=X-(q⁻¹*z) • C.eval.val-q⁻¹ • R := by
    rw [smul_sub,smul_sub,smul_smul,inv_mul_cancel₀ hn,one_smul,smul_smul]
  rwa [←hid,norm_smul,norm_inv,hq,inv_one,one_mul]

/-- Observed fraction of time admitting a phased circuit and rank correction. -/
def rankFraction {K : ℕ} (H : selfAdjoint (Reg K)) (s r : ℕ) (e v T : ℝ) :=
  volume.real ({t | rankFit (unitaryEvolution H.val t) s r e} ∩ Icc v (v+T))/T

theorem clock_upper {K d s r : ℕ} (i : Bits K≃Fin (d+1)) (H : selfAdjoint (Reg K))
    (hi : MaximallyProjectiveEnergy (fun j => H.2.isHermitian.eigenvalues (i.symm j)))
    (e : ℝ) (o : ℝ→ℝ) {A : Set (UnitAddTorus (Fin d))} (hA : IsClosed A)
    (hsub : ∀ z, rankFit (projectiveSpectralMatrix i (hermitianEigenbasisUnitary H.2.isHermitian) z) s r e → z∈A)
    {b : ℝ} (hb : volume.real A<b) : ∀ᶠ T : ℝ in atTop, rankFraction H s r e (o T) T<b := by
  let E := fun j => H.2.isHermitian.eigenvalues (i.symm j)
  let f := RHTower.zeroProjectiveFrequency E
  have hfit : {t | rankFit (unitaryEvolution H.val t) s r e} ⊆ finiteClockPhasePoint f ⁻¹' A := by
    intro t ht
    change rankFit (unitaryEvolution H.val t) s r e at ht
    rw [unitaryEvolution_eq_anchorPhase_smul_projectiveSpectralMatrix i H.2.isHermitian] at ht
    exact hsub _ (remove_scalar (by simp [Complex.norm_exp]) ht)
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (shifted_haar f (RHTower.maximallyProjectiveEnergy_zeroProjectiveFrequency_independent E hi) o) hA
  rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume] at hl
  have he : volume A<ENNReal.ofReal b := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top volume A)).mpr hb
  filter_upwards [eventually_lt_of_limsup_lt (hl.trans_lt he),eventually_gt_atTop (0:ℝ)] with T hT ht
  change (shiftedLaw f (o T) T : Measure _) A<ENNReal.ofReal b at hT
  have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hT
  rw [ENNReal.toReal_ofReal (measureReal_nonneg.trans hb.le)] at hh

  change (shiftedLaw f (o T) T : Measure _).real A<b at hh
  rw [shiftedLaw,Measure.real,ProbabilityMeasure.toMeasure_map,Measure.map_apply
    (show Continuous (fun t : ℝ => finiteClockPhasePoint f (o T+t)) from
      (finiteClockPhasePoint_continuous f).comp (continuous_const.add continuous_id)).measurable hA.measurableSet] at hh
  have hfrac := shifted_fraction _ (hA.measurableSet.preimage (finiteClockPhasePoint_continuous f).measurable) (o T) T ht
  change ((windowProbabilityMeasure T : Measure ℝ).real ((fun t : ℝ => o T+t) ⁻¹' (finiteClockPhasePoint f ⁻¹' A)))<b at hh
  rw [hfrac] at hh
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_left _ hfit)
    (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)) ht.le) hh

/-- At every single date a scalar comparison attains the complementary
arc fraction, rounded down. This includes the most costly date on the orbit. -/
theorem scalar_rank_ceiling {K : ℕ} (U : unitary (Reg K)) {x : ℝ} (hx : x∈Ico (0:ℝ) 1) :
    rankFit U.val 0 ⌊(2:ℝ)^K*(1-x)⌋₊ (zeroGateArcTolerance x) := by
  let rot (t : UnitAddCircle) : unitary (Reg K) :=
    ⟨(t.toCircle:ℂ) • U.val,phase_unitary U _ (Circle.norm_coe _)⟩
  obtain ⟨t,ht⟩ := exists_le_integral (show Integrable
    (fun t : UnitAddCircle => (tailRank (rot t) (zeroGateArcTolerance x):ℝ)) volume by
      have he := tolerance_nonneg hx
      have hc : Continuous rot := ((continuous_subtype_val.comp AddCircle.continuous_toCircle).smul
        (continuous_const (y:=U.val))).subtype_mk _
      exact Integrable.of_mem_Icc 0 ((2:ℝ)^K) ((measurable_tail _ he).comp hc.measurable).aemeasurable
        (Eventually.of_forall fun t => ⟨Nat.cast_nonneg _,by
          have h := (Finset.univ.filter fun i => zeroGateArcTolerance x<
            ‖1-values (rot t) i‖).card_le_univ
          simpa only [Bulk.SparseProbes.RankWindows.tailRank,Fintype.card_fun,Fintype.card_bool,
            Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ)).mpr h⟩))
  have hmean : (∫ t, (tailRank (rot t) (zeroGateArcTolerance x):ℝ))=(2:ℝ)^K*(1-x) := circle_mean U hx
  rw [hmean] at ht
  let q : ℂ := t.toCircle
  have hq : ‖q‖=1 := Circle.norm_coe _
  have he := tolerance_nonneg hx
  obtain ⟨B,hr,hfit⟩ := (Bulk.SparseProbes.RankWindows.tailRank_exact _ he _).mpr (Nat.le_floor ht)
  let R := (-q⁻¹) • B
  refine ⟨TwoQubitCircuit.one K,le_rfl,q⁻¹,by rw [norm_inv,hq,inv_one],R,(rank_smul_le _ _).trans hr,?_⟩
  have hn : q≠0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  change ‖1-q • U.val-B‖≤_ at hfit
  rw [TwoQubitCircuit.one_eval,OneMemClass.coe_one]
  have hid : U.val-q⁻¹ • 1-R= (-q⁻¹) • (1-q • U.val-B) := by
    simp only [R,smul_sub,smul_smul,neg_mul,inv_mul_cancel₀ hn,neg_smul,one_smul]
    abel
  rwa [hid,norm_smul,norm_neg,norm_inv,hq,inv_one,one_mul]

/-- At budgets up to a positive multiple of D/(K+1), beating the scalar
rank fraction by any fixed margin occupies exponentially little physical time. -/
theorem gaussian_plateau_rank_floor {x α : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (ha : 0≤α) (hα : α<1-x) :
    ∃ g>(0:ℝ), ∃ b∈Ioo (0:ℝ) 1, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Reg K) := ⟨_,isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω (k+1))⟩
      ∀ s r : ℕ, ((K:ℝ)+1)*s≤g*(2:ℝ)^K → (r:ℝ)≤α*(2:ℝ)^K →
        ∀ o : ℝ→ℝ, ∀ᶠ T : ℝ in atTop, rankFraction H s r (zeroGateArcTolerance x) (o T) T<b^(2^K:ℕ) := by
  obtain ⟨y,hxy,hyα⟩ := exists_between (by linarith only [hα] : x<1-α)
  have hy : y∈Ioo (0:ℝ) 1 := ⟨hx.1.trans hxy,by linarith only [hyα,ha]⟩
  let δ := (zeroGateArcTolerance y-zeroGateArcTolerance x)/2
  have hδ : 0<δ := half_pos (sub_pos.mpr (strictMonoOn_zeroGateArcTolerance_full
    ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ hxy))
  obtain ⟨m,hm⟩ := exists_nat_gt (2*π/δ)
  have hm' := (div_lt_iff₀ hδ).mp hm
  have hm₀ : 0 < m := Nat.cast_pos.mp ((div_pos two_pi_pos hδ).trans hm)
  have hpay : zeroGateArcTolerance x+δ+2*π/m≤zeroGateArcTolerance y := by
    have hh := (div_le_iff₀ (Nat.cast_pos.mpr hm₀)).mpr (by simpa only [mul_comm δ] using hm'.le : 2*π≤δ*m)
    dsimp only [δ] at hh ⊢
    linarith only [hh]
  let c := (1-y-α)/2
  have hc : 0<c := by dsimp only [c]; linarith only [hyα]
  let q := exp (-2*c^2)
  have hq : q∈Ioo (0:ℝ) 1 := ⟨exp_pos _,exp_lt_one_iff.mpr (by nlinarith only [sq_pos_of_pos hc])⟩
  obtain ⟨b,hqb,hb⟩ := exists_between hq.2
  let C := 36+128/δ
  have hC : 0<C := by dsimp only [C]; positivity
  obtain ⟨g,hg,hbudget⟩ := FreeDiagonal.RankCorrections.gate_entropy hC hq.1 hqb
  have hdim : Tendsto (fun k : ℕ => (2:ℝ)^(k+3)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp (tendsto_add_atTop_nat 3)
  refine ⟨g,hg,b,⟨hq.1.trans hqb,hb⟩,?_⟩
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hw
  filter_upwards [(tendsto_add_atTop_nat 3).eventually hbudget,hdim.eventually_ge_atTop (1/c),
    hdim.eventually_ge_atTop (m:ℝ)] with k hk hl hmD
  intro K H s r hs hr o
  let i := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  let D := (2:ℕ)^K
  have hD : 0<(D:ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos K)
  have hDr : (D:ℝ)=(2:ℝ)^K := by simp only [D,Nat.cast_pow,Nat.cast_ofNat]
  have hsize := hk s hs
  have h₁ : 1≤c*(D:ℝ) := by rw [hDr,mul_comm]; exact (div_le_iff₀ hc).mp hl
  have hprice : (r:ℝ)+1+c*(D:ℝ)≤(2:ℝ)^K*(1-y) := by
    rw [←hDr] at hr ⊢
    have hc' : α+2*c=1-y := by dsimp only [c]; ring
    nlinarith only [hr,h₁,congrArg (fun v : ℝ => v*(D:ℝ)) hc']
  obtain ⟨A,hA,hsub,hvol⟩ := mesh_cover i V s r m hm₀ ((Nat.le_add_right s _).trans hsize.1) hδ
    ⟨hy.1.le,hy.2⟩ hpay (mul_nonneg hc.le hD.le) hprice
  apply clock_upper i H (maximallyProjectiveEnergy_equiv i.symm (hw k)) _ o hA hsub
  have hd : D-1+1=D := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.two_pow_pos K).ne')
  have hex : exp (-(c*(D:ℝ))^2/(2*((D-1+1:ℕ):ℝ)*((1:ℝ)/2)^2))=q^D := by
    rw [hd]
    dsimp only [q]
    rw [←exp_nat_mul]
    congr 1
    field_simp [hD.ne']
  change volume.real A≤(m:ℝ)*exp (C*((K:ℝ)+1)*((s:ℝ)+1))*_ at hvol
  rw [hex] at hvol
  have hpow : q^D≤q^(D-1) := by
    calc q^D=q^(D-1)*q := by rw [←pow_succ,hd]
         _ ≤ q^(D-1) := mul_le_of_le_one_right (pow_nonneg hq.1.le _) hq.2.le
  apply hvol.trans_lt (lt_of_le_of_lt _ hsize.2)
  have hscale : exp (C*((K:ℝ)+1)*((s:ℝ)+1))≤exp (C*((K:ℝ)+1)*(((s+K^4:ℕ):ℝ)+1)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr (Nat.le_add_right s (K^4))) le_rfl)
      (mul_nonneg hC.le (by positivity)))
  calc _ = exp (C*((K:ℝ)+1)*((s:ℝ)+1))*((m:ℝ)*q^D) := by ring
       _ ≤ _ := mul_le_mul hscale (mul_le_mul hmD hpow (pow_nonneg hq.1.le _) (by positivity))
         (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1.le _)) (exp_pos _).le

#print axioms scalar_rank_ceiling
#print axioms gaussian_plateau_rank_floor
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.PhysicalTimes.PlateauRanks
