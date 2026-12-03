import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.PhysicalTimes.PlateauRanks.PhysicalPlateau
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.FullRange.FiniteWindows

/-! # Discarded rank on finite windows of the frozen orbit -/
open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.PhysicalTimes.PlateauRanks
open SharpOccupation
open private dimension_tendsto power_slack from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.FullRange.FiniteWindows
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K→Bool) (Fin K→Bool) ℂ

/-- The small enlargement of the tolerance makes corrected visits open,
regardless of the rank and size of the correction. -/
private def strictVisits {K : ℕ} (H : selfAdjoint (Reg K)) (s r : ℕ) (e : ℝ) : Set ℝ :=
  {t | ∃ C : TwoQubitCircuit K, C.gateCount ≤ s ∧ ∃ z : ℂ, ‖z‖=1 ∧
    ∃ R : Reg K, R.rank≤r ∧ ‖unitaryEvolution H.val t-z • C.eval.val-R‖<e}

private theorem strict_open {K : ℕ} (H : selfAdjoint (Reg K)) (s r : ℕ) (e : ℝ) :
    IsOpen (strictVisits H s r e) := by
  have hc : Continuous (unitaryEvolution H.val) :=
    continuous_unitaryEvolution.comp (continuous_const.prodMk continuous_id)
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨C,hC,z,hz,R,hR,ht⟩
  have ho : IsOpen {u : ℝ | ‖unitaryEvolution H.val u-z • C.eval.val-R‖<e} :=
    isOpen_lt ((hc.sub continuous_const).sub continuous_const).norm continuous_const
  exact Filter.mem_of_superset (ho.mem_nhds ht) fun u hu => ⟨C,hC,z,hz,R,hR,hu⟩

/-- A scalar near-return copies every corrected visit with the same
gates and rank. Only the scalar and the additive correction rotate. -/
private theorem translate_visit {K s r : ℕ} (H : selfAdjoint (Reg K)) {t τ e δ f : ℝ}
    (ht : t∈strictVisits H s r e) (hτ : τ∈visitSet H 0 δ) (hf : δ+e≤f) :
    rankFit (unitaryEvolution H.val (t+τ)) s r f := by
  obtain ⟨C,hC,b,hb,R,hR,hfit⟩ := ht
  obtain ⟨z,hz,L,hL,hper⟩ := hτ
  rw [zeroGateCircuit_eval L hL] at hper
  let U := unitaryEvolution H.val t
  have hm := unitaryEvolution_sub_mul H (t+τ) τ
  rw [add_sub_cancel_right] at hm
  have hd : ‖unitaryEvolution H.val (t+τ)-z • U‖≤δ := by
    rw [←hm,show z • U=U*(z • 1) by rw [Matrix.mul_smul,mul_one],←mul_sub,
      CStarRing.norm_mem_unitary_mul _ (unitaryEvolution_mem_unitary H.2 t)]
    exact hper
  refine ⟨C,hC,z*b,by rw [norm_mul,hz,hb,one_mul],z • R,(rank_smul_le _ _).trans hR,?_⟩
  have heq : unitaryEvolution H.val (t+τ)-(z*b) • C.eval.val-z • R =
      (unitaryEvolution H.val (t+τ)-z • U)+z • (U-b • C.eval.val-R) := by
    simp only [smul_sub,smul_smul]
    abel
  rw [heq]
  apply (norm_add_le ..).trans
  rw [norm_smul,hz,one_mul]
  exact (add_le_add hd hfit.le).trans hf

/-- For every rank fraction below the scalar ceiling, one deterministic
doubly exponential record length works at every origin, including the
original first crossing, with an exponentially small exceptional fraction. -/
theorem gaussian_finite_rank_floor :
    ∃ m : ℕ, ∀ x∈Ioo (0:ℝ) 1, ∀ α : ℝ, 0≤α → α<1-x →
      ∃ g>(0:ℝ), ∃ b∈Ioo (0:ℝ) 1, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
        let K := k+3
        let D : ℕ := 2^K
        let H : selfAdjoint (Reg K) := ⟨_,isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω (k+1))⟩
        ∀ s r : ℕ, ((K:ℝ)+1)*s≤g*(2:ℝ)^K → (r:ℝ)≤α*(2:ℝ)^K →
          ∀ a T : ℝ, 2*(2:ℝ)^(D^m)≤T → rankFraction H s r (zeroGateArcTolerance x) a T<b^D := by
  obtain ⟨m,hclock⟩ := SpectralJets.HighPrecision.gaussian_fine_scalar_windows
  refine ⟨m,?_⟩
  intro x hx α hα hgap
  obtain ⟨y,hxy,hyα⟩ := exists_between (by linarith only [hgap] : x<1-α)
  have hy : y∈Ioo (0:ℝ) 1 := ⟨hx.1.trans hxy,by linarith only [hyα,hα]⟩
  obtain ⟨g,hg,q,hq,hu⟩ := gaussian_plateau_rank_floor hy hα (by linarith only [hyα])
  obtain ⟨b,hqb,hb⟩ := exists_between hq.2
  refine ⟨g,hg,b,⟨hq.1.trans hqb,hb⟩,?_⟩
  let e := zeroGateArcTolerance x
  let f := zeroGateArcTolerance y
  have hef : e<f := strictMonoOn_zeroGateArcTolerance_full ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ hxy
  obtain ⟨u,heu,huf⟩ := exists_between hef
  have hδ : Tendsto (fun k : ℕ => (1/2:ℝ)^((2:ℕ)^(k+3))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp dimension_tendsto
  filter_upwards [hclock,hu] with ω hc hω
  filter_upwards [hc,hω,power_slack hq.1 hqb,hδ.eventually_lt_const (sub_pos.mpr huf)]
    with k hper hk hbase hδk
  intro K D H s r hs hr a T hT
  let G := (2:ℝ)^(D^m)
  have hG : 0<G := pow_pos (by norm_num) _
  change 2*G≤T at hT
  have hpos : 0<T := by linarith only [hT,hG]
  have hfit := hk s r hs hr (fun _ => 0)
  let B := {t | rankFit (unitaryEvolution H.val t) s r f}
  have hlong : ∀ᶠ L : ℝ in atTop, volume.real (B∩Icc 0 L)≤q^D*L := by
    filter_upwards [hfit,eventually_gt_atTop (0:ℝ)] with L hL hLp
    rw [rankFraction,zero_add] at hL
    exact (div_le_iff₀ hLp).mp hL.le
  have hmargin : 1/(2:ℝ)^D+u≤f := by
    rw [_root_.one_div_pow] at hδk
    change 1/(2:ℝ)^D<f-u at hδk
    linarith only [hδk]
  have hlen := occupation_from_periods (strictVisits H s r u) B (strict_open H s r u).measurableSet hG
    (fun v => by
      obtain ⟨τ,hτ,hw⟩ := hper v
      exact ⟨τ,hτ,fun t ht => translate_visit H ht hw hmargin⟩) hlong a T hpos.le
  have hsub : {t | rankFit (unitaryEvolution H.val t) s r e} ⊆ strictVisits H s r u := by
    rintro t ⟨C,hC,z,hz,R,hR,ht⟩
    exact ⟨C,hC,z,hz,R,hR,ht.trans_lt heu⟩
  change _/T<b^D
  apply (div_lt_iff₀ hpos).mpr
  change 2*q^D<b^D at hbase
  calc
    _ ≤ volume.real (strictVisits H s r u ∩ Icc a (a+T)) := measureReal_mono (inter_subset_inter_left _ hsub)
      (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
    _ ≤ q^D*(T+G) := hlen
    _ ≤ q^D*(T+T) := mul_le_mul_of_nonneg_left (add_le_add le_rfl (by linarith only [hT,hG])) (pow_pos hq.1 D).le
    _ = (2*q^D)*T := by ring
    _ < _ := mul_lt_mul_of_pos_right hbase hpos

/-- Starting dates followed by a corrected visit during the next L units
of physical time. -/
def forwardVisits {K : ℕ} (H : selfAdjoint (Reg K)) (s r : ℕ) (e L : ℝ) : Set ℝ :=
  {v | ∃ t∈Icc v (v+L), rankFit (unitaryEvolution H.val t) s r e}

/-- A hit at any date produces a hit at a mesh point with unchanged rank
and gate count. Translation preserves the length of each observed slice. -/
private theorem forward_grid {K s r : ℕ} (H : selfAdjoint (Reg K)) {e f h L a T p : ℝ}
    (hh : 0<h) (hstep : ‖H.val‖*h+e≤f) (hT : 0<T)
    (hocc : ∀ v, rankFraction H s r f v T≤p) :
    volume.real (forwardVisits H s r e L ∩ Icc a (a+T))/T ≤ (plateauGridCount L h:ℝ)*p := by
  let n := plateauGridCount L h
  let d (j : Fin n) := (j.val:ℝ)*h
  let B (j : Fin n) := {t | rankFit (unitaryEvolution H.val t) s r f} ∩ Icc (a+d j) (a+d j+T)
  let A (j : Fin n) := (fun v : ℝ => v+d j) ⁻¹' B j
  have hsub : forwardVisits H s r e L ∩ Icc a (a+T) ⊆ ⋃ j, A j := by
    rintro v ⟨⟨t,ht,C,hC,z,hz,R,hR,hfit⟩,hv⟩
    obtain ⟨j,hj⟩ := exists_plateauGrid_near hh v ht
    let w := v+d j
    have hnear : ‖unitaryEvolution H.val w-unitaryEvolution H.val t‖≤‖H.val‖*h := by
      apply (norm_unitaryEvolution_time_sub_le H.2 w t).trans
      rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hj (norm_nonneg _)
    apply mem_iUnion.mpr ⟨j,?_⟩
    change rankFit (unitaryEvolution H.val w) s r f ∧ w∈Icc (a+d j) (a+d j+T)
    refine ⟨⟨C,hC,z,hz,R,hR,?_⟩,add_le_add hv.1 le_rfl,?_⟩
    · have heq : unitaryEvolution H.val w-z • C.eval.val-R =
          (unitaryEvolution H.val w-unitaryEvolution H.val t)+(unitaryEvolution H.val t-z • C.eval.val-R) := by abel
      rw [heq]
      exact (norm_add_le ..).trans ((add_le_add hnear hfit).trans hstep)
    · dsimp only [w]
      linarith only [hv.2]
  have hA (j : Fin n) : volume.real (A j)≤p*T := by
    have heq : volume.real (A j)=volume.real (B j) := by
      unfold A
      simp only [measureReal_def,measure_preimage_add_right]
    rw [heq]
    exact (div_le_iff₀ hT).mp (hocc (a+d j))
  have hbox : (⋃ j, A j) ⊆ Icc a (a+T) := by
    intro v hv
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    have hw : v+d j∈Icc (a+d j) (a+d j+T) := hj.2
    exact ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
  apply (div_le_iff₀ hT).mpr
  calc
    _ ≤ volume.real (⋃ j, A j) := measureReal_mono hsub (measure_ne_top_of_subset hbox measure_Icc_lt_top.ne)
    _ ≤ ∑ j, volume.real (A j) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _j : Fin n, p*T := Finset.sum_le_sum fun j _ => hA j
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,n,mul_assoc]

/-- Below the sharp discarded-rank fraction, exponentially few origins
on any sufficiently long record encounter even one corrected visit in
the next h/q units, where q decays exponentially in Hilbert dimension. -/
theorem gaussian_forward_rank_wait :
    ∃ m : ℕ, ∀ x∈Ioo (0:ℝ) 1, ∀ α : ℝ, 0≤α → α<1-x →
      ∃ g>(0:ℝ), ∃ δ>(0:ℝ), ∃ b∈Ioo (0:ℝ) 1, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
        let K := k+3
        let D : ℕ := 2^K
        let H : selfAdjoint (Reg K) := ⟨_,isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω (k+1))⟩
        let h := δ/(1+‖H.val‖)
        let q := Real.sqrt (b^D)
        ∀ s r : ℕ, ((K:ℝ)+1)*s≤g*(2:ℝ)^K → (r:ℝ)≤α*(2:ℝ)^K →
          ∀ a T : ℝ, 2*(2:ℝ)^(D^m)≤T →
            volume.real (forwardVisits H s r (zeroGateArcTolerance x) (h/q) ∩ Icc a (a+T))/T≤3*q := by
  obtain ⟨m,hm⟩ := gaussian_finite_rank_floor
  refine ⟨m,?_⟩
  intro x hx α ha hα
  obtain ⟨y,hxy,hyα⟩ := exists_between (by linarith only [hα] : x<1-α)
  have hy : y∈Ioo (0:ℝ) 1 := ⟨hx.1.trans hxy,by linarith only [hyα,ha]⟩
  let δ := zeroGateArcTolerance y-zeroGateArcTolerance x
  have hδ : 0<δ := sub_pos.mpr (strictMonoOn_zeroGateArcTolerance_full
    ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ hxy)
  obtain ⟨g,hg,b,hb,hw⟩ := hm y hy α ha (by linarith only [hyα])
  refine ⟨g,hg,δ,hδ,b,hb,?_⟩
  filter_upwards [hw] with ω hω
  filter_upwards [hω] with k hk
  intro K D H h q s r hs hr a T hT
  have hh : 0<h := div_pos hδ (by positivity)
  have hq : 0<q := Real.sqrt_pos.mpr (pow_pos hb.1 D)
  have hq2 : q^2=b^D := Real.sq_sqrt (pow_nonneg hb.1.le _)
  have hq₁ : q≤1 := by
    nlinarith only [hq2,pow_le_one₀ hb.1.le hb.2.le (n:=D),sq_nonneg (q-1)]
  have hstep : ‖H.val‖*h+zeroGateArcTolerance x≤zeroGateArcTolerance y := by
    have heq : (1+‖H.val‖)*h=δ := by
      dsimp only [h]
      field_simp
    dsimp only [δ] at heq
    nlinarith only [hh,heq]
  have hpos : 0<T := (by positivity : (0:ℝ)<2*2^(D^m)).trans_le hT
  have hwin := forward_grid H (s:=s) (r:=r) (L:=h/q) (a:=a) hh hstep hpos
    (fun v => (hk s r hs hr v T hT).le)
  have hcount : (plateauGridCount (h/q) h:ℝ)≤1/q+2 := by
    rw [plateauGridCount,show h/q/h=1/q by field_simp [hh.ne',hq.ne'],Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (one_div_pos.mpr hq).le]
  apply hwin.trans
  calc
    _ ≤ (1/q+2)*b^D := mul_le_mul_of_nonneg_right hcount (pow_nonneg hb.1.le _)
    _ = q+2*q^2 := by rw [←hq2]; field_simp [hq.ne']
    _ ≤ _ := by nlinarith only [mul_le_of_le_one_right hq.le hq₁]

#print axioms gaussian_finite_rank_floor
#print axioms gaussian_forward_rank_wait
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.PhysicalTimes.PlateauRanks
