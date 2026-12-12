import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.DenseClocks.Density
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.FixedResolution.Comparison
import GaloisForLFunctions.HTGeometry.ProjectiveChoiAdaptiveCubeUnionWindowLaw

/-! # The finite time needed for nearly flat fixed-resolution cells -/

open MeasureTheory Set Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
noncomputable section
open DenseClocks

variable {L : ℕ} [NeZero L]

private def center (z : ZMod L) : UnitAddCircle :=
  (((z.val:ℝ)+1/2)/L:ℝ)

private theorem center_dist (y : ℝ) (z : ZMod L) (hz : (⌊L*y⌋ : ZMod L) = z) :
    ‖(y:UnitAddCircle)-center z‖ ≤ 1/(2*L:ℝ) := by
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne L))
  have hp := zero_lt_one.trans_le hL
  have he : ((z.val:ℤ) : ZMod L) = ⌊L*y⌋ := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,hz]
  obtain ⟨n,hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp he
  have h : (⌊L*y⌋:ℝ)-z.val = L*(n:ℝ) := by exact_mod_cast hn
  have hzero : ((n:ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨n,by simp⟩
  let v := y-((z.val:ℝ)+1/2)/L-n
  have hv : |v| ≤ 1/(2*L:ℝ) := by
    rw [le_div_iff₀ (by positivity),←abs_of_pos (show 0 < 2*(L:ℝ) by positivity),←abs_mul]
    have heq : v*(2*L:ℝ) = 2*(L*y-⌊L*y⌋)-1 := by
      unfold v
      rw [sub_mul,sub_mul,show ((z.val:ℝ)+1/2)/L*(2*L) = 2*(z.val+1/2:ℝ) by field_simp]
      linarith only [h]
    rw [heq,abs_le]
    constructor <;> linarith only [Int.floor_le (L*y),Int.lt_floor_add_one (L*y)]
  have hv' : |v| ≤ |(1:ℝ)|/2 := hv.trans (by
    rw [abs_one]
    exact one_div_le_one_div_of_le zero_lt_two (by linarith only [hL]))
  rw [← (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hv'] at hv
  simpa only [v,center,AddCircle.coe_sub,hzero,sub_zero] using hv

variable {I : Type} [Fintype I]

private def cube (z : Grid I L) (c : ℝ) :=
  (Set.univ : Set I).pi (fun i => Metric.closedBall (center (z i)) (c/(2*L:ℝ)))

omit [NeZero L] in
private theorem cube_measurable (z : Grid I L) (c : ℝ) :
    MeasurableSet (cube z c) := by
  rw [show cube z c = ⋂ i, (fun x : UnitAddTorus I => x i) ⁻¹'
      Metric.closedBall (center (z i)) (c/(2*L:ℝ)) by ext x; simp [cube,Set.mem_pi]]
  exact MeasurableSet.iInter fun i =>
    Metric.isClosed_closedBall.measurableSet.preimage (measurable_pi_apply i)

omit [NeZero L] in
private theorem cube_volume (z : Grid I L) {c : ℝ} (hc : 0 < c) :
    volume.real (cube z c) ≤ (c/L)^Fintype.card I := by
  rw [cube,Measure.real,volume_pi_pi,ENNReal.toReal_prod]
  simp only [AddCircle.volume_closedBall,ENNReal.toReal_ofReal',Finset.prod_const,Finset.card_univ]
  apply pow_le_pow_left₀ (le_max_right ..)
  rw [show 2*(c/(2*L:ℝ)) = c/L by ring]
  exact max_le (min_le_right ..) (by positivity)

def turns (E : I → ℝ) (r : I) (i : {i // i ≠ r}) : ℝ :=
  projectiveFrequency (fun j => -E j) r i / (2*Real.pi)

private theorem cube_contains [DecidableEq I] (E : I → ℝ) (r : I) (z : Grid {i // i ≠ r} L) {t c : ℝ}
    (ht : code (turns E r) L t = z) (x : UnitAddTorus {i // i ≠ r})
    (hx : ∀ i, x i ∈ patch (2*(c-1)/L)) : point E r t + x ∈ cube z c := by
  intro i _
  rw [Metric.mem_closedBall,dist_eq_norm,Pi.add_apply,add_sub_right_comm]
  have h₁ := center_dist (t*turns E r i) (z i) (congrFun ht i)
  have h₂ := (RHTower.four_mul_norm_le_norm_fourier_one_sub_one _).trans
    (show ‖fourier 1 (x i)-1‖ ≤ 2*(c-1)/L from hx i)
  have he : point E r t i = (↑(t*turns E r i) : UnitAddCircle) := by
    simp only [turns,point,finiteClockPhasePoint,mul_div_assoc]
  rw [he]
  apply (norm_add_le _ _).trans
  rw [show c/(2*L:ℝ) = 1/(2*L:ℝ) + (2*(c-1)/L)/4 by ring]
  exact add_le_add h₁ (by linarith only [h₂])

theorem uniform_cells (L : ℕ) [NeZero L] {b : ℝ} (hb : 1 < b) :
    ∀ᶠ K : ℕ in atTop, ∀ {I : Type} [Fintype I] [DecidableEq I] (E : I → ℝ),
      Fintype.card I = 2^K → Separated K (2^K) E → ∃ r : I,
      ∀ T, window K ≤ T → ∀ z : Grid {i // i ≠ r} L,
        mass (turns E r) T z ≤ (b/L)^Fintype.card {i // i ≠ r}*T := by
  have hh : ∀ᶠ c : ℝ in 𝓝 1, c^2 < b :=
    (show ContinuousAt (fun c : ℝ => c^2) 1 by fun_prop).eventually_lt continuousAt_const
      (by simpa using hb)
  obtain ⟨c,hc,hsq⟩ := (eventually_mem_nhdsWithin.and (hh.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 1)))).exists
  change 1 < c at hc
  have hc' := zero_lt_one.trans hc
  have hL := Nat.pos_of_ne_zero (NeZero.ne L)
  have hδ : 0 < 2*(c-1)/L := div_pos (mul_pos zero_lt_two (sub_pos.mpr hc)) (by positivity)
  filter_upwards [eventual_comparison hc hδ] with K hk
  intro J _ _ E hJ hsep
  obtain ⟨r,hr⟩ := hk E hJ hsep
  refine ⟨r,fun T ht z => ?_⟩
  let A := {t | code (turns E r) L t = z}
  have ha : MeasurableSet A :=
    (measurableSet_singleton z).preimage (code_measurable (turns E r) L)
  have he := hr A _ ha (cube_measurable z c) (fun _ h => cube_contains (c := c) E r z h) 0 T ht
  rw [zero_add] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ ((window_pos K).trans_le ht).le)
  have hd : Fintype.card {i // i ≠ r} = Fintype.card J-1 := by
    rw [Fintype.card_subtype_compl (fun i => i = r), Fintype.card_subtype_eq]
  apply (mul_le_mul_of_nonneg_left (cube_volume z hc') (by positivity : 0 ≤ c^(Fintype.card J-1))).trans
  rw [hd,←mul_pow,←mul_div_assoc,←pow_two]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hsq.le (by positivity)) _

#print axioms uniform_cells
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.FixedResolution
