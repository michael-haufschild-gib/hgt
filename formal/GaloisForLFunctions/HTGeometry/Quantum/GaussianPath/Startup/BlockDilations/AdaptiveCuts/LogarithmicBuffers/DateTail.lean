import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Scales
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Typicality
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.PacketRate
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.PolynomialWindow.DateTail

/-! # Gate-count tails with logarithmically many adaptive buffers -/

open Real Set MeasureTheory Filter
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section

/-- The weak seams and the typical coefficient event are chosen once per
prefix. The same inverse-sixth-power tail holds at every date in the window. -/
theorem gaussian_log_buffer_date_tail :
    ∃ τ>0, ∃ a>0, ∃ δ∈Ioc (0:ℝ) 1, ∃ E : ℕ→Set PathPauliDisorder,
      (∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ω∈E n) ∧
      ∀ᶠ n : ℕ in atTop, let K : ℝ := (n+2:ℕ)
        ∀ t∈Icc a (δ*weakSeamHorizon K),
          pathPauliDisorderLaw.real (((fun ω => fun l => pathPauliDisorderShell ω n l) ⁻¹'
            affordableDraw n ⌊τ*K⌋₊ (5/16) t) ∩ E n)≤1/K^6 := by
  obtain ⟨u,v,hu,hv,hbulk⟩ := gaussian_variable_buffers
  obtain ⟨τ,hτ,c,hc,a,ha,η,hη,U,V,hrate⟩ := weak_seam_packet_rate hu hv
  obtain ⟨A,B,δ,hδ,hscale⟩ := log_buffer_scales gaussianDensityFloor_pos hc hη U V
  let N (n : ℕ) := logBufferCandidates A (n+2)
  let w (n : ℕ) := logBufferRadius B (n+2:ℕ)
  have hN (n : ℕ) : 0<N n := Nat.succ_pos _
  let cap (n : ℕ) := 3*sqrt (log ((n+2:ℕ):ℝ))
  let Z (n : ℕ) := let K : ℝ := (n+2:ℕ)
    adaptiveDraw (n:=n) (hN n) (u*K) (v*K) (3*w n) (cap n)
  let πn (n : ℕ) := fun (ω : PathPauliDisorder) (l : PathLabel n) => pathPauliDisorderShell ω n l
  have hsc := (tendsto_add_atTop_nat 2).eventually hscale
  refine ⟨τ,hτ,a,ha,δ,hδ,fun n => πn n ⁻¹' Z n,
    hbulk N w hN (hsc.mono fun _ h => ⟨h.1,h.2.1⟩),?_⟩
  filter_upwards [hsc] with n hn
  intro K t ht
  let M := 3*N n
  let L := 2*M
  let q := K/(M:ℝ)
  obtain ⟨hw,_,hL,hq,hlog,htime⟩ := hn
  have hlen : (L:ℝ)=6*(N n:ℝ) := by dsimp only [L,M]; push_cast; ring
  have hquot : q=K/(3*(N n:ℝ)) := by dsimp only [q,M]; push_cast; rfl
  rw [←hlen] at hL htime
  rw [←hquot] at hq hlog htime
  have hm := hrate n (N n) (hN n) hL hq (mul_nonneg (by norm_num : (0:ℝ)≤3) hw.1)
    (show 0≤cap n from mul_nonneg (by norm_num) (sqrt_nonneg _)) ht.1 (htime t ht.2)
  let D := affordableDraw n ⌊τ*K⌋₊ (5/16) t
  have hmset : MeasurableSet (D ∩ Z n) := (measurable_affordableDraw ..).inter (measurable_adaptiveDraw ..)
  change pathPauliDisorderLaw.real (πn n ⁻¹' (D ∩ Z n))≤_
  unfold Measure.real
  rw [(prefix_measure n).measure_preimage hmset.nullMeasurableSet]
  apply hm.trans
  have he : -c*q≤ -(6*log K) := by linarith only [hlog]
  apply (exp_le_exp.mpr he).trans_eq
  have hK : 0<K := Nat.cast_pos.mpr (by omega)
  rw [exp_neg,show (6:ℝ)*log K=(6:ℕ)*log K by norm_num,exp_nat_mul,exp_log hK,one_div]

#print axioms gaussian_log_buffer_date_tail
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
