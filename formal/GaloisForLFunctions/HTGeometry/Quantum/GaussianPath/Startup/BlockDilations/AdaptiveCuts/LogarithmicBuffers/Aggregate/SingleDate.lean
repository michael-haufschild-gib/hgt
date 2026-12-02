import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.BulkTail
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.CountRate
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.GaussianPrices

/-! # Single-date probability at any number of Gaussian buffers -/

open Set Real Filter MeasureTheory
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section

/-- Every choice of buffer length gives a physical circuit estimate. The
two exponential tails account for the packet patterns and weak-seam energies. -/
theorem gaussian_packet_date :
    ∃ τ>0, ∃ a>0, ∃ c>0, ∃ η>0, ∃ C>0, ∃ U V : ℝ, ∃ E : ℕ→Set PathPauliDisorder,
      (∀ n, MeasurableSet (E n)) ∧ (∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ω∈E n) ∧
      ∀ n N : ℕ, 0<N → let K : ℝ := (n+2:ℕ)
        let r := (n+1)/(3*N)
        let q := K/(3*(N:ℝ))
        U≤6*(N:ℝ) → V≤q → typicalBox gaussianDensityFloor N*sqrt (sqrt (r:ℝ))≤1 →
        ∀ t≥a, t*(C*q/(N:ℝ)^(1/9:ℝ))≤η*(6*N) →
          pathPauliDisorderLaw.real (((fun ω => fun l => pathPauliDisorderShell ω n l) ⁻¹'
            affordableDraw n ⌊τ*K⌋₊ (5/16) t) ∩ E n)≤exp (-(c*q))+exp (-(r:ℝ))+exp (-(r:ℝ)) := by
  obtain ⟨u,v,hu,hv,hbulk⟩ := gaussian_path_eventual_coefficient_mass
  obtain ⟨τ,hτ,c,hc,a,ha,η,hη,U,V,hrate⟩ := packet_rate_of_boundary_price hu hv
  let f := gaussianDensityFloor
  have hf : 0<f := gaussianDensityFloor_pos
  let C := 84*(18/f^2+1600)
  have hC : 0<C := by dsimp only [C]; positivity
  let πn (n : ℕ) := fun ω => (pathPauliDisorderShell ω n).ofLp
  let Z (n : ℕ) := let K : ℝ := (n+2:ℕ)
    drawBounds (n:=n) ∅ (u*K) (v*K) 0
  refine ⟨τ,hτ,a,ha,c,hc,η,hη,C,hC,U,V,fun n => πn n ⁻¹' Z n,?_,?_,?_⟩
  · exact fun n => (measurable_drawBounds ..).preimage (prefix_measure n).measurable
  · filter_upwards [hbulk] with ω hω
    filter_upwards [hω] with n hn
    exact ⟨⟨hn.1,(total_energy _).symm.trans_le hn.2⟩,by simp [energyOn]⟩
  intro n N hN K r q hL hqV hmax t ht htime
  let L := 2*(3*N)
  let w := typicalBox f N
  let β := seamWeight N
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hNp : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hw := typicalBox_positive hf hN
  have hβ : 0<β := seamWeight_pos hN
  have ht' := ha.le.trans ht
  have hrq : (r:ℝ)≤q := Nat.cast_div_le.trans (by
    push_cast
    exact div_le_div_of_nonneg_right (show (n:ℝ)+1≤K by dsimp only [K]; push_cast; linarith) (by positivity))
  let B := 18*(r:ℝ)*w^2
  let R := 1600*(r:ℝ)
  let price := 84*(β^2*B+β⁻¹^2*R)
  have hp : price=C*r/(N:ℝ)^(1/9:ℝ) := buffer_energy_price hf hN _
  have hprice : t*price≤η*L := by
    rw [hp]
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrq hC.le) (rpow_pos_of_pos hNp _).le) ht').trans
    simpa only [L,Nat.cast_mul,Nat.cast_ofNat,show (6:ℝ)=2*3 by norm_num,mul_assoc] using htime
  let μ := Measure.pi fun _ : PathLabel n => ProbabilityTheory.gaussianReal 0 1
  let F := affordableDraw n ⌊τ*K⌋₊ (5/16) t
  let P := μ.real {z | z∈F∩seamEnergyBounds (cutLabels (bufferedOwner hN
    (owners (bondLabels (n:=n) hN) z))) (u*K) (v*K) B R}
  have hL' : U≤(L:ℝ) := by
    simpa only [L,Nat.cast_mul,Nat.cast_ofNat,show (6:ℝ)=2*3 by norm_num,mul_assoc] using hL
  have hq' : K/((3*N:ℕ):ℝ)=q := by push_cast; rfl
  have hmass : P≤exp (-c*q) := by
    rw [←hq']
    apply hrate n N hN hL' (by rwa [hq']) ht hprice
    intro j g a' m C' ha' hm hC' hcross htest hfield
    exact physical_seam_energy_mass (n:=n) hN j _ g ht' ha' hβ (5/16) (u*K) (v*K) B R hm hC' hcross htest hfield
  have hbad := bulk_fit_mass (n:=n) hN ⌊τ*K⌋₊ (5/16) t (u*K) (v*K) R hw.le hmax
  have he := buffer_energy_exponents hf hN r
  rw [neg_mul] at hmass
  exact hbad.trans (add_le_add (add_le_add hmass he.1) he.2)

#print axioms gaussian_packet_date
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
