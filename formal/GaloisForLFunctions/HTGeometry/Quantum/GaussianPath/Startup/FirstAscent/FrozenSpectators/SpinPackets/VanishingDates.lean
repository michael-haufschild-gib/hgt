import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.SpinPackets.Selection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.GaussianDeficit

/-! # Maximal circuit error at positive density at every vanishing date -/

open MeasureTheory Filter Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.SpinPackets
open AntipodalError ThermodynamicEdges
open private phase_mem from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.AntipodalError.Deletion
noncomputable section

/-- The best fixed-density circuit has squared distance deficit O(|t|)
throughout A/K ≤ |t| ≤ 1 on all sufficiently large Gaussian prefixes. -/
theorem gaussian_linear_deficit :
    ∃ c>0, ∃ A>0, ∃ C>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let H := shellOperator (pathPauliDisorderShell ω n)
      ∀ (t : ℝ) (s : ℕ), A≤K*|t| → |t|≤1 → (s:ℝ)≤c*K →
        4-(orbitCircuitDistance H s t)^2≤C*|t| := by
  classical
  obtain ⟨p,hp,A,hA,hh⟩ := physical_selection
  let L := sqrt 21+42
  let C := L^2*336*(π+1)
  refine ⟨p/2,by positivity,A,hA,C,by dsimp only [C,L]; positivity,?_⟩
  filter_upwards [hh] with ω hω
  filter_upwards [hω] with n hn
  intro K H t s hdate h₁ hcost
  let u := pathPauliDisorderShell ω n
  let U := unitaryEvolution (pathHamiltonian u) |t|
  have hK : 0<K := Nat.cast_pos.mpr (by omega)
  have ht := pos_of_mul_pos_right (hA.trans_le hdate) hK.le
  have hd : orbitCircuitDistance H s |t|=orbitCircuitDistance H s t := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,orbitCircuitDistance_neg_time]
  obtain ⟨z,hz,Q,hQ,he⟩ := (hasProjectiveCircuitApproximation_iff_infDist U s
    (orbitCircuitDistance H s |t|)).mpr le_rfl
  let Y := z • Q.eval.val
  have hY : Y∈unitary _ := phase_mem Q.eval.2 hz
  have hcard : (Q.touchedSites.card:ℝ)≤2*(s:ℝ) := by
    exact_mod_cast Q.card_touchedSites_le.trans (Nat.mul_le_mul_left 2 hQ)
  obtain ⟨J,hJ,hspan,hprice⟩ := hn |t| Q.touchedSites hdate h₁ (by linarith only [hcard,hcost])
  obtain ⟨T,F,hTF,hDF,hF,hpacket,hcoeff,hmass⟩ := packet_of_boxes ω Q.touchedSites J hJ
  let S := Fᶜ
  let v := incidentShell u F
  have hturn : 2*π≤|t| *(2*∑ i∈T, |u (.inl (i,2))|) := by
    nlinarith only [hspan,mul_le_mul_of_nonneg_right hmass ht.le]
  obtain ⟨V,hV⟩ := central_phases u T F hTF hpacket ht hturn
  have hsup : IsSiteSupported S Y := IsSiteSupported.mono hDF (Q.isSiteSupported_touchedSites.complex_smul z)
  have hbound := sheet_deficit u S |t| (|t| *(sqrt 21*‖v‖)) (42*|t| *‖v‖) Y hsup hY V hV
    (fun b => by simpa only [S,compl_compl,abs_abs] using packet_transport u S b |t|)
  have hdef : deficit U Y≤L*|t| *‖v‖ := hbound.trans_eq (by dsimp only [L]; ring)
  have hnorm : ‖v‖^2≤336*(J.card:ℝ) := by
    have hc : (F.card:ℝ)≤4*(J.card:ℝ) := by exact_mod_cast hF
    linarith only [incident_norm_sq u F hcoeff,hc]
  have hclock : |t|^2*‖v‖^2≤336*(π+1)*|t| := by
    have h := mul_le_mul_of_nonneg_left hnorm (sq_nonneg |t|)
    have h' := mul_le_mul_of_nonneg_right hprice ht.le
    nlinarith only [h,h']
  have hcirc : 4-(orbitCircuitDistance H s |t|)^2≤(deficit U Y)^2 := calc
    _ ≤ 4-‖U-Y‖^2 := sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) he 2) _
    _ ≤ _ := by rw [deficit,sq_sqrt']; exact le_max_left _ _
  rw [hd] at hcirc
  apply hcirc.trans ((pow_le_pow_left₀ (sqrt_nonneg _) hdef 2).trans _)
  rw [mul_pow,mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hclock (sq_nonneg L)).trans_eq (by dsimp only [C]; ring)

#print axioms gaussian_linear_deficit
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.SpinPackets
