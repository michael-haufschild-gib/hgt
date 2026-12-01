import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.Occupation.BoxFloor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.Occupation.ScalarBoxes
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.Occupation.InitialTick
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ResonantOccupation.OccupationLaw

/-! # The scalar-frequency lower bound on the actual unshifted excursion lattice -/

open Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open AdaptiveSampling PrecisionReturns EntrySensitivity.PrescribedCharacters.VisitIndices
noncomputable section

/-- The actual first-wait clock from the original crossing has a
quantitative limiting frequency at the exact return error for every gate
budget, even after arbitrary subdivision of the first wait. That scalar
visit is the first affordable tick at every subdivision. -/
theorem gaussian_first_wait_frequency_floor :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        let Δ := firstVisit H σ 0 (1/10)-σ
        0 < Δ ∧ ∀ (m : ℕ) (_ : 0 < m), let τ := Δ/(m:ℝ)
          IsLeast {n : ℕ | σ+(n:ℝ)*τ∈SharpOccupation.visitSet H 0 (1/10)} m ∧
          ∀ s : ℕ, let A := SharpOccupation.visitSet H s (1/10)
            let hit (j : ℕ) := σ+(j:ℝ)*τ∈A
            ∃ p≥(SharpOccupation.physicalArc (1/10))^(2^K-1), Tendsto (fun n => (timeLaw σ τ n).real A) atTop (𝓝 p) ∧
              Tendsto (fun j : ℕ => (Nat.nth hit j:ℝ)/j) atTop (𝓝 p⁻¹) := by
  classical
  have he : (0:ℝ)<1/10 := by norm_num
  have hs : (1/10:ℝ)<Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  let r : Icc (0:ℝ) (1/2) := ⟨SharpOccupation.physicalArc (1/10),Ioo_subset_Icc_self (SharpOccupation.physicalArc_spec he hs).1⟩
  filter_upwards [gaussian_first_wait_resonances] with ω hw
  filter_upwards [hw] with k hk
  intro K H P
  obtain ⟨σ,hpos,hcross,hpre,i,j,hij,hgap,hres⟩ := hk
  refine ⟨σ,hpos,hcross,hpre,?_⟩
  intro Δ
  let v := firstVisit H σ 0 (1/10)
  have hstep : 0<Δ := by
    apply sub_pos.mpr
    apply (firstVisit_isLeast H σ 0 he).1.1.lt_of_ne
    intro h
    obtain ⟨c,hc,C,hC,hfit⟩ := (firstVisit_isLeast H σ 0 he).1.2
    have hb : orbitCircuitDistance H P v≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist ..).mp
      ⟨c,hc,C,hC.trans (Nat.zero_le _),hfit⟩
    change σ=v at h
    rw [←h,hcross] at hb
    norm_num at hb
  refine ⟨hstep,?_⟩
  intro m hm τ
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ : 0<τ := div_pos hstep hm'
  have hmul : (m:ℝ)*τ=Δ := by dsimp only [τ]; field_simp [hm'.ne']
  have hfirst : σ+(m:ℝ)*τ=v := by rw [hmul]; dsimp only [Δ,v]; ring
  have hmin := firstVisit_isLeast H σ 0 he
  constructor
  · refine ⟨?_,fun n hn => ?_⟩
    · change σ+(m:ℝ)*τ ∈ SharpOccupation.visitSet H 0 (1/10)
      rw [hfirst]
      exact hmin.1.2
    have hle := hmin.2 ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hτ.le),hn⟩
    change v≤σ+(n:ℝ)*τ at hle
    rw [←hfirst,add_le_add_iff_left,mul_le_mul_iff_of_pos_right hτ] at hle
    exact_mod_cast hle
  have hscaled (w : (Fin K → Bool) → ℤ) (hw : ∑ z, w z=0)
      (hz : ∃ l : ℤ, τ*(∑ z, (w z:ℝ)*H.2.isHermitian.eigenvalues z)=2*Real.pi*l) :
      ∀ z, w z=w i*EntrySensitivity.PrescribedCharacters.pairCharge i j z := by
    obtain ⟨l,hl⟩ := hz
    apply hres w hw
    refine ⟨(m:ℤ)*l,?_⟩
    change Δ*(∑ z, (w z:ℝ)*H.2.isHermitian.eigenvalues z)=_
    rw [←hmul,mul_assoc,hl,Int.cast_mul,Int.cast_natCast]
    ring
  obtain ⟨good,b,hb,hlim,hin⟩ := first_wait_box_floor H.2.isHermitian.eigenvalues i j hij v τ r hgap hscaled
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hb
  intro s A hit
  let f (j : ℕ) := σ+(j:ℝ)*τ
  let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
  obtain ⟨p,hp⟩ := ResonantOccupation.physical_gate_frequency e H σ τ s (1/10)
  have hA : MeasurableSet A := by
    rw [show A={t | orbitCircuitDistance H s t≤1/10} from Set.ext fun _ => hasProjectiveCircuitApproximation_iff_infDist ..]
    exact (isClosed_le (orbitCircuitDistance_lipschitz H s).continuous continuous_const).measurableSet
  have hlow : b≤p := frequency_floor_after f m A hA good p b hp hlim (fun n hn => by
    have ht : f (n+m)=v+(n:ℝ)*τ := by
      dsimp only [f]; rw [Nat.cast_add,add_mul,←hfirst]; ring
    rw [ht]
    obtain ⟨z,hz,C,hC,hfit⟩ := visit_of_forward_box H j _ _ he hs (hin n hn)
    exact ⟨z,hz,C,hC.trans (Nat.zero_le _),hfit⟩)
  have hpositive : 0<p := (pow_pos (SharpOccupation.physicalArc_spec he hs).1.1 _).trans_le (hb.trans hlow)
  exact ⟨p,hb.trans hlow,hp,(return_index_spacing f A hA hpositive hp).2⟩

#print axioms gaussian_first_wait_frequency_floor
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
