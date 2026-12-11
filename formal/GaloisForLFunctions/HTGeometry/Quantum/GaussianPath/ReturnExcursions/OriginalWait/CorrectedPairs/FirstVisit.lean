import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.CorrectedPairs.BeatWindows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PairClocks.GaussianLaw

/-! # Corrected coincidences forced by the actual first affordable circuit -/
open Set Finset MeasureTheory ProbabilityTheory Filter Real
open scoped Classical Topology Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
open SpectralGapMass.Bulk AngularWindings.PhysicalTubes SharpOccupation
open SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.CircuitWindings
open private window_count from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.CorrectedPairs.BeatWindows
noncomputable section

/-- At the original crossing, every budget's actual first fit has a
single implementing circuit with pairwise incommensurable corrected pair collisions
in a common radius-2πr/√K window. Each recorded pair has gap above √K. -/
theorem gaussian_first_circuit_collision_count :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ δ>(0:ℝ), ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let shell := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (PrecisionReturns.Register K) := ⟨pathHamiltonian shell,isSelfAdjoint_pathHamiltonian _⟩
      let E := H.2.isHermitian.eigenvalues
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ s : ℕ, ∀ e∈Ioo (0:ℝ) (sqrt 2),
          let v := PrecisionReturns.firstVisit H σ s e
          let R := 2*π*physicalArc e/sqrt (K:ℝ)
          ∃ C : TwoQubitCircuit K, C.gateCount ≤ s ∧ v ∈ laboratoryDates H C.eval e ∧
            let q (t : ℝ) (i) := anchorPhase E i t/unitPhase (lineValue H C i)
            let L := 16*C.gateCount+1
            ∃ F : Finset ℝ, (∀ z∈F, z∈Icc (v-R) (v+R) ∧
              ∃ p∈fastPairs shell 1, q z p.1=q z p.2) ∧ (F:Set ℝ).Pairwise (fun u v => ¬sameClock u v) ∧
              (gaussianReal 0 24).real (Ioi 1)-δ <
                (F.card:ℝ)*((L:ℝ)*(L+1))/(2*((2:ℝ)^K)^2) := by
  obtain ⟨_,hc⟩ := IncrementClocks.gaussian_path_first_crossing_near_dimension_wait
  filter_upwards [hc,gaussian_rational_clock_capacity,EmptyVisitFlux.PairClocks.gaussian_fast_pair_fraction]
    with ω hcross hcap htail
  intro δ hδ
  filter_upwards [hcross,(tendsto_add_atTop_nat 1).eventually
    ((htail 1).eventually_const_lt (sub_lt_self _ hδ)),eventually_ge_atTop 16] with k hk hmass hlarge
  intro K shell H E P
  obtain ⟨σ,hσ,_,he,hbefore,_,_⟩ := hk
  have h₁ : 1<σ := (show (1:ℝ)≤IncrementClocks.crossingWidth K from one_le_pow₀ (by norm_num)).trans_lt hσ
  refine ⟨σ,zero_lt_one.trans h₁,he,hbefore,?_⟩
  intro s e he v R
  have hv := (PrecisionReturns.firstVisit_isLeast H σ s he.1).1
  obtain ⟨z,hz,C,hC,hclose⟩ := hv.2
  have hfit : v∈laboratoryDates H C.eval e := ⟨z,hz,hclose⟩
  refine ⟨C,hC,hfit,?_⟩
  intro q L
  have hK : (16:ℝ)≤K := by exact_mod_cast (show 16≤K by dsimp only [K]; omega)
  have hs : (4:ℝ) ≤ sqrt (K:ℝ) := (Real.le_sqrt (by norm_num : (0:ℝ)≤4) (Nat.cast_nonneg K)).mpr
    (by linarith only [hK])
  have hsp : 0<sqrt (K:ℝ) := (by norm_num : (0:ℝ)<4).trans_le hs
  have hr := (physicalArc_spec he.1 he.2).1
  have hR : 0<R := div_pos (mul_pos two_pi_pos hr.1) hsp
  have hR' : R<1 := (div_lt_one hsp).mpr (by linarith only [mul_lt_mul_of_pos_left hr.2 two_pi_pos,pi_lt_four,hs])
  obtain ⟨F,hF,hirr,hcard⟩ := window_count H C he hR.le (hR'.trans (h₁.trans_le hv.1)) hfit (fastPairs shell 1) (by
    intro p hp
    have h := (mem_filter.mp hp).2
    change 1<E p.2/sqrt (K:ℝ)-E p.1/sqrt (K:ℝ) at h
    rw [←sub_div] at h
    have hgap := (lt_div_iff₀ hsp).mp h
    rw [one_mul] at hgap
    have hE : -E p.2 < -E p.1 := by linarith only [hgap,hsp]
    refine ⟨(div_lt_div_iff_of_pos_right two_pi_pos).mpr hE,?_⟩
    change physicalArc e ≤ (2*π*physicalArc e/sqrt (K:ℝ))*(-E p.1/(2*π)-(-E p.2)/(2*π))
    rw [←sub_div,div_mul_div_comm]
    apply (le_div_iff₀ (mul_pos hsp two_pi_pos)).mpr
    linarith only [mul_le_mul_of_nonneg_left hgap.le (mul_pos two_pi_pos hr.1).le])
    (fun z hz => hcap k C z hz)
  refine ⟨F,hF,hirr,hmass.trans_le ?_⟩
  have hsize : (2:ℝ)*(fastPairs shell 1).card ≤ (F.card:ℝ)*((L:ℝ)*(L+1)) := by exact_mod_cast hcard
  change ((fastPairs shell 1).card:ℝ)/((2:ℝ)^K)^2≤_
  calc
    _ ≤ ((F.card:ℝ)*((L:ℝ)*(L+1))/2)/((2:ℝ)^K)^2 :=
      div_le_div_of_nonneg_right ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        (by linarith only [hsize])) (by positivity)
    _ = _ := div_div ..

#print axioms gaussian_first_circuit_collision_count
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
