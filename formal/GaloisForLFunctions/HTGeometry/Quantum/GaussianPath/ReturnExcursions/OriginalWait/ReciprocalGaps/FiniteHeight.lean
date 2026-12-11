import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.VisitLags
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.SubsetSpacing

/-! # Synchronized bounded-height reciprocal relations at the original scalar return -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Finset Set Real Filter MeasureTheory
open EmptyVisitFlux EmptyVisitFlux.PairClocks FirstAscent.ThermodynamicEdges PrecisionResponse
open scoped Classical

/-- Integer windings are bounded by the absolute visit date times bandwidth.
Equal-cardinality subset differences cancel the common visit date. -/
theorem synchronized_detuning {I : Type*} [Fintype I] (E : I → ℝ) (hi : Function.Injective E)
    (a : I) (S : Finset I) (ha : a∉S) {W v R : ℝ} (hW : ∀ i, |E a-E i|≤W)
    (hv : 0≤v) (hR : 0≤R) (z : S→ℝ) (hz : LinearIndependent ℚ z)
    (hcol : ∀ j, z j∈neighbours (fun i => -E i/(2*π)) v R ∧
      flow (fun i => -E i/(2*π)) (z j) a=flow (fun i => -E i/(2*π)) (z j) j.val) :
    let g := fun j : S => E a-E j.val
    ∃ q : S→ℤ, (∀ j, |(q j:ℝ)|≤(v+R)*W/(2*π) ∧ |(q j:ℝ)-v*g j/(2*π)|≤R*W/(2*π)) ∧
      ∀ m, 1<S.card.choose m → ∃ A B : Finset S, A.card=m ∧ B.card=m ∧
        let f := fun U : Finset S => ∑ j∈U, (q j:ℝ)/g j
        f A≠f B ∧ |f A-f B| * ((S.card.choose m:ℝ)-1) ≤ 2*m*R/(2*π) := by
  intro g
  let w := fun i => -E i/(2*π)
  have hwi : Function.Injective w := fun _ _ he => hi (neg_injective ((div_left_inj' two_pi_pos.ne').mp he))
  have hw : 0≤W := (abs_nonneg _).trans (hW a)
  have hg (j : S) : g j≠0 := sub_ne_zero.mpr (hi.ne fun he => ha (he.symm ▸ j.property))
  choose q hq using fun j : S => collision_integer E a j.val (hcol j).2
  have ht (j : S) : 0<z j ∧ z j∈Set.Icc (v-R) (v+R) := by
    have hj := Finset.mem_filter.mp (hcol j).1
    have hc := (mem_collisionDates w hwi (add_nonneg hv hR)).mp hj.1
    exact ⟨hc.1,hj.2,hc.2.1⟩
  have hq' (j : S) : (q j:ℝ)=z j*g j/(2*π) := by rw [←hq j,div_mul_eq_mul_div]
  refine ⟨q,fun j => ?_,fun m hm => ?_⟩
  · rw [hq',abs_div,abs_of_pos two_pi_pos,abs_mul,abs_of_pos (ht j).1,←sub_div,←sub_mul,
      abs_div,abs_of_pos two_pi_pos,abs_mul]
    have hdist : |z j-v|≤R := abs_le.mpr ⟨by linarith only [(ht j).2.1],by linarith only [(ht j).2.2]⟩
    exact ⟨div_le_div_of_nonneg_right (mul_le_mul (ht j).2.2 (hW _) (abs_nonneg _) (add_nonneg hv hR)) two_pi_pos.le,
      div_le_div_of_nonneg_right (mul_le_mul hdist (hW _) (abs_nonneg _) hR) two_pi_pos.le⟩
  · obtain ⟨A,B,hA,hB,hne,hsmall⟩ := subset_spacing z hz (fun j => (ht j).2) m (by simpa using hm)
    have hsum (U : Finset S) : (∑ j∈U, (q j:ℝ)/g j)=(∑ j∈U, z j)/(2*π) := by
      rw [sum_div]
      apply sum_congr rfl
      intro j _
      exact (eq_div_iff (hg j)).mpr (hq j) |>.symm
    refine ⟨A,B,hA,hB,?_,?_⟩
    · simpa only [hsum,ne_eq,div_left_inj' two_pi_pos.ne'] using hne
    · dsimp only
      rw [hsum,hsum,←sub_div,abs_div,abs_of_pos two_pi_pos,div_mul_eq_mul_div]
      simpa only [Fintype.card_coe] using div_le_div_of_nonneg_right hsmall two_pi_pos.le

/-- Nearly all anchored winding coefficients are simultaneously calibrated to the selected
first visit. They give a nonzero balanced subset difference at every binomial resolution. -/
theorem gaussian_original_synchronized_detuning :
    ∃ c > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (SharpOccupation.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let E := H.2.isHermitian.eigenvalues
      let P := nearHilbertContinuousCircuitBudget K
      let W := physicalWidth ω (k+1)
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        let Δ := PrecisionReturns.firstVisit H σ 0 (1/10)-σ
        let R := (2*π*SharpOccupation.physicalArc (1/10))/(3*W/8)
        ∃ a : Bits K, ∃ S : Finset (Bits K), a∉S ∧
          ((Finset.univ \ S).card:ℝ) ≤ 42*(2:ℝ)^K*exp (-c*K) ∧
          let g := fun j : S => E a-E j.val
          ∃ q : S→ℤ, (∀ j, |(q j:ℝ)|≤(σ+Δ+R)*W/(2*π) ∧
            |(q j:ℝ)-(σ+Δ)*g j/(2*π)|≤R*W/(2*π)) ∧
            ∀ m, 1<S.card.choose m → ∃ A B : Finset S, A.card=m ∧ B.card=m ∧
              let f := fun U : Finset S => ∑ j∈U, (q j:ℝ)/g j
              f A≠f B ∧ |f A-f B| * ((S.card.choose m:ℝ)-1) ≤ 2*m*R/(2*π) := by
  obtain ⟨c,hc,h⟩ := gaussian_original_independent_offsets
  refine ⟨c,hc,?_⟩
  filter_upwards [h,gaussian_path_all_prefixes_maximally_projective] with ω hω hi
  filter_upwards [hω] with k hk
  intro K H E P W
  obtain ⟨σ,hσ,hcross,hpre,a,S,ha,hS,z,hdate,hz,_⟩ := hk
  refine ⟨σ,hσ,hcross,hpre,a,S,ha,hS,?_⟩
  let v := PrecisionReturns.firstVisit H σ 0 (1/10)
  let R := (2*π*SharpOccupation.physicalArc (1/10))/(3*W/8)
  have hv : 0≤v := hσ.le.trans (PrecisionReturns.firstVisit_isLeast H σ 0 (by norm_num : (0:ℝ)<1/10)).1.1
  have hw : 0≤W := circuitHamiltonianSpectralWidth_nonneg H
  have harc := (SharpOccupation.physicalArc_spec (by norm_num : (0:ℝ)<1/10)
    ((Real.lt_sqrt (by norm_num)).mpr (by norm_num) : (1/10:ℝ)<sqrt 2)).1.1
  have hR : 0≤R := div_nonneg (mul_nonneg two_pi_pos.le harc.le) (by positivity)
  have hall (i) : |E a-E i|≤W := by
    change |E a-E i|≤Finset.univ.sup' univ_nonempty E-Finset.univ.inf' univ_nonempty E
    exact abs_le.mpr ⟨by linarith only [inf'_le E (mem_univ a),le_sup' E (mem_univ i)],
      sub_le_sub (le_sup' E (mem_univ a)) (inf'_le E (mem_univ i))⟩
  simpa only [add_sub_cancel] using synchronized_detuning E (hi k).injective a S ha hall hv hR z hz hdate

#print axioms gaussian_original_synchronized_detuning
#print axioms synchronized_detuning
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
