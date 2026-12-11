import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.PhysicalCatalogue
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.TwoPackets

/-! # Joint winding restrictions at two physical scalar contacts -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Real Filter MeasureTheory Set Finset PrescribedTimes SharpOccupation

/-- Both physical winding vectors belong to a single prescribed packet. Their
bounded integer combinations cancel calendar drift up to the scalar tolerance. -/
theorem gaussian_two_contact_packets :
    ∃ F : (n T : ℕ) → Finset (Bits (n+2)→ℤ),
      (∀ n T, let p := Fintype.card (PrefixIndex n)
        (F n T).card ≤ 2^(n+2)*(T*(1024*(p+1)*(n+2+1))+1)*(2*(n+2)*(1024*(p+1)*(T+1))+1)^p) ∧
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
        let u := pathPauliDisorderShell ω n
        let H : selfAdjoint (SharpOccupation.Register (n+2)) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
        let E := H.2.isHermitian.eigenvalues
        let d := circuitHamiltonianSpectralWidth H/(2*π)
        let r := physicalArc (1/10)
        ∀ T : ℕ, ∀ t s : ℝ, 0<t → t ≤ s → s/(2*π) ≤ T →
          t∈SharpOccupation.visitSet H 0 (1/10) → s∈SharpOccupation.visitSet H 0 (1/10) → ∀ a,
          let g := fun j => (E a-E j)/(2*π)
          ∃ P∈F n T, ∃ Q∈F n T, (∀ j, |(P j:ℝ)-t*g j| ≤ r ∧ |(Q j:ℝ)-s*g j| ≤ r) ∧
            ∀ L : ℕ, 0 < L → ∃ m l : ℤ, 0 < m ∧ m ≤ L ∧ 0 ≤ l ∧ l ≤ L ∧
              let τ := (m:ℝ)*t-(l:ℝ)*s
              let Z := fun j => m*P j-l*Q j
              |τ| ≤ s/(L+1) ∧ (∀ j, |(Z j:ℝ)-τ*g j| ≤ (m+l:ℤ)*r) ∧
              (∀ j, |(Z j:ℝ)| ≤ s/(L+1)*d+2*L*r) ∧
              (Z=0 → ∀ j, |τ| * |g j| ≤ (m+l:ℤ)*r) := by
  obtain ⟨F,hcard,hlaw⟩ := gaussian_winding_catalogues
  refine ⟨F,hcard,?_⟩
  filter_upwards [hlaw] with ω hω
  filter_upwards [hω] with n hn
  intro u H E d r T t s ht hts hT hfit hfit' a g
  have hs := ht.trans_le hts
  have hT' : t/(2*π) ≤ T := (div_le_div_of_nonneg_right hts two_pi_pos.le).trans hT
  obtain ⟨P,hP,hp⟩ := hn T t ⟨div_nonneg ht.le two_pi_pos.le,hT'⟩ hfit a
  obtain ⟨Q,hQ,hq⟩ := hn T s ⟨div_nonneg hs.le two_pi_pos.le,hT⟩ hfit' a
  have hr := (physicalArc_spec (by norm_num : (0:ℝ)<1/10)
    ((Real.lt_sqrt (by norm_num)).mpr (by norm_num) : (1/10:ℝ)<sqrt 2)).1.1
  have hd := div_nonneg (circuitHamiltonianSpectralWidth_nonneg H) two_pi_pos.le
  have hg (j) : |g j| ≤ d := by
    rw [show |g j|=|E a-E j|/(2*π) by rw [show g j=(E a-E j)/(2*π) from rfl,abs_div,abs_of_pos two_pi_pos]]
    apply div_le_div_of_nonneg_right _ two_pi_pos.le
    change |E a-E j| ≤ Finset.univ.sup' univ_nonempty E-Finset.univ.inf' univ_nonempty E
    exact abs_le.mpr ⟨by linarith only [inf'_le E (mem_univ a),le_sup' E (mem_univ j)],
      sub_le_sub (le_sup' E (mem_univ a)) (inf'_le E (mem_univ j))⟩
  have approx (j) : |(P j:ℝ)-t*g j| ≤ r ∧ |(Q j:ℝ)-s*g j| ≤ r := by
    have eqv (v : ℝ) : v*g j=v/(2*π)*(E a-E j) := by dsimp only [g]; ring
    rw [eqv,eqv,abs_sub_comm (P j:ℝ),abs_sub_comm (Q j:ℝ)]
    exact ⟨hp j,hq j⟩
  exact ⟨P,hP,Q,hQ,approx,fun _ hL => two_packets g P Q ht.le hs hts hr.le hd hg
    (fun j => (approx j).1) (fun j => (approx j).2) hL⟩

#print axioms gaussian_two_contact_packets
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
