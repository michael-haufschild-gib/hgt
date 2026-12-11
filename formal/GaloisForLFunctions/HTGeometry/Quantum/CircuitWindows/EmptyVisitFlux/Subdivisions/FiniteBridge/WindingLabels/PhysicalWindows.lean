import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.WindingLabels.WindowCount
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.WindingLabels.FirstVisits
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NoncontextualDynamics
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.Entropy

/-! # First affordable times in winding cells at every gate budget -/

open Filter MeasureTheory Finset Set
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels
open SharpOccupation
noncomputable section

private theorem turnSpeed_le_norm {K d : ℕ} (H : selfAdjoint (Register K))
    (e : (Fin K → Bool) ≃ Fin (d+1)) (j : Fin d) :
    turnSpeed (frequency H e) j ≤ ‖H.val‖ := by
  let E := H.2.isHermitian.eigenvalues
  let a := univ.inf' univ_nonempty E
  let b := univ.sup' univ_nonempty E
  have ha (i) : a≤E i := Finset.inf'_le E (mem_univ i)
  have hb (i) : E i≤b := Finset.le_sup' E (mem_univ i)
  have hgap : |E (e.symm 0)-E (e.symm j.succ)| ≤ b-a := abs_le.mpr
    ⟨by linarith only [ha (e.symm 0),hb (e.symm j.succ)],
     by linarith only [hb (e.symm 0),ha (e.symm j.succ)]⟩
  obtain ⟨_,_,hcenter⟩ := exists_optimal_scalarCenteredHamiltonian H
  have hwidth : (b-a)/2 ≤ ‖H.val‖ := by
    change circuitHamiltonianSpectralWidth H / 2 ≤ _
    simpa only [scalarCenteredHamiltonian,Complex.ofReal_zero,zero_smul,sub_zero] using hcenter 0
  apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
  change |E (e.symm 0)-E (e.symm j.succ)| ≤ ‖H.val‖*(2*Real.pi)
  have hpi : 2 ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
  linarith only [hgap,hwidth,mul_le_mul_of_nonneg_left hpi (norm_nonneg H.val)]

/-- Starting at any origin, including the first plateau crossing from identity,
every winding cell has an attained first affordable date by the same deadline.
Across all gate budgets, at most 2^(j+2K+2) of the 2^(D−1) cells qualify
by elapsed time 2^j. The unlabelled first visit is the minimum over cells. -/
theorem gaussian_first_affordable_winding_clocks :
    ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := 2^K
      let d := D-1
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let G := (2:ℝ)^(D^q)
      ∃ e : (Fin K → Bool) ≃ Fin (d+1), ∀ (a : ℝ) (s : ℕ),
        let A := affordableAfter H e a s
        let f := fun x => sInf (A x)
        (∀ x, IsLeast (A x) (f x) ∧ f x ≤ a+2*G) ∧
          PrecisionReturns.firstVisit H a s (1/10) = univ.inf' univ_nonempty f ∧
          ∀ j : ℕ, (univ.filter fun x => f x ≤ a+(2:ℝ)^j).card ≤ 2^(j+2*K+2) := by
  obtain ⟨q,hw⟩ := gaussian_first_winding_visits
  obtain ⟨C,_,hn⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
  obtain ⟨m,hm⟩ := exists_nat_gt C
  refine ⟨q,?_⟩
  filter_upwards [hw,hn] with ω hw hn
  filter_upwards [hw,(tendsto_add_atTop_nat 1).eventually hn,eventually_ge_atTop m,eventually_ge_atTop 64]
    with k hcell hnorm hmK hk
  intro K D d H G
  obtain ⟨e,hind,hf⟩ := hcell
  have hK : 64 ≤ K := by dsimp only [K]; omega
  have hC : C ≤ (K:ℝ) := hm.le.trans (by exact_mod_cast (show m≤K by dsimp only [K]; omega))
  have hsq : K^2 ≤ D := by
    have h := ReturnExcursions.dimension_dominates_speed hK
    dsimp only [D]
    nlinarith only [h,Nat.zero_le K,Nat.zero_le (K^2)]
  have hnD : ‖H.val‖ ≤ (D:ℝ) := calc
    _ ≤ C*(K:ℝ) := hnorm
    _ ≤ (K:ℝ)^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg K)
    _ ≤ _ := by exact_mod_cast hsq
  let w := frequency H e
  have htot : (∑ j, turnSpeed w j) ≤ (D:ℝ)^2 := calc
    _ ≤ ∑ _j : Fin d, (D:ℝ) := Finset.sum_le_sum fun j _ => (turnSpeed_le_norm H e j).trans hnD
    _ = (d:ℝ)*(D:ℝ) := by simp
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right
                  (by exact_mod_cast Nat.sub_le D 1) (Nat.cast_nonneg D)
  refine ⟨e,?_⟩
  intro a s A f
  obtain ⟨hmin,hv⟩ := hf a s
  refine ⟨hmin,hv,?_⟩
  intro j
  have hsub : (univ.filter fun x => f x ≤ a+(2:ℝ)^j) ⊆ windowLabels w a ((2:ℝ)^j) := by
    intro x hx
    have hmem := (hmin x).1.1
    exact mem_filter.mpr ⟨mem_univ _,f x,⟨hmem.1,(mem_filter.mp hx).2⟩,hmem.2.1⟩
  let N := (2:ℕ)^(j+2*K)
  have hN : (N:ℝ)=(2:ℝ)^j*(D:ℝ)^2 := by
    dsimp only [N,D]
    push_cast
    rw [pow_add,show 2*K=K*2 by omega,pow_mul]
  have hceil : ⌈(2:ℝ)^j*∑ i,turnSpeed w i⌉₊ ≤ N := Nat.ceil_le.mpr
    ((mul_le_mul_of_nonneg_left htot (by positivity)).trans hN.ge)
  have hdN : d ≤ N := (Nat.sub_le D 1).trans
    (Nat.pow_le_pow_right (by decide) (show K ≤ j+2*K by omega))
  have hpos : 0<N := Nat.two_pow_pos _
  have hcard := (Finset.card_le_card hsub).trans (windowLabels_card w hind a ((2:ℝ)^j))
  rw [pow_add (2:ℕ) (j+2*K) 2]
  change _ ≤ N*4
  apply hcard.trans
  change ⌈(2:ℝ)^j*∑ i,turnSpeed w i⌉₊ + d + 2 ≤ N*4
  omega

#print axioms gaussian_first_affordable_winding_clocks
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels
