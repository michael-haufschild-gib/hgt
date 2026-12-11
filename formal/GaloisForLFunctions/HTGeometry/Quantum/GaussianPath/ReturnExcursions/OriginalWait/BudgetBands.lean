import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.RelativeMultiplicity.PhysicalContacts.StrictDistances
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.ReplicaOrders.CrossingDeadline
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.FirstGate.Occupation

/-! # Distinct complexity bands in the original excursion at physical error

A budget that squares at each step, with a linear prefactor in the chain
length, absorbs the correction to the maximal singular space of any fit.
Each intervening band contains a time interval before the smaller budget's
first return. The same band has positive lower time density.
-/

open Set Filter MeasureTheory Topology
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait
open PrecisionReturns SpectralJets.SelectedDates.RelativeMultiplicity SharpOccupation
noncomputable section

/-- The successive gate budgets satisfy b₀ = B and bᵢ₊₁ = B bᵢ². -/
def recordBudget (B i : ℕ) : ℕ := B^(2^(i+1)-1)

private theorem next_budget (B i : ℕ) :
    recordBudget B (i+1) = B*(recordBudget B i)^2 := by
  have hp : 0 < 2^(i+1) := pow_pos (by decide) _
  have he : 2^(i+1+1)-1 = 1+(2^(i+1)-1)*2 := by rw [pow_succ]; omega
  unfold recordBudget
  rw [he,pow_add,pow_one,pow_mul]

private theorem correction_le {K B s : ℕ} (hB : 4096*(K+1) ≤ B) (hs : 1 ≤ s) :
    correctionBudget K s ≤ B*s^2 := by
  have hsq := Nat.pow_le_pow_left (by omega : 32*s+6 ≤ 38*s) 2
  have hmul := Nat.mul_le_mul_right (2*K+1) hsq
  have hs' : s ≤ s^2 := by simpa only [sq,mul_one] using Nat.mul_le_mul_left s hs
  have hc : 1+38^2*(2*K+1) ≤ B := by
    apply le_trans _ hB
    nlinarith only [Nat.zero_le K]
  calc
    correctionBudget K s ≤ s^2+(38*s)^2*(2*K+1) := Nat.add_le_add hs' hmul
    _ = (1+38^2*(2*K+1))*s^2 := by ring
    _ ≤ B*s^2 := Nat.mul_le_mul_right _ hc

private theorem distance_antitone {K : ℕ} (H : selfAdjoint (SharpOccupation.Register K)) (t : ℝ)
    {s j : ℕ} (h : s ≤ j) : orbitCircuitDistance H j t ≤ orbitCircuitDistance H s t := by
  obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist
    (unitaryEvolution H.val t) s (orbitCircuitDistance H s t)).mpr le_rfl
  exact (hasProjectiveCircuitApproximation_iff_infDist ..).mp ⟨z,hz,C,hC.trans h,hfit⟩

/-- On the same frozen prefix, simultaneously at all errors below 9/80,
every indicated gate band occurs on an interval ending at the first visit to its smaller budget.
Its lower density is positive from every fixed observation origin. There
are at least floor(log₂(1+floor(log_B P))) distinct smaller-budget dates. -/
theorem gaussian_original_return_bands :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (SharpOccupation.Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let P := nearHilbertContinuousCircuitBudget K
      let σ := Iterated.crossing H P 0
      ∀ ε ∈ Ioo (0:ℝ) (9/80), ∀ B : ℕ, 4096*(K+1) ≤ B →
        let q := Nat.log 2 (Nat.log B P + 1)
        let b := recordBudget B
        let v (i : ℕ) := firstVisit H σ (b i) ε
        ∀ i < q, b i ≤ P ∧ (∀ s ≤ B, v i ≤ firstVisit H σ s ε) ∧ v (i+1) < v i ∧
          (∃ a ∈ Ico σ (v i), ∀ t ∈ Ioo a (v i),
            orbitCircuitDistance H (b (i+1)) t < ε ∧ ε < orbitCircuitDistance H (b i) t) ∧
          ∃ c > (0:ℝ), ∀ A : ℝ, ∀ᶠ T : ℝ in atTop,
            c < volume.real ((visitSet H (b (i+1)) ε \
              visitSet H (b i) ε) ∩ Icc A T)/(T-A) := by
  obtain ⟨_,_,hcross⟩ := SpectralFilling.ReplicaOrders.gaussian_replica_crossing_deadline
  filter_upwards [hcross,gaussian_compact_budget_improvement,
    gaussian_path_all_prefixes_maximally_projective] with ω hcross himprove hgen
  filter_upwards [hcross] with k hk
  intro K u H P σ ε hε B hB q b v i hi
  have hP : P ≠ 0 := by
    intro h
    simp [q,h] at hi
  have hB₀ : 0 < B := by omega
  have hn : 2^(i+1) ≤ Nat.log B P+1 :=
    (Nat.pow_le_pow_right (by decide) (show i+1 ≤ q by omega)).trans
      (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
  have hs : b i ≤ P := (Nat.pow_le_pow_right hB₀ (show 2^(i+1)-1 ≤ Nat.log B P by omega)).trans
    (Nat.pow_log_le_self B hP)
  have hbase : B ≤ b i := by
    change B ≤ B^(2^(i+1)-1)
    have hx : 2 ≤ 2^(i+1) := (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i+1 by omega))
    simpa only [pow_one] using Nat.pow_le_pow_right hB₀ (show 1 ≤ 2^(i+1)-1 by omega)
  have hcost : correctionBudget K (b i) ≤ b (i+1) := by
    rw [show b (i+1)=B*(b i)^2 from next_budget B i]
    exact correction_le hB (show 1 ≤ b i from pow_pos hB₀ _)
  have hden : P*(64*(K+1)) ≤ 2^K := Nat.div_mul_le_self ..
  have h64 : P*64 ≤ 2^K := (Nat.mul_le_mul_left P (show 64 ≤ 64*(K+1) by omega)).trans hden
  have hdim : 16*b i+3 < 2^K := by omega
  have hc := (hk 0).1.1
  change 0≤σ ∧ 9/80 ≤ orbitCircuitDistance H P σ at hc
  have he := hε.1
  have hσ : ε < orbitCircuitDistance H (b i) σ :=
    hε.2.trans_le (hc.2.trans (distance_antitone H σ hs))
  have hv := firstVisit_isLeast H σ (b i) he
  have hcheap : orbitCircuitDistance H (b i) (v i) ≤ ε :=
    (hasProjectiveCircuitApproximation_iff_infDist ..).mp hv.1.2
  have hσv : σ < v i := hv.1.1.lt_of_ne fun eq => hσ.not_ge (eq.symm ▸ hcheap)
  have hvpos := hc.1.trans_lt hσv
  obtain ⟨δ,hδ,hgain⟩ := himprove k (b i) hdim {v i} isCompact_singleton
    (by simpa only [mem_singleton_iff] using hvpos.ne)
  have hsmall : orbitCircuitDistance H (b (i+1)) (v i) < ε :=
    (distance_antitone H (v i) hcost).trans_lt
      ((lt_add_of_pos_right _ hδ).trans_le ((hgain _ (mem_singleton _)).trans hcheap))
  have hh : ∀ᶠ t in 𝓝[<] (v i), orbitCircuitDistance H (b (i+1)) t < ε ∧
      ε < orbitCircuitDistance H (b i) t := by
    have hnear := (orbitCircuitDistance_lipschitz H (b (i+1))).continuous.continuousAt.eventually_lt
      continuousAt_const hsmall
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
      (lt_mem_nhds hσv).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ha hb
    exact ⟨ht,lt_of_not_ge fun h => hb.not_ge (hv.2
      ⟨ha.le,(hasProjectiveCircuitApproximation_iff_infDist ..).mpr h⟩)⟩
  obtain ⟨a,ha,hwindow⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh
  obtain ⟨t,ht,htv⟩ := exists_between (max_lt ha hσv)
  have hpair := hwindow (show t∈Ioo a (v i) from ⟨(le_max_left ..).trans_lt ht,htv⟩)
  have hbefore (s : ℕ) (hsb : s ≤ B) : v i ≤ firstVisit H σ s ε := by
    obtain ⟨ha,z,hz,C,hC,hfit⟩ := (firstVisit_isLeast H σ s he).1
    exact hv.2 ⟨ha,z,hz,C,hC.trans (hsb.trans hbase),hfit⟩
  refine ⟨hs,hbefore,((firstVisit_isLeast H σ (b (i+1)) he).2
    ⟨((le_max_right ..).trans_lt ht).le,(hasProjectiveCircuitApproximation_iff_infDist ..).mpr hpair.1.le⟩).trans_lt htv,
    ⟨max a σ,⟨le_max_right ..,max_lt ha hσv⟩,fun _ hu => hwindow ⟨(le_max_left ..).trans_lt hu.1,hu.2⟩⟩,?_⟩
  apply FirstGate.translated_strict_window H (hgen k) he _ hpair.1 hpair.2
  apply hε.2.trans
  nlinarith only [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

#print axioms gaussian_original_return_bands
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait
