import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.BoundedCorrections.ReturnWindows.Transport
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.BoundedCorrections.ReturnWindows.DistinctPhases
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.ReplicaOrders.CrossingDeadline

/-! # First-return separation or edge crowding at physical error one tenth -/

open Filter Real MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
open PrecisionReturns PhaseBoundary.FiniteCertificates.BudgetComparisons SpectralFilling.ReplicaOrders
noncomputable section

private theorem correction_and_simulation_cost : ∀ᶠ K : ℕ in atTop,
    ∀ r ≤ 2^(K/16), (r^2+1)*(2*K+1)+⌊(2:ℝ)^((1/8:ℝ)*(K:ℝ))⌋₊ ≤ 2^(K/5) := by
  filter_upwards [LocalPatches.binary_compiler_envelope (γ:=1/8) (α:=1/6) (by norm_num)
    (by norm_num),eventually_ge_atTop 30] with K henv hK
  intro r hr
  let T := (2:ℝ)^((1/8:ℝ)*(K:ℝ))
  have hT : 0≤T := by dsimp only [T]; positivity
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast (show 1≤K by omega)
  have hr2 : (r:ℝ)^2 ≤ T := by
    have hh := Nat.pow_le_pow_left hr 2
    rw [←pow_mul] at hh
    have hn : 2*(K/16)*8 ≤ K := by omega
    have hc : (2:ℝ)*((K/16:ℕ):ℝ)*8 ≤ K := by exact_mod_cast hn
    calc _ ≤ (2:ℝ)^((K/16)*2) := by exact_mod_cast hh
         _ ≤ T := by
           rw [←rpow_natCast]
           apply rpow_le_rpow_of_exponent_le (by norm_num)
           push_cast
           linarith only [hc]
  have hfactor : (4:ℝ) ≤ 2^(5*K.sqrt+17) :=
    (by norm_num : (4:ℝ)≤2^2).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hpay : ((r:ℝ)^2+1)*(2*(K:ℝ)+1)+⌊T⌋₊ ≤ (K:ℝ)*(1+T)*4 := by
    have h₁ := mul_le_mul_of_nonneg_right (add_le_add_right hr2 1) (by positivity : 0≤2*(K:ℝ)+1)
    have h₂ := mul_nonneg (sub_nonneg.mpr hK1) (add_nonneg hT zero_le_one)
    nlinarith only [h₁,h₂,Nat.floor_le hT,hK1,hT]
  have hfloor : K ≤ K/5*6 := by omega
  have hscale : (2:ℝ)^((1/6:ℝ)*(K:ℝ)) ≤ (2:ℝ)^(K/5) := by
    rw [←rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (K:ℝ) ≤ ((K/5:ℕ):ℝ)*6 := by exact_mod_cast hfloor
    linarith only [h]
  have hprice := hpay.trans ((mul_le_mul_of_nonneg_left hfactor
    (mul_nonneg (Nat.cast_nonneg K) (add_nonneg zero_le_one hT))).trans (henv.trans hscale))
  exact_mod_cast hprice

/-- From the original robust crossing, either an additional block of gates
advances the first visit by the full exponential radius, or the relative
spectrum of each realizing circuit crowds the microscopic arc edges. -/
theorem gaussian_first_return_edge_alternative :
    ∃ m > 0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H := generator (pathPauliDisorderShell ω (k+1))
      let P := nearHilbertContinuousCircuitBudget K
      let σ := Iterated.crossing H P 0
      let M := 2^(K/5)
      let R := (2:ℝ)^((1/16:ℝ)*(K:ℝ))
      ∀ s, s+M≤P → let v := firstVisit H σ s (1/10)
        let U := unitaryEvolution H.val v
        firstVisit H σ (s+M) (1/10)+R ≤ v ∨
          ∀ (C : TwoQubitCircuit K) (z : ℂ), C.gateCount≤s → ‖z‖=1 → ‖U-z • C.eval.val‖≤1/10 →
            ∃ (V : unitary (Matrix (Fin K → Bool) (Fin K → Bool) ℂ)) (u : (Fin K → Bool) → ℂ),
              (∀ i, ‖u i‖=1) ∧ star V.val*(U*star (z • C.eval.val))*V.val=diagonal u ∧
                let S := edgeLevels u (returnEdgeWidth K m)
                2^(K/16)<S.card ∧ S.card≤(C.gateCount*16+3)*(S.image u).card := by
  obtain ⟨m,hm,hwin⟩ := gaussian_relative_edge_windows (1/16) (1/8) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_,_,hcross⟩ := gaussian_replica_crossing_deadline
  refine ⟨m,hm,?_⟩
  filter_upwards [hwin,hcross,gaussian_distinct_relative_phases] with ω hw hx hd
  filter_upwards [hw,hx,(tendsto_add_atTop_nat 3).eventually correction_and_simulation_cost] with k hw hx hcost
  intro K H P σ M R s hs v U
  by_cases hg : firstVisit H σ (s+M) (1/10)+R ≤ v
  · exact Or.inl hg
  apply Or.inr
  intro C z hC hz hfit
  obtain ⟨V,u,hu,hV,hW⟩ := hw v C z hz hfit
  have he : (0:ℝ)<1/10 := by norm_num
  have hv : σ≤v := (firstVisit_isLeast H σ s he).1.1
  have hc := (hx 0).1.1
  change 0≤σ ∧ 9/80 ≤ orbitCircuitDistance H P σ at hc
  have hvpos : 0<v := by
    apply hc.1.trans_lt
    apply lt_of_le_of_ne hv
    intro heq
    have hnear : orbitCircuitDistance H P v ≤ 1/10 :=
      (hasProjectiveCircuitApproximation_iff_infDist ..).mp ⟨z,hz,C,hC.trans (by omega),hfit⟩
    rw [←heq] at hnear
    linarith only [hc.2,hnear]
  refine ⟨V,u,hu,hV,?_,hd k v hvpos.ne' C z hz V u hV _⟩
  by_contra! hsmall
  have hB := hcost _ hsmall
  have window (t : ℝ) (ht : |t-v|≤R) :
      HasProjectiveCircuitApproximation K (1/10) (s+M) (unitaryEvolution H.val t) :=
    LocalPatches.approx_enlarge (hW t ht) le_rfl (by dsimp only [M]; omega)
  have hR : 0≤R := by dsimp only [R]; positivity
  have hleft : σ≤v-R := by
    by_contra! h
    have hσ := window σ (abs_sub_le_iff.mpr ⟨by linarith only [hv,hR],by linarith only [h]⟩)
    have hnear := (hasProjectiveCircuitApproximation_iff_infDist ..).mp (LocalPatches.approx_enlarge hσ le_rfl hs)
    linarith only [hnear,hc.2]
  have ht := window (v-R) (abs_sub_le_iff.mpr ⟨by linarith only [hR],by linarith⟩)
  have hfirst := (firstVisit_isLeast H σ (s+M) he).2 ⟨hleft,ht⟩
  exact hg (by linarith only [hfirst])

#print axioms gaussian_first_return_edge_alternative
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
