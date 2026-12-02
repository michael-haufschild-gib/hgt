import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.PrescribedDelays.AngularData.Widths.Capacity
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.PhysicalHorizon
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.PrescribedDelays.WindowPrice

/-! # Isolated observation windows following the first physical crossing -/

open MeasureTheory Filter Set Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.PrescribedDelays
open PrescribedTimes ShortWindows LocalPatches.RampWindows.SparseReadings BlockDilations.AdaptiveCuts
open private aggregateSeamHorizon_le_sq from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.PhysicalHorizon
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

/-- Following the original crossing, each observation window costs its
width plus one inverse-size cluster. The bound is uniform over its
delay and may be conditioned on any set of Gaussian directions. -/
theorem gaussian_crossing_width_price :
    ∃ c>0, ∃ C>0, ∃ B : ℕ→Set PathPauliDisorder, (∀ k, MeasurableSet (B k)) ∧
      (∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, ω∉B k) ∧
      ∀ᶠ k : ℕ in atTop, let K : ℝ := (k+3:ℕ)
        ∀ D : Set (PrefixIndex (k+1)→ℝ), MeasurableSet D →
          (∀ x (u : ℝ), 0<u → u • x∈D → x∈D) → ∀ T≥(0:ℝ), ∀ w≥(0:ℝ),
          pathPauliDisorderLaw.real ((crossingWindow k c T w \ B k)∩prefixPoint k ⁻¹' D)≤
            (C*(1/K+w)/aggregateSeamHorizon K)*pathPauliDisorderLaw.real (prefixPoint k ⁻¹' D) := by
  obtain ⟨κ,hκ,A,hA,δ,hδ,hfloor⟩ := gaussian_aggregate_gate_floor
  let c := min (κ/2) 1
  let d := min δ (1/16)
  have hc : 0<c := lt_min (half_pos hκ) zero_lt_one
  have hd : 0<d := lt_min hδ (by norm_num)
  let N (k : ℕ) : ℝ := (k+3:ℕ)
  let Q (k : ℕ) := aggregateSeamHorizon (N k)
  let P (k : ℕ) := nearHilbertContinuousCircuitBudget (k+3)
  let s (k : ℕ) := ⌊c*N k⌋₊
  let L (k : ℕ) := prefixPoint k ⁻¹' cheapLag (k+1) (s k) (A/N k) (d*Q k)
  let B (k : ℕ) := L k∪crossingWindow k c 0 (2*(N k)^3)
  let C := max 1 (8*exp 1*(A+2)/d)
  have hC : 1≤C := le_max_left ..
  have hL k : MeasurableSet (L k) := (measurable_cheapLag ..).preimage
    (gaussian_pauli_prefix_coordinates_law (k+1)).measurable
  have hK (k : ℕ) : 1<N k := by dsimp only [N]; exact_mod_cast (by omega : 1<k+3)
  have hQ (k : ℕ) : 0<Q k := div_pos (rpow_pos_of_pos (zero_lt_one.trans (hK k)) _)
    (rpow_pos_of_pos (log_pos (hK k)) _)
  refine ⟨c,hc,C,zero_lt_one.trans_le hC,B,fun k => (hL k).union (measurable_crossingWindow ..),?_,?_⟩
  · have hhalf : ∀ᶠ k : ℕ in atTop, k+3≤P k/2 := by
      simpa only [P,pow_one] using (tendsto_add_atTop_nat 3).eventually
        (Iterated.eventually_half_budget (SharpOccupation.polynomial_subcritical 1))
    filter_upwards [hfloor,initial_cubic_window] with ω hf hi
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hf,hi,hhalf] with k hk hinit hsize
    have hn := zero_lt_one.trans (hK k)
    have hs : (s k:ℝ)≤c*N k := Nat.floor_le (mul_nonneg hc.le hn.le)
    have hsκ := hs.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hn.le)
    have hsN : (s k:ℝ)≤N k := hs.trans (mul_le_of_le_one_left hn.le (min_le_right ..))
    rintro (⟨t,ht,htc⟩|h)
    · have ht₀ := (div_pos hA hn).le.trans ht.1
      have hfit := (hasProjectiveCircuitApproximation_iff_infDist _ _ _).mpr htc
      rw [show numberedGenerator (k+1) (prefixPoint k ω)=pathHamiltonian (pathPauliDisorderShell ω (k+1))
        from numberedGenerator_shell _] at hfit
      have ht' := ht.2.trans (mul_le_mul_of_nonneg_right (min_le_left δ (1/16:ℝ)) (hQ k).le)
      have hz := hk t (by rw [abs_of_nonneg ht₀,mul_comm]; exact (div_le_iff₀ hn).mp ht.1)
        (by rwa [abs_of_nonneg ht₀]) (s k+s k) hfit
      change κ*N k<((s k+s k:ℕ):ℝ) at hz
      rw [Nat.cast_add] at hz
      change (s k:ℝ)≤κ/2*N k at hsκ
      linarith only [hz,hsκ]
    · exact hinit (s k) ((Nat.cast_le.mp hsN).trans hsize) h
  filter_upwards [(tendsto_add_atTop_nat 3).eventually (aggregateSeamHorizon_le_sq (δ:=1) le_rfl)] with k hbound
  intro K D hD hdir T hT w hw
  have hk : 0<K := zero_lt_one.trans (hK k)
  have hq : Q k≤K^2 := by simpa only [one_mul] using hbound
  let F := (crossingWindow k c T w \ B k)∩prefixPoint k ⁻¹' D
  let M := pathPauliDisorderLaw.real (prefixPoint k ⁻¹' D)
  have hM : 0≤M := measureReal_nonneg
  have hnum : 0≤1/K+w := add_nonneg (one_div_pos.mpr hk).le hw
  by_cases hearly : T≤K^3
  · by_cases hwide : K^3≤w
    · have h₁ : 1≤C*(1/K+w)/Q k := (le_div_iff₀ (hQ k)).mpr (by
        rw [one_mul]
        calc
          Q k ≤ K^2 := hq
          _ ≤ K^3 := pow_le_pow_right₀ (hK k).le (by decide : 2≤3)
          _ ≤ w := hwide
          _ ≤ 1/K+w := le_add_of_nonneg_left (one_div_pos.mpr hk).le
          _ ≤ C*(1/K+w) := le_mul_of_one_le_left hnum hC)
      have hf : F⊆prefixPoint k ⁻¹' D := fun _ hx => hx.2
      exact (measureReal_mono hf).trans (le_mul_of_one_le_left hM h₁)
    · have hz : F=∅ := eq_empty_iff_forall_notMem.mpr (by
        rintro ω ⟨⟨⟨t,ht,hfit⟩,hout⟩,_⟩
        apply hout
        right
        refine ⟨t,⟨?_,?_⟩,hfit⟩
        · change _+0≤t
          rw [add_zero]
          exact (le_add_of_nonneg_right hT).trans ht.1
        · change t≤_+0+2*K^3
          rw [add_zero]
          linarith only [ht.2,hearly,lt_of_not_ge hwide])
      change pathPauliDisorderLaw.real F≤_
      rw [hz,measureReal_empty]
      exact mul_nonneg (div_nonneg (mul_nonneg (zero_le_one.trans hC) hnum) (hQ k).le) hM
  · have hf : F⊆prefixPoint k ⁻¹' ((visit (k+1) (s k) (some (P k)) T w \
        cheapLag (k+1) (s k) (A/K) (d*Q k))∩D) := by
      rintro ω ⟨⟨⟨v,hv,hfit⟩,hout⟩,hω⟩
      exact ⟨⟨⟨v,hv,hfit.trans (by norm_num : (1/10:ℝ)≤1/8)⟩,fun hl => hout (Or.inl hl)⟩,hω⟩
    have ht := (pow_pos hk 3).trans_le (le_of_not_ge hearly)
    have hm := angular_width_price (k:=k) (s:=s k) (some (P k)) D hD hdir
      (div_pos hA hk) (mul_pos hd (hQ k)) ht hw
    have hb : d*Q k/2≤T/(16*K) := (le_div_iff₀ (by positivity)).mpr (by
      have h := mul_le_mul (min_le_right δ (1/16:ℝ)) hq (hQ k).le (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right h hk.le,lt_of_not_ge hearly,pow_pos hk 3])
    change _ ≤ (2*exp 1*(2*(A/K)+4*w)/min (d*Q k/2) (T/(16*K)))*M at hm
    rw [min_eq_left hb] at hm
    apply (measureReal_mono hf).trans (hm.trans (mul_le_mul_of_nonneg_right _ hM))
    have hn : 2*(A/K)+4*w≤2*(A+2)*(1/K+w) := by
      have hinv := one_div_pos.mpr hk
      nlinarith only [hinv,hw,mul_nonneg hA.le hw,show A/K=A*(1/K) by ring]
    calc
      _ = (4*exp 1/d)*(2*(A/K)+4*w)/Q k := by
        field_simp [hd.ne', (hQ k).ne']
        ring
      _ ≤ (4*exp 1/d)*(2*(A+2)*(1/K+w))/Q k := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (hQ k).le
      _ = (8*exp 1*(A+2)/d)*(1/K+w)/Q k := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hnum) (hQ k).le

#print axioms gaussian_crossing_width_price
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.PrescribedDelays
