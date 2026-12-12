import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Local
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.PhysicalDates

/-! # The cost of an exceptional base Hamiltonian -/

open Matrix Finset MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
open Dephasing.PairedFields IsospectralFrames
noncomputable section
open scoped Matrix.Norms.L2Operator ENNReal

theorem field_count (n : ℕ) :
    (Fintype.card (PathLabel n):ℝ) ≤ 12*((n+2:ℕ):ℝ) := by
  have h : Fintype.card (PathLabel n) ≤ 12*(n+2) := by
    simp only [PathLabel,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  exact_mod_cast h

theorem norm_price (n : ℕ) :
    (fieldLaw n).real {x | ((n+2:ℕ):ℝ)^2 < ‖(generator x).val‖} ≤
      144*(1/((n+2:ℕ):ℝ)^2) := by
  let m : ℝ := Fintype.card (PathLabel n)
  let K : ℝ := (n+2:ℕ)
  let Q (x : Coeff n) := ∑ i, (x i)^2
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hK : 0 < K := by unfold K; positivity
  have hp (i : PathLabel n) := measurePreserving_eval (fun _ : PathLabel n => gaussianReal 0 1) i
  have hi (i : PathLabel n) : Integrable (fun x : Coeff n => (x i)^2) (fieldLaw n) :=
    (hp i).integrable_comp_of_integrable (gaussianZero_integrable_nat_pow 1 2)
  have hQi : Integrable Q (fieldLaw n) := integrable_finsetSum _ fun i _ => hi i
  have hQ : (∫ x, Q x ∂fieldLaw n) = m := by
    change (∫ x : Coeff n, ∑ i, (x i)^2 ∂fieldLaw n)=m
    rw [integral_finsetSum univ (fun i _ => hi i)]
    have h (i : PathLabel n) : (∫ x : Coeff n, (x i)^2 ∂fieldLaw n)=1 := by
      have ht := integral_map (μ:=fieldLaw n) (hp i).measurable.aemeasurable
        (f:=fun z : ℝ => z^2) (by fun_prop)
      rw [(hp i).map_eq,gaussianZero_integral_sq] at ht
      exact ht.symm
    simp only [h,sum_const,card_univ,nsmul_eq_mul,mul_one,m]
  have hsub : {x : Coeff n | K^2 < ‖(generator x).val‖} ⊆ {x | K^4/m ≤ Q x} := by
    intro x hx
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ K^2)
      (le_trans (show K^2 ≤ ‖(generator x).val‖ from le_of_lt hx)
        (norm_pathHamiltonian_le (WithLp.toLp 2 x))) 2
    rw [mul_pow,Real.sq_sqrt hm.le,EuclideanSpace.real_norm_sq_eq,←pow_mul] at h
    exact (div_le_iff₀' hm).mpr h
  have hpos : 0 ≤ᵐ[fieldLaw n] Q := ae_of_all _ fun x => sum_nonneg fun _ _ => sq_nonneg _
  have h := mul_meas_ge_le_integral_of_nonneg hpos hQi (K^4/m)
  rw [hQ] at h
  apply (measureReal_mono hsub).trans
  apply le_of_mul_le_mul_left _ (show 0 < K^4/m by positivity)
  apply h.trans
  change m ≤ K^4/m * (144*(1/K^2))
  have hm' : m ≤ 12*K := field_count n
  field_simp
  nlinarith only [pow_le_pow_left₀ hm.le hm' 2]

def regular (n : ℕ) (x : Coeff n) : Prop :=
  let y := fun i => x (pathCoeffEquiv n i)
  y ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (n+2)) ∧
    large n y ∧ ‖(generator x).val‖ ≤ ((n+2:ℕ):ℝ)^2

theorem regular_price (k : ℕ) :
    (fieldLaw (k+1)).real {x | ¬regular (k+1) x} ≤
      146*(1/((k+3:ℕ):ℝ)^2) := by
  let n := k+1
  let K : ℝ := (k+3:ℕ)
  let F := fun x : Coeff n => fun i => x (pathCoeffEquiv n i)
  let B := simpleEnsembleLocus (chainPauliFin_isHermitian (n+2))
  have hs : (fieldLaw n).real (F ⁻¹' Bᶜ) = 0 := by
    have hm : MeasurableSet (F ⁻¹' Bᶜ) :=
      (isOpen_simpleEnsembleLocus _).measurableSet.compl.preimage
        (measurable_pi_lambda _ fun i => measurable_pi_apply _)
    have hn : pathPauliDisorderLaw (sample k ⁻¹' Bᶜ) = 0 :=
      ae_iff.mp (simple_prefix.mono fun _ h => h k)
    rw [Measure.real,←(BlockDilations.prefix_measure n).measure_preimage hm.nullMeasurableSet]
    exact (congrArg ENNReal.toReal hn).trans ENNReal.toReal_zero
  have hd : (fieldLaw n).real (F ⁻¹' {y | ¬large n y}) ≤ 2*(1/K^2) := by
    have hF : MeasurePreserving F (fieldLaw n)
        (Measure.pi fun _ : Coordinates (n+2) => gaussianReal 0 1) := by
      let e := (pathCoeffEquiv n).symm
      have hp := measurePreserving_piCongrLeft (fun _ : Coordinates (n+2) => gaussianReal 0 1) e
      convert hp using 1
      funext x i
      obtain ⟨j,rfl⟩ := e.surjective i
      simp only [F,MeasurableEquiv.piCongrLeft_apply_apply,e,Equiv.apply_symm_apply]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    apply (Measure.le_map_apply hF.measurable.aemeasurable _).trans
    rw [hF.map_eq]
    exact failure n
  have hsub : {x | ¬regular n x} ⊆ (F ⁻¹' Bᶜ) ∪ (F ⁻¹' {y | ¬large n y}) ∪
      {x : Coeff n | K^2 < ‖(generator x).val‖} := by
    intro x hx
    by_cases hi : F x ∈ B
    · by_cases hl : large n (F x)
      · exact Or.inr (lt_of_not_ge fun he => hx ⟨hi,hl,he⟩)
      · exact Or.inl (Or.inr hl)
    · exact Or.inl (Or.inl hi)
  apply (measureReal_mono hsub).trans ((measureReal_union_le ..).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add hs.le hd)) (norm_price n) |>.trans ?_))
  change 0 + 2*(1/K^2) + 144*(1/K^2) ≤ 146*(1/K^2)
  exact le_of_eq (by ring)

#print axioms regular_price
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
