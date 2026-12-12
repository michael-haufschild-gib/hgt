import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Orbit.Scale
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Polar.Mass
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Base

/-! # Linear-size sections of the onsite response at exponential resolution

The degree gain from the longitudinal factorials cancels the
linear spectral radius in Cauchy–Binet. Conditioning loses only a
fixed number of bits per site. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
noncomputable section
open FiniteDates
open MeasureTheory ProbabilityTheory Filter Polar Dephasing.PairedFields
open scoped Matrix.Norms.L2Operator ENNReal
variable {n : ℕ}

private theorem target_price : 1/(2:ℝ)^78 ≤ target/4 := by
  have h₁ : (1:ℝ)/2^6 ≤ 1/9/4 := by norm_num
  rw [target,mul_div_right_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (by positivity :
    0 ≤ ((1/2:ℝ)^24)^3))
  rw [←pow_mul,div_pow,one_pow,div_mul_div_comm,one_mul,←pow_add]

theorem base_price : 1/(2:ℝ)^20160 ≤ floorBase := by
  have h₀ : (40000:ℝ) ≤ 2^16 := by norm_num
  have hd : (4:ℝ)^210*40000^209 ≤ 2^(2*210+16*209) := by
    rw [pow_add,pow_mul,pow_mul (2:ℝ) 16]
    exact mul_le_mul (by rw [show (4:ℝ)=2^2 by norm_num])
      (pow_le_pow_left₀ (by norm_num) h₀ _) (by positivity) (by positivity)
  change 1/(2:ℝ)^20160 ≤ (target/4)^210 / (4^210*40000^209)
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) target_price 210)
  apply (mul_le_mul_of_nonneg_left hd (by positivity)).trans
  rw [div_pow,one_pow,←pow_mul,div_mul_eq_mul_div,one_mul,div_le_div_iff₀
    (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def prepared (n : ℕ) (x : Coeff n) : Prop :=
  let K := n+2
  let y := fun i => x (pathCoeffEquiv n i)
  y ∈ simpleEnsembleLocus (chainPauliFin_isHermitian K) ∧
    Disorder.energy y ≤ 64*(K:ℝ) ∧ (floorBase*K)^(K^2) ≤ ‖(response n y).det‖

theorem section_price :
    ∀ᶠ k : ℕ in atTop,
      (fieldLaw (k+1)).real {x | ¬prepared (k+1) x} ≤
        (147+Disorder.factor)*(1/((k+3:ℕ):ℝ)^2) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually detector_tail] with k hk
  let n := k+1
  let K := n+2
  let F (x : Coeff n) := fun i => x (pathCoeffEquiv n i)
  let μ := fieldLaw n
  let ν := Disorder.law (Coordinates K)
  let S := {x : Coordinates K → ℝ | 64*(K:ℝ) ≤ Disorder.energy x}
  let B := {x | ‖(response n x).det‖ < (floorBase*K)^(K^2)}
  have hF : MeasurePreserving F μ ν := by
    let e := (pathCoeffEquiv n).symm
    have hp := measurePreserving_piCongrLeft (fun _ : Coordinates K => gaussianReal 0 1) e
    convert hp using 1
    funext x i
    obtain ⟨l,rfl⟩ := e.surjective i
    simp only [F,MeasurableEquiv.piCongrLeft_apply_apply,e,Equiv.apply_symm_apply]
  have hp : μ.real (F ⁻¹' (S ∪ B)) ≤ ν.real (S ∪ B) := by
    have h := Measure.le_map_apply (μ:=μ) hF.measurable.aemeasurable (S ∪ B)
    rw [hF.map_eq] at h
    exact ENNReal.toReal_mono (measure_ne_top _ _) h
  have hsub : {x | ¬prepared n x} ⊆ {x | ¬regular n x} ∪ F ⁻¹' (S ∪ B) := by
    intro x hx
    by_cases h : regular n x
    · by_cases hs : F x ∈ S
      · exact Or.inr (Or.inl hs)
      exact Or.inr (Or.inr (lt_of_not_ge fun he => hx ⟨h.1,le_of_not_ge hs,he⟩))
    · exact Or.inl h
  have hp' := hp.trans ((measureReal_union_le ..).trans
    (add_le_add (Disorder.outside (by dsimp [K,n]; omega) (Polar.size n)) hk))
  apply (measureReal_mono hsub).trans ((measureReal_union_le ..).trans
    ((add_le_add (regular_price k) hp').trans ?_))
  change 146*(1/(K:ℝ)^2) + (1/(K:ℝ)^2+Disorder.factor*(1/(K:ℝ)^2)) ≤
    (147+Disorder.factor)*(1/(K:ℝ)^2)
  exact le_of_eq (by ring)

theorem select (x : Coeff n) (h : prepared n x) :
    let K := n+2
    ∃ f : Fin K → (Fin K → Bool), Function.Injective f ∧
      ∃ S : Finset (Fin K), S.card ≤ K/8 ∧ Controls (sites (WithLp.toLp 2 x) f) S (r K^8) := by
  intro K
  let y := fun i => x (pathCoeffEquiv n i)
  let p := WithLp.toLp 2 x
  obtain ⟨hi,hx,hd⟩ := h
  have hb : ‖spectralEnsembleMatrix (chainPauliFin K) y‖ ≤ 128*(K:ℝ) := by
    apply (field_bound (n:=n) (fun i => (y i:ℂ))).trans
    simp_rw [Complex.norm_real,Real.norm_eq_abs]
    apply (Disorder.mass_le y).trans
    have hn : (Fintype.card (Coordinates K):ℝ) ≤ 12*(K:ℝ) := by exact_mod_cast Polar.size n
    change Disorder.energy y ≤ 64*(K:ℝ) at hx
    linarith only [hx,hn,Nat.cast_nonneg (α:=ℝ) K]
  obtain ⟨f,hf,hA,hij⟩ := qualified y hi hb
  have hc := determinant_price (by dsimp [K]; omega : 2 ≤ K) base_price (hd.trans hf)
  have hp := r_pos K
  have hn : (gradient n y f).det ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hc)
  obtain ⟨S,hS,hcontrol⟩ := condition _ hA _ (by positivity : 0 < r K^8) hc
  obtain ⟨g,hg,he⟩ := MomentResponse.labels p hi
  refine ⟨g ∘ f,hg.comp (hij hn),S,Nat.le_of_lt_succ hS,?_⟩
  have hm : sites p (g ∘ f) = gradient n y f := by
    ext i j
    exact (he (f j) i).symm
  rw [show WithLp.toLp 2 x = p by rfl,hm]
  exact hcontrol

#print axioms base_price
#print axioms section_price
#print axioms select

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
