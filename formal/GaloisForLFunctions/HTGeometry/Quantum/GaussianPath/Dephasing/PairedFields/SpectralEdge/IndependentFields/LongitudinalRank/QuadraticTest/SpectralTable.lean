import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.CubicTrace
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.MaskedMoments
import GaloisForLFunctions.HTGeometry.RankEnergyPowerSum
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses.Observables

/-! # A physical onsite response measured by a trimmed spectral table -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
open ClockAdjustment FirstGate.ResponseWeights
noncomputable section

private theorem table_entry {I : Type*} [Fintype I] [DecidableEq I] (E f : I→ℝ) (R : ℝ) (i : Fin 3) :
    moments (fun j => E j/R) f univ i =
      ((∑ j, E j^i.val*f j)/R^i.val)/(Fintype.card I:ℝ) := by
  simp only [moments,div_pow,div_mul_eq_mul_div,←sum_div]

private theorem table_energy {I : Type*} [Fintype I] [DecidableEq I] (E : I→ℝ) (R : ℝ) (i : Fin 3) :
    moments (fun j => E j/R) (fun j => E j/R) univ i =
      ((∑ j, E j^(i.val+1))/R^(i.val+1))/(Fintype.card I:ℝ) := by
  rw [table_entry]
  have he (j : I) : E j^i.val*(E j/R)=E j^(i.val+1)/R := by rw [←mul_div_assoc,pow_succ]
  simp only [he,←sum_div]
  apply congrArg (·/(Fintype.card I:ℝ))
  rw [div_div,mul_comm R (R^i.val),←pow_succ]

private theorem table_identity {n : ℕ} (h : Coeff n) (q : PathLabel n) (R : ℝ) (hR : 0<R) :
    let E := (generator h).2.isHermitian.eigenvalues
    let x := fun j => E j/R
    let z := localMean (WithLp.toLp 2 h) q
    minor (moments x 1 univ) (moments x x univ) (moments x z univ) =
      fieldTest h q/((2:ℝ)^(n+2)*R^4) := by
  intro E x z
  let D := (2:ℝ)^(n+2)
  have hD : 0<D := pow_pos (by norm_num) _
  have hc : (Fintype.card (Fin (n+2)→Bool):ℝ)=D := by
    simp only [D,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨hE,h₂⟩ := FluxOccupation.path_spectral_moments (WithLp.toLp 2 h)
  change (∑ j, E j)=0 at hE
  have hE₂ : (∑ j, E j^2)=D*(∑ l, h l^2) := by
    change (∑ j, E j^2)=((2^(n+2):ℕ):ℝ)*(∑ l, h l^2) at h₂
    simpa only [Nat.cast_pow,Nat.cast_ofNat,D] using h₂
  have hE₃ : (∑ j, E j^3)=cubicTrace h := by
    have hh := congrArg Complex.re (trace_pow_eq_sum_eigenvalues_pow (generator h).2.isHermitian 3)
    simpa only [cubicTrace,Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re] using hh.symm
  have ha : moments x 1 univ 0=1 := by
    rw [table_entry]
    simp only [Fin.val_zero,pow_zero,Pi.one_apply,sum_const,card_univ,nsmul_eq_mul,
      mul_one,div_one,hc,div_self hD.ne']
  have hb : moments x x univ 0=0 := by rw [table_energy]; simp only [Fin.val_zero,zero_add,pow_one,hE,zero_div]
  have hz : moments x z univ 0=0 := by
    rw [table_entry]
    simp only [Fin.val_zero,pow_zero,one_mul,localMean_sum,z,zero_div]
  have hs₁ : (∑ j, E j*z j)=D*h q := localMean_energy_sum (WithLp.toLp 2 h) q
  have hs₂ : (∑ j, E j^2*z j)=squareTrace h q := (squareTrace_eq_energy_sum h q).symm
  rw [minor,ha,hb,hz]
  simp only [one_mul,zero_mul,mul_zero,sub_self,add_zero]
  rw [table_energy,table_entry,table_energy,table_entry]
  change ((∑ j, E j^2)/R^2/_)*((∑ j, E j^2*z j)/R^2/_)-
    ((∑ j, E j^3)/R^3/_)*((∑ j, E j^1*z j)/R^1/_) = _
  simp only [pow_one,hc,hE₂,hE₃,hs₁,hs₂,fieldTest]
  change _ = _/(D*R^4)
  field_simp [hD.ne',hR.ne']

/-- Every omitted eigenlevel costs at most 18R⁴ in the unnormalized
moment test. The remaining error bounds the field response uniformly in
both adjustments to clock and scalar phase. -/
theorem physical_deletion_price {n : ℕ} (h : Coeff n) (q : PathLabel n) (R : ℝ) (hR : 0<R)
    (hE : ∀ j, |(generator h).2.isHermitian.eigenvalues j|≤R)
    (T : Finset (Fin (n+2)→Bool)) (b c : ℝ) :
    let E := (generator h).2.isHermitian.eigenvalues
    let z := localMean (WithLp.toLp 2 h) q
    |fieldTest h q| ≤ R^4*(18*(T.card:ℝ)+6*∑ j∈Tᶜ, |z j-b-c*E j|) := by
  intro E z
  let x := fun j => E j/R
  let D := (2:ℝ)^(n+2)
  have hD : 0<D := pow_pos (by norm_num) _
  have hc : (Fintype.card (Fin (n+2)→Bool):ℝ)=D := by
    simp [D]
  have hx (j) : |x j|≤1 := by
    rw [show x j=E j/R from rfl,abs_div,abs_of_pos hR,div_le_one hR]
    exact hE j
  have hh := masked_moment_test x z hx
    (ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses.local_bound _ q) T b (c*R)
  rw [table_identity h q R hR,abs_div,abs_of_pos (mul_pos hD (pow_pos hR 4)),hc] at hh
  have he (j) : c*R*x j=c*E j := by dsimp only [x]; field_simp [hR.ne']
  simp only [he] at hh
  change |fieldTest h q|/(D*R^4)≤_ at hh
  have hl := (div_le_iff₀ (mul_pos hD (pow_pos hR 4))).mp hh
  apply hl.trans_eq
  field_simp [hD.ne']

#print axioms physical_deletion_price
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
