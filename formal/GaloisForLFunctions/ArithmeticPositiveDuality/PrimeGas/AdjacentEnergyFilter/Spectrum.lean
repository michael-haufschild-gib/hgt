import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AdjacentShellTrace
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout.Localization

/-! # Polynomial measurements of interference between adjacent energy shells -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AdjacentEnergyFilter

open OccupationRefinement.NormalizedTrace OccupationRefinement.PolynomialReadout

abbrev Positive := {z : ℂ // 0 < z.re}

/-- Label n represents the adjacent shells with integer labels 2n−1 and 2n. -/
def pair (s : ℂ) (n : ℕ+) := adjacentDifference s (Equiv.pnatEquivNat n)

theorem pair_one (s : ℂ) : pair s 1 = 1 - heat s 2 := by
  change overlap s 1 - overlap s 2 = _
  rw [overlap_eq_heat,overlap_eq_heat]
  simp [heat,energy]

theorem pair_two (s : ℂ) : pair s 2 = heat s 3 - heat s 2 ^ 2 := by
  change overlap s 3 - overlap s (2*2) = _
  rw [overlap_eq_heat,overlap_eq_heat,heat_mul,sq]

/-- The extra inverse power comes from the difference of adjacent heat amplitudes. -/
theorem pair_bound (a : Set.Ioi (0:ℝ)) (s : Positive) (ha : a.val ≤ s.val.re) (n : ℕ+) :
    ‖pair s.val n‖ ≤ ‖s.val‖ * boltzmann (1+a.val) n := by
  obtain ⟨k,rfl⟩ := Equiv.pnatEquivNat.symm.surjective n
  rw [pair,Equiv.apply_symm_apply,adjacentDifference_eq]
  apply (RiemannGaussian.norm_pairedEtaCoreSummand_le s.property k).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let m := (2*k).succPNat
  have e : energy k.succPNat ≤ energy m := by
    apply Real.log_le_log (by exact_mod_cast k.succPNat.pos)
    exact_mod_cast (show k+1 ≤ 2*k+1 by omega)
  have pos : 0 < ((2*k+1:ℕ):ℝ) := by positivity
  rw [Real.rpow_def_of_pos pos,←Real.exp_neg]
  change Real.exp (-(energy m*(s.val.re+1))) ≤ Real.exp (-(1+a.val)*energy k.succPNat)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul e (by linarith only [ha] : 1+a.val ≤ s.val.re+1)
    (add_nonneg zero_le_one a.property.le)
    (Real.log_nonneg (by exact_mod_cast m.property) : 0 ≤ energy m)
  linarith only [h]

def entry (P : Polynomial ℝ) (s : ℂ) (n : ℕ+) : ℂ :=
  Complex.ofReal (P.eval (energy n)) * pair s n

theorem entry_summable (P : Polynomial ℝ) (s : Positive) : Summable (entry P s.val) := by
  let a : Set.Ioi (0:ℝ) := ⟨s.val.re,s.property⟩
  let b : TraceTemperature := ⟨1+a.val,lt_add_of_pos_right _ a.property⟩
  apply Summable.of_norm_bounded ((polynomial_summable b P).mul_left ‖s.val‖)
  intro n
  rw [entry,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |P.eval (energy n)| * (‖s.val‖ * boltzmann b.val n) :=
      mul_le_mul_of_nonneg_left (pair_bound a s le_rfl n) (abs_nonneg _)
    _ = _ := by ring

private def root (P : Polynomial ℝ) (s : ℂ) (k : ℕ) :=
  entry P s (Equiv.pnatEquivNat.symm k) ^ (2⁻¹ : ℂ)

private theorem root_sq (P : Polynomial ℝ) (s : ℂ) (k : ℕ) :
    root P s k ^ 2 = entry P s (Equiv.pnatEquivNat.symm k) := by
  rw [root,←Complex.cpow_mul_ofNat]
  norm_num

private theorem hs_root (P : Polynomial ℝ) (s : Positive) :
    Summable fun k => ‖root P s.val k‖^2 := by
  apply (Equiv.pnatEquivNat.symm.summable_iff.mpr (entry_summable P s).norm).congr
  intro k
  simp only [Function.comp_apply,←norm_pow,root_sq]

/-- The square of a Hilbert–Schmidt diagonal operator on the original adjacent-pair basis. -/
def operator (P : Polynomial ℝ) (s : Positive) :=
  let B := HilbertSchmidt.diagOp (root P s.val) (hs_root P s)
  B ∘L B

theorem operator_apply (P : Polynomial ℝ) (s : Positive) (f : lp (fun _ : ℕ => ℂ) 2) (k : ℕ) :
    operator P s f k = entry P s.val (Equiv.pnatEquivNat.symm k) * f k := by
  rw [operator,ContinuousLinearMap.comp_apply,HilbertSchmidt.diagOp_apply,HilbertSchmidt.diagOp_apply,
    ←mul_assoc,←sq,root_sq]

def trace (P : Polynomial ℝ) (s : Positive) := ContinuousLinearMap.opTrace (operator P s)

theorem trace_eq (P : Polynomial ℝ) (s : Positive) : trace P s = ∑' n, entry P s.val n := by
  rw [trace,operator,HilbertSchmidt.opTrace_diagOp_comp,←Equiv.pnatEquivNat.symm.tsum_eq (entry P s.val)]
  exact tsum_congr fun k => by rw [←sq,root_sq]

/-- Constant filter one recovers the original operator on the same Hilbert space. -/
theorem operator_one (s : Positive) : operator 1 s = adjacentOperator s := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext k
  rw [operator_apply,adjacentOperator_apply,entry,pair,Equiv.apply_symm_apply,Polynomial.eval_one,
    Complex.ofReal_one,one_mul]

theorem trace_one_zero_iff (s : OpenStrip) :
    trace 1 ⟨s.val,s.property.1⟩ = 0 ↔ riemannZeta s.val = 0 := by
  rw [trace,operator_one,adjacentTrace_zero_iff]

/-- Affine change of the measurement changes the operator trace by the same affine combination. -/
theorem trace_perturb (P : Polynomial ℝ) (u : ℝ) (s : Positive) :
    trace (1 + Polynomial.C u * P) s = trace 1 s + (u:ℂ)*trace P s := by
  simp only [trace_eq]
  have h := (entry_summable 1 s).hasSum.add ((entry_summable P s).hasSum.mul_left (u:ℂ))
  apply (h.congr_fun ?_).tsum_eq
  intro n
  simp only [entry,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul]
  ring

#print axioms entry_summable
#print axioms operator_apply
#print axioms trace_eq
#print axioms trace_one_zero_iff
#print axioms trace_perturb

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AdjacentEnergyFilter
