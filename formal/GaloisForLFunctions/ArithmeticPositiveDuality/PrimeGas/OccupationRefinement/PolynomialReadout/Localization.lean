import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout.GibbsMeasure

/-! # Isolating one prime or composite energy with a nonnegative polynomial observable -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout

open MeasureTheory Set Filter NormalizedTrace
open scoped Topology

private theorem real_part (P : Polynomial ℂ) :
    ∃ Q : Polynomial ℝ, ∀ x : ℝ, Q.eval x = (P.eval (x:ℂ)).re := by
  induction P using Polynomial.induction_on' with
  | add P T hp ht =>
    obtain ⟨Q,hQ⟩ := hp
    obtain ⟨S,hS⟩ := ht
    exact ⟨Q+S,fun x => by simp only [Polynomial.eval_add,Complex.add_re,hQ,hS]⟩
  | monomial k a =>
    refine ⟨Polynomial.monomial k a.re,fun x => ?_⟩
    simp only [Polynomial.eval_monomial,←Complex.ofReal_pow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

private theorem norm_square (b : TraceTemperature) (g : Lp ℂ 2 (spectralMeasure b)) :
    ‖g‖^2 = ∫ x, ‖g x‖^2 ∂spectralMeasure b := by
  rw [←real_inner_self_eq_norm_sq g,L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq (g x))

private theorem label_injective : Function.Injective energy := by
  intro n m same
  have eqn := Real.log_injOn_pos (show 0 < (n.val:ℝ) by exact_mod_cast n.pos)
    (show 0 < (m.val:ℝ) by exact_mod_cast m.pos) same
  exact PNat.coe_injective (by exact_mod_cast eqn)

/-- The squared Gibbs error against the indicator of any single state can be made arbitrarily small. -/
theorem approximate_atom (b : TraceTemperature) (p : ℕ+) (ε : Ioi (0:ℝ)) :
    ∃ Q : Polynomial ℝ,
      let e := fun n : ℕ+ => boltzmann b.val n * (Q.eval (energy n) - (if n=p then 1 else 0))^2
      Summable e ∧ (∑' n, e n) < ε.val := by
  classical
  let χ : ℝ → ℂ := ({energy p} : Set ℝ).indicator (fun _ => (1:ℂ))
  have hχ : MemLp χ 2 (spectralMeasure b) := (memLp_const (1:ℂ)).indicator (measurableSet_singleton _)
  let v := hχ.toLp χ
  obtain ⟨a,ha,hexp⟩ := exponential_window b
  obtain ⟨u,hclose,hu⟩ := Metric.dense_iff.mp (_root_.HTGeometry.dense_polySubmodule ha hexp) v
    (Real.sqrt ε.val) (Real.sqrt_pos.mpr ε.property)
  obtain ⟨P,hP⟩ := _root_.HTGeometry.exists_polynomial_of_mem_polySubmodule ha hexp hu
  obtain ⟨Q,hQ⟩ := real_part P
  let F := fun x : ℝ => ‖P.eval (x:ℂ)-χ x‖^2
  have agrees : (fun x => ‖(u-v) x‖^2) =ᵐ[spectralMeasure b] F := by
    filter_upwards [Lp.coeFn_sub u v,hP,hχ.coeFn_toLp] with x hx hp hv
    change v x=χ x at hv
    dsimp only [F]
    rw [hx,Pi.sub_apply,hp,hv]
  have hmem := Lp.memLp (u-v)
  have integ : Integrable F (spectralMeasure b) :=
    ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem).congr agrees
  have small : (∫ x, F x ∂spectralMeasure b) < ε.val := by
    rw [←integral_congr_ae agrees,←norm_square]
    have dist' : ‖u-v‖ < Real.sqrt ε.val := by simpa only [Metric.mem_ball,dist_eq_norm] using hclose
    exact (pow_lt_pow_left₀ dist' (norm_nonneg _) (by norm_num : 2≠0)).trans_eq
      (Real.sq_sqrt ε.property.le)
  let w := fun n : ℕ+ => boltzmann b.val n
  have hsum : Summable fun n : ℕ+ => w n * F (energy n) := by
    simpa only [F,abs_pow,abs_norm] using (spectral_integrable_iff b F).mp integ
  let e := fun n : ℕ+ => w n * (Q.eval (energy n) - (if n=p then 1 else 0))^2
  have nonneg (n) : 0 ≤ e n := mul_nonneg (boltzmann_pos _ _).le (sq_nonneg _)
  have le (n) : e n ≤ w n * F (energy n) := by
    have hval : (χ (energy n)).re = (if n=p then 1 else 0 : ℝ) := by
      simp only [χ,Set.indicator,Set.mem_singleton_iff,label_injective.eq_iff]
      split <;> simp
    have bound := Complex.abs_re_le_norm (P.eval (energy n:ℂ) - χ (energy n))
    rw [Complex.sub_re,←hQ,hval] at bound
    apply mul_le_mul_of_nonneg_left _ (boltzmann_pos _ _).le
    change _ ≤ ‖P.eval (energy n:ℂ) - χ (energy n)‖^2
    rw [←sq_abs (Q.eval (energy n)-_)]
    exact pow_le_pow_left₀ (abs_nonneg _) bound 2
  have he := hsum.of_nonneg_of_le nonneg le
  refine ⟨Q,he,(he.tsum_le_tsum le hsum).trans_lt ?_⟩
  exact (spectral_integral b F integ).symm.trans_lt small

/-- Mass of a square-polynomial observable away from the selected energy. -/
def leakage (b : TraceTemperature) (p : ℕ+) (Q : Polynomial ℝ) :=
  ∑' n : ℕ+, if n=p then 0 else boltzmann b.val n * (Q.eval (energy n))^2

theorem square_summable (b : TraceTemperature) (Q : Polynomial ℝ) :
    Summable fun n => boltzmann b.val n * (Q.eval (energy n))^2 := by
  apply (polynomial_summable b (Q^2)).congr
  intro n
  rw [Polynomial.eval_pow,abs_of_nonneg (sq_nonneg _)]

theorem off_atom_summable (b : TraceTemperature) (p : ℕ+) (Q : Polynomial ℝ) :
    Summable fun n => if n=p then 0 else boltzmann b.val n * (Q.eval (energy n))^2 := by
  apply (square_summable b Q).of_nonneg_of_le
  · intro n; split <;> first | exact le_rfl | exact mul_nonneg (boltzmann_pos _ _).le (sq_nonneg _)
  · intro n; split <;> first | exact le_rfl | exact mul_nonneg (boltzmann_pos _ _).le (sq_nonneg _)

/-- Unit response at the prescribed energy, with arbitrarily small Gibbs leakage at all other energies. -/
theorem isolate (b : TraceTemperature) (p : ℕ+) (ε : Ioi (0:ℝ)) :
    ∃ Q : Polynomial ℝ, Q.eval (energy p) = 1 ∧ leakage b p Q < ε.val := by
  classical
  let w := boltzmann b.val p
  have hw : 0 < w := boltzmann_pos _ _
  let δ := min (w/4) (ε.val/4)
  have pos : 0 < δ := lt_min (by positivity) (div_pos ε.property (by norm_num))
  obtain ⟨P,hs,small⟩ := approximate_atom b p ⟨δ,pos⟩
  let v := P.eval (energy p)
  have at_p := hs.le_tsum p (fun n _ => mul_nonneg (boltzmann_pos _ _).le (sq_nonneg _))
  have single : w*(v-1)^2 < w/4 := by
    simpa [v,w] using (at_p.trans_lt small).trans_le (min_le_left (w/4) (ε.val/4))
  have sqsmall : (v-1)^2 < 1/4 := (mul_lt_mul_iff_right₀ hw).mp (by linarith only [single])
  have hv : 1/2 < v := by nlinarith only [sqsmall,sq_nonneg (v-1/2)]
  have hvpos : 0 < v := lt_trans (by norm_num) hv
  let Q := Polynomial.C v⁻¹ * P
  have value (n : ℕ+) : Q.eval (energy n) = v⁻¹ * P.eval (energy n) := by simp [Q]
  have inv : v⁻¹ ≤ 2 := (inv_le_comm₀ hvpos (by norm_num)).mpr (by simpa using hv.le)
  have bound (n : ℕ+) :
      (if n=p then 0 else boltzmann b.val n*(Q.eval (energy n))^2) ≤
        4*(boltzmann b.val n*(P.eval (energy n)-(if n=p then 1 else 0))^2) := by
    split_ifs with h
    · positivity [boltzmann_pos b.val n]
    · rw [sub_zero,value,mul_pow]
      have gain : v⁻¹^2 ≤ 4 := by nlinarith only [sq_nonneg (2-v⁻¹),mul_self_le_mul_self (inv_pos.mpr hvpos).le inv]
      calc
        _ = v⁻¹^2 * (boltzmann b.val n*(P.eval (energy n))^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right gain (mul_nonneg (boltzmann_pos _ _).le (sq_nonneg _))
  refine ⟨Q,(value p).trans (inv_mul_cancel₀ hvpos.ne'),?_⟩
  have total := (off_atom_summable b p Q).tsum_le_tsum bound (hs.mul_left 4)
  rw [tsum_mul_left] at total
  have hδ := min_le_right (w/4) (ε.val/4)
  change _ < δ at small
  exact total.trans_lt (by dsimp only [δ] at small; linarith only [small,hδ])

#print axioms approximate_atom
#print axioms isolate

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout
