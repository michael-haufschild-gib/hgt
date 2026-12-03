import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Partition

/-! # Two input states certify isometry of a thermal mixture -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures

open GaloisForLFunctions.HTGeometry OccupationRefinement.NormalizedTrace

/-- Positive square root of the unfiltered shell probability multiplier. -/
private def factor (s : ℂ) (n : ℕ+) := Real.exp ((1/2-s.re)*energy n)

private theorem factor_pos (s : ℂ) (n : ℕ+) : 0 < factor s n := Real.exp_pos _

private theorem factor_sq (s : ℂ) (n : ℕ+) : (factor s n)^2 = shellMass s n := by
  rw [factor,sq,←Real.exp_add,shellMass]; congr 1; ring

def gain (μ : Law) (s : ℂ) (n : ℕ+) := weight μ n * factor s n

private theorem gain_nonneg (μ : Law) (s : ℂ) (n : ℕ+) : 0 ≤ gain μ s n :=
  mul_nonneg (weight_mem μ n).1 (factor_pos _ _).le

private def basisInput (p : ℕ+) : Gas := lp.single 2 p 1

/-- Total outgoing probability measured on the normalized input state p. -/
def outputMass (μ : Law) (s : ℂ) (p : ℕ+) :=
  ∑' x, ‖wave μ s (basisInput p) x‖^2

private theorem row_sum (μ : Law) (s : ℂ) (p : ℕ+) :
    HasSum (fun x => ‖wave μ s (basisInput p) x‖^2) ((gain μ s p)^2) := by
  let f := basisInput p
  let u := fun n : ℕ+ => (weight μ n : ℂ)*f n
  have amplitude (x : ℕ+ × ℕ+) : wave μ s f x = split s u x := by
    dsimp only [wave,joint,split,u]
    ring
  simp only [show basisInput p=f from rfl,amplitude]
  apply (split_hasSum_iff s u _).mpr
  apply (hasSum_ite_eq p ((gain μ s p)^2)).congr_fun
  intro n
  by_cases h : n=p
  · subst n
    change shellMass s p * ‖(weight μ p:ℂ)*(lp.single 2 p 1 : Gas) p‖^2 =
      if p=p then (gain μ s p)^2 else 0
    rw [if_pos rfl,lp.single_apply_self,mul_one,Complex.norm_real,Real.norm_of_nonneg (weight_mem μ p).1,
      gain,mul_pow,factor_sq,mul_comm]
  · simp only [u,f,basisInput,lp.single_apply_ne _ _ _ h,mul_zero,norm_zero,zero_pow (by norm_num : 2≠0),
      if_neg h]

theorem outputMass_eq (μ : Law) (s : ℂ) (n : ℕ+) : outputMass μ s n=(gain μ s n)^2 :=
  (row_sum μ s n).tsum_eq

private theorem unit_iff (μ : Law) (s : ℂ) (n : ℕ+) : outputMass μ s n=1 ↔ gain μ s n=1 := by
  rw [outputMass_eq]
  constructor
  · intro h
    nlinarith only [h,gain_nonneg μ s n,sq_nonneg (gain μ s n-1)]
  · intro h; rw [h,one_pow]

private theorem four_factor (s : ℂ) : factor s 4=(factor s 2)^2 := by
  change Real.exp ((1/2-s.re)*energy (2*2)) = (factor s 2)^2
  rw [energy_mul,mul_add,Real.exp_add,sq,factor]

private theorem four_gain (μ : Law) (s : ℂ) :
    gain μ s 4 - (gain μ s 2)^2 = (factor s 2)^2*defect μ := by
  rw [gain,gain,four_factor,defect]
  ring

/-- Every law with positive mean admits exactly one real calibration of its prime-two input. -/
theorem prime_calibration (μ : Law) (hm : 0 < average μ) (s : ℂ) :
    outputMass μ s 2 = 1 ↔ s.re = 1/2-temperature (center μ) := by
  let r := center μ
  have match₂ : weight μ 2 = boltzmann (temperature r) 2 := by
    rw [←single_weight r hm,weight_two,weight_two,single_average]
    rfl
  rw [unit_iff,gain,match₂,boltzmann,factor,←Real.exp_add,Real.exp_eq_one_iff]
  have algebra : -temperature r*energy 2 + (1/2-s.re)*energy 2 =
      (1/2-s.re-temperature r)*energy 2 := by ring
  rw [algebra,mul_eq_zero,or_iff_left log_two_pos.ne']
  change _ ↔ s.re = 1/2-temperature r
  constructor <;> intro h <;> linarith only [h]

/-- After calibrating the first excitation of prime two, its second excitation reads the variance exactly. -/
theorem calibrated_square (μ : Law) (s : ℂ) (cal : outputMass μ s 2=1) :
    outputMass μ s 4=(1+defect μ/(average μ)^2)^2 := by
  have one := (unit_iff μ s 2).mp cal
  have prod : average μ * factor s 2=1 := by simpa only [gain,weight_two] using one
  have nz : average μ ≠ 0 := left_ne_zero_of_mul_eq_one prod
  have inv : factor s 2 = (average μ)⁻¹ := by
    apply (mul_right_inj' nz).mp
    rw [prod,mul_inv_cancel₀ nz]
  have eqn := four_gain μ s
  rw [one,one_pow,inv,inv_pow] at eqn
  rw [outputMass_eq]
  congr 1
  rw [div_eq_mul_inv]
  linarith only [eqn]

/-- Two norm measurements characterize a global linear isometric split, allowing any thermal law. -/
theorem two_shells_iff (μ : Law) (s : ℂ) :
    (outputMass μ s 2=1 ∧ outputMass μ s 4=1) ↔
      ∃ T : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, T f x=wave μ s f x := by
  constructor
  · rintro ⟨h₂,h₄⟩
    have g₂ := (unit_iff μ s 2).mp h₂
    have g₄ := (unit_iff μ s 4).mp h₄
    have v := four_gain μ s
    rw [g₂,g₄,one_pow,sub_self] at v
    have zero := (mul_eq_zero.mp v.symm).resolve_left (pow_ne_zero _ (factor_pos s 2).ne')
    have collapse := (defect_zero_iff μ).mp zero
    let r := center μ
    have positive : 0 < r.val := by
      apply lt_of_le_of_ne r.property.1
      intro h
      have m : average μ = 0 := h.symm
      rw [gain,weight_two,m,zero_mul] at g₂
      exact zero_ne_one g₂
    have iso := (shifted_isometry r positive s).mpr ((prime_calibration μ positive s).mp h₂)
    exact collapse.symm ▸ iso
  · rintro ⟨T,equal⟩
    have all (n : ℕ+) : outputMass μ s n = 1 := by
      let f := basisInput n
      have norm : ‖T f‖ = 1 := by
        rw [T.norm_map]; change ‖(lp.single 2 n 1 : Gas)‖=1
        rw [lp.norm_single (by norm_num),norm_one]
      change (∑' x, ‖wave μ s f x‖^2)=1
      simp_rw [←equal]
      rw [←lp_norm_sq_eq_tsum,norm,one_pow]
    exact ⟨all 2,all 4⟩

#print axioms outputMass_eq
#print axioms prime_calibration
#print axioms calibrated_square
#print axioms two_shells_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures
