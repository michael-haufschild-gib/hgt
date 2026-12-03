import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration.Conservation
import GaloisForLFunctions.HTGeometry.LpDiagonalMultiplier

/-! # Bounded composition conserving one excitation -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration

open GaloisForLFunctions.HTGeometry PairComposition

private def successor (i : Excited) : Excited :=
  ⟨⟨i.val.val+1, Nat.succ_pos _⟩, Nat.le_trans i.property (Nat.le_succ _)⟩

private theorem lt_successor (i : Excited) : i < successor i := Nat.lt_succ_self _

private theorem above (i : Excited) (B : ℝ) : ∃ j : Excited, i < j ∧ B < energy j.val := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (i.val.val : ℝ) (Real.exp B))
  have ik : i.val.val < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  let j : Excited := ⟨⟨k,i.val.pos.trans ik⟩,i.property.trans ik.le⟩
  have he := Real.log_lt_log (Real.exp_pos _) ((le_max_right _ _).trans_lt hk)
  rw [Real.log_exp] at he
  exact ⟨j,ik,he⟩

/-- At a mixed single-state calibration every sufficiently high unit input exceeds any fixed
outgoing squared norm. -/
theorem amplification (μ : Law) (mixed : μ ≠ single (center μ)) (s : ℂ) (i : Excited)
    (reading : outputMass μ s i.val=1) (C : ℝ) :
    ∃ N : Excited, ∀ n : Excited, N ≤ n → C < outputMass μ s n.val := by
  have hm := lt_of_le_of_ne (average_mem μ).1 (fun h => mixed ((defect_zero_iff μ).mp
    (mean_zero_variance μ h.symm)))
  have hs := (unit_iff_line μ hm s i).mp reading
  let j := successor i
  have inc := strict_lines μ mixed
  let c := 2*(line μ j-line μ i)
  have hc : 0 < c := mul_pos (by norm_num) (sub_pos.mpr (inc (lt_successor i)))
  obtain ⟨N,jk,hlog⟩ := above j (C/c)
  have large : C < energy N.val*c := (div_lt_iff₀ hc).mp hlog
  refine ⟨N,fun n hn => ?_⟩
  have en : energy N.val ≤ energy n.val :=
    Real.log_le_log (by exact_mod_cast N.val.pos) (by exact_mod_cast (show N.val.val ≤ n.val.val from hn))
  have line_le := inc.monotone (show j ≤ n from (show j ≤ N from jk.le).trans hn)
  have lower : C < 2*(line μ n-line μ i)*energy n.val := calc
    C < energy N.val*c := large
    _ ≤ energy n.val*c := mul_le_mul_of_nonneg_right en hc.le
    _ ≤ _ := by
      rw [mul_comm (energy n.val)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right line_le _)
        (by norm_num : (0:ℝ)≤2)) (energy_pos n).le
  rw [mass_exp μ hm,hs]
  linarith only [lower,Real.add_one_le_exp (2*(line μ n-line μ i)*energy n.val)]

private theorem row_cap (μ : Law) (s : ℂ) (T : Gas →L[ℂ] PairGas) (h : ∀ f x, T f x=wave μ s f x)
    (n : ℕ+) : outputMass μ s n ≤ ‖T‖^2 := by
  let f : Gas := lp.single 2 n 1
  have norm : ‖f‖ = 1 := by
    change ‖(lp.single 2 n 1 : Gas)‖=1
    rw [lp.norm_single (by norm_num),norm_one]
  have cap := T.le_opNorm f
  rw [norm,mul_one] at cap
  change (∑' x, ‖wave μ s f x‖^2) ≤ ‖T‖^2
  simp_rw [← h]
  rw [← lp_norm_sq_eq_tsum]
  exact pow_le_pow_left₀ (norm_nonneg _) cap 2

/-- Boundedness and conservation at any one excitation are equivalent to full isometry. -/
theorem one_input (μ : Law) (s : ℂ) (i : Excited) :
    ((∃ T : Gas →L[ℂ] PairGas, ∀ f x, T f x=wave μ s f x) ∧ outputMass μ s i.val=1) ↔
      ∃ T : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, T f x=wave μ s f x := by
  constructor
  · rintro ⟨⟨T,hT⟩,reading⟩
    have pure : μ = single (center μ) := by
      by_contra mixed
      obtain ⟨N,large⟩ := amplification μ mixed s i reading (‖T‖^2)
      exact (large N le_rfl).not_ge (row_cap μ s T hT N.val)
    have hm := lt_of_le_of_ne (average_mem μ).1 (fun hz =>
      zero_ne_one ((no_signal μ hz.symm s i).symm.trans reading))
    have li := (unit_iff_line μ hm s i).mp reading
    have lr := (congrArg (fun ν => line ν i) pure).trans (single_line _ hm i)
    exact pure.symm ▸ (shifted_isometry (center μ) hm s).mpr (li.trans lr)
  · rintro ⟨T,hT⟩
    exact ⟨⟨T.toContinuousLinearMap,hT⟩,((certifies μ s i (successor i) (lt_successor i)).mpr ⟨T,hT⟩).1⟩

/-- Boundedness turns one imperfect excited reading into an upper bound for relative variance. -/
theorem bounded_reading (μ : Law) (hm : 0 < average μ) (s : ℂ) (i : Excited)
    (ext : ∃ T : Gas →L[ℂ] PairGas, ∀ f x, T f x=wave μ s f x) :
    outputMass μ s i.val*(1+defect μ/(average μ)^2)^2 ≤ 1 := by
  obtain ⟨T,hT⟩ := ext
  let A := Real.log (outputMass μ s i.val)+2*spread μ
  have bound : A ≤ 0 := by
    by_contra! pos
    let c := A/energy i.val
    have hc : 0 < c := div_pos pos (energy_pos i)
    let four : Excited := ⟨4,by decide⟩
    obtain ⟨j,hj,large⟩ := above (max i four) ((‖T‖^2+2*spread μ)/c)
    have ij : i < j := (le_max_left i four).trans_lt hj
    have fj : (4:ℕ+) ≤ j.val := (le_max_right i four).trans hj.le
    have h := relative_bound μ hm (power_ge_one i) (exponent_mono (show i.val < j.val from ij))
      (exponent_four ▸ exponent_mono.monotone fj)
    have measured := log_mass_gap μ hm s i j
    have scaled : (exponent j.val/exponent i.val)*A = energy j.val*c := by
      dsimp only [c,exponent]; field_simp [(energy_pos i).ne',log_two_pos.ne']
    have exceeds := (div_lt_iff₀ hc).mp large
    have pj : 0 < outputMass μ s j.val := mass_exp μ hm s j ▸ Real.exp_pos _
    have log_cap := (Real.log_le_sub_one_of_pos pj).trans (sub_le_self _ zero_le_one)
    have cap := row_cap μ s T hT j.val
    dsimp only [A] at scaled
    linarith only [h,measured,scaled,exceeds,log_cap,cap]
  have pi : 0 < outputMass μ s i.val := mass_exp μ hm s i ▸ Real.exp_pos _
  have hr : 0 < 1+defect μ/(average μ)^2 := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (defect_nonneg μ) (sq_nonneg _))
  apply (Real.log_le_log_iff (mul_pos pi (sq_pos_of_pos hr)) zero_lt_one).mp
  rw [Real.log_mul pi.ne' (sq_pos_of_pos hr).ne', Real.log_pow, ← spread_eq μ hm, Real.log_one]
  exact bound

/-- On the critical line an arbitrary attenuator acts by a bounded diagonal before the ordinary isometry. -/
theorem critical_bounded (μ : Law) (s : ℂ) (hs : s.re=1/2) :
    ∃ T : Gas →L[ℂ] PairGas, ∀ f x, T f x=wave μ s f x := by
  obtain ⟨V,hV⟩ := (split_isometric_iff s).mpr hs
  let w := fun n : ℕ+ => (weight μ n : ℂ)
  have hw (n : ℕ+) : ‖w n‖ ≤ 1 := by
    rw [show w n=(weight μ n : ℂ) from rfl, Complex.norm_real,Real.norm_of_nonneg (weight_mem μ n).1]
    exact (weight_mem μ n).2
  let D := lpDiagonalCLM w zero_le_one hw
  refine ⟨V.toContinuousLinearMap.comp D,fun f x => ?_⟩
  change V (D f) x = _
  rw [hV,split,wave,joint]
  change _*(w _*_) = _
  dsimp only [w]; ring

/-- At every prescribed relative variance the single-reading bound is attained simultaneously at
all excitations by a bounded split. -/
theorem sharp_bounded_reading (K : Set.Ici (0:ℝ)) (s : ℂ) (hs : s.re=1/2) :
    ∃ μ : Law, 0 < average μ ∧ defect μ/(average μ)^2=K.val ∧
      (∃ T : Gas →L[ℂ] PairGas, ∀ f x, T f x=wave μ s f x) ∧
      ∀ i : Excited, outputMass μ s i.val*(1+K.val)^2=1 := by
  have pos : 0 < 1+K.val := add_pos_of_pos_of_nonneg zero_lt_one K.property
  let p : Level := ⟨1/(1+K.val), (one_div_pos.mpr pos).le,
    (div_le_one₀ pos).mpr (le_add_of_nonneg_right K.property)⟩
  have hp : 0 < p.val := one_div_pos.mpr pos
  have inv : p.val*(1+K.val)=1 := div_mul_cancel₀ 1 pos.ne'
  let μ := PartitionRange.endpoints p
  have mean : average μ=p.val := PartitionRange.average_endpoints p
  have v : defect μ/(average μ)^2=K.val := by
    rw [defect,weight_two,mean,PartitionRange.weight_endpoints _ _ (by decide : (4:ℕ+)≠1)]
    exact (div_eq_iff (sq_pos_of_pos hp).ne').mpr (by
      linarith only [congrArg (fun z : ℝ => p.val*z) inv])
  refine ⟨μ,mean ▸ hp,v,critical_bounded μ s hs,fun i => ?_⟩
  have ine : i.val ≠ 1 := ne_of_gt ((by decide : (1:ℕ+)<2).trans_le i.property)
  rw [outputMass_eq]
  change (weight μ i.val*Real.exp ((1/2-s.re)*energy i.val))^2*(1+K.val)^2=1
  rw [PartitionRange.weight_endpoints _ _ ine,hs,sub_self,zero_mul,Real.exp_zero,mul_one,
    ← mul_pow,inv,one_pow]

#print axioms amplification
#print axioms one_input
#print axioms bounded_reading
#print axioms critical_bounded
#print axioms sharp_bounded_reading

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration
