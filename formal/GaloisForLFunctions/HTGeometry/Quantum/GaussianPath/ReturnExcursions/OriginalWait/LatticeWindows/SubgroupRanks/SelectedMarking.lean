import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.SubgroupRanks.MarkingFloor

/-! # Optimal uniform marking after selecting small winding errors -/
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
noncomputable section

/-- With a linear covering loss Cη, the largest permitted mark η=v/C
minimizes the full-covolume obstruction. This gives an attained criterion. -/
theorem covering_capacity_iff (k : ℕ) {Q r C v : ℝ} (hQ : 0<Q) (hr : 0<r) (hC : 0<C) (hv : 0<v) :
    (∃ η>0, AdmissibleBoxScales k (Q/η) (fun _ => (r/((k:ℝ)+1))/η) ∧ C*η ≤ v) ↔
      Q*r^k ≤ (v/C)^(k+1) := by
  constructor
  · rintro ⟨η,hη,hmark,hcost⟩
    exact ((uniform_marking_iff k hQ hr hη).mp hmark).trans
      (pow_le_pow_left₀ hη.le ((le_div_iff₀ hC).mpr (by simpa only [mul_comm η C] using hcost)) _)
  · intro h
    have hη := div_pos hv hC
    refine ⟨v/C,hη,(uniform_marking_iff k hQ hr hη).mpr h,?_⟩
    exact le_of_eq (by field_simp)

/-- Padding k selected axes by 1/(4m) leaves at least (k+1)/(4m)
in the marking ratio. Even the factor 3^k requires 3^k(k+1)<4m. -/
theorem useful_selected_marking {k m : ℕ} (hm : 0 < m) (hk : k ≤ m) {Q η α : ℝ}
    (hQ : 1 ≤ Q) (hη : 0<η) (hα : α∈Set.Icc (0:ℝ) 1)
    (hmark : AdmissibleBoxScales k (Q/η) (fun _ => (1/(4*(m:ℝ)))/η))
    (hcost : (3:ℝ)^k*η^α<1) : 3^k*(k+1)<4*m := by
  let r := ((k:ℝ)+1)/(4*m)
  have hm' : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have hden : 0<4*(m:ℝ) := by positivity
  have hr : 0<r := div_pos (by positivity) hden
  have hr1 : r ≤ 1 := (div_le_one hden).mpr (by
    have hmk : (k:ℝ) ≤ m := by exact_mod_cast hk
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith only [hmk,hm1])
  have he : r/((k:ℝ)+1)=1/(4*m) := by
    dsimp only [r]; field_simp
  rw [←he] at hmark
  have hh := (uniform_marking_iff k (zero_lt_one.trans_le hQ) hr hη).mp hmark
  have hrη : r ≤ η := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h hη.le (Nat.succ_ne_zero k)
    have hpow : r^(k+1) ≤ r^k := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr.le _) hr1
    exact hp.not_ge (hpow.trans ((le_mul_of_one_le_left (pow_nonneg hr.le _) hQ).trans hh))
  have hx : r ≤ η^α := by
    rcases le_total η 1 with h|h
    · exact hrη.trans (Real.self_le_rpow_of_le_one hη.le h hα.2)
    · exact hr1.trans (Real.one_le_rpow h hα.1)
  have h := (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (3:ℝ)^k)).trans_lt hcost
  change 3^k*(((k:ℝ)+1)/(4*m))<1 at h
  rw [←mul_div_assoc,div_lt_one hden] at h
  exact_mod_cast h

/-- Conversely m≥2(k+1)9^k permits the exponential winding horizon
2^k and even a factor-two saving against the covering factor 3^k. -/
theorem logarithmic_marking {k m : ℕ} (hk : 0 < k) (hm : 2*(k+1)*9^k ≤ m) :
    ∃ η>0, AdmissibleBoxScales k ((2:ℝ)^k/η) (fun _ => (1/(4*(m:ℝ)))/η) ∧
      (3:ℝ)^k*η ≤ 1/2 := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  let r := ((k:ℝ)+1)/(4*m)
  let η := (1/2:ℝ)/3^k
  have hden : 0<4*(m:ℝ) := by positivity
  have hr : 0<r := div_pos (by positivity) hden
  have hη : 0<η := by dsimp only [η]; positivity
  have hη₁ : η ≤ 1 := (div_le_one (by positivity : 0<(3:ℝ)^k)).mpr
    (by linarith only [one_le_pow₀ (n:=k) (by norm_num : (1:ℝ) ≤ 3)])
  have hpow : ((3:ℝ)^k)^2=9^k := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hcast : 2*((k:ℝ)+1)*9^k ≤ m := by exact_mod_cast hm
  have hsmall : 2*r ≤ η^2 := by
    dsimp only [r,η]; rw [div_pow,hpow,←mul_div_assoc]
    apply (div_le_div_iff₀ hden (by positivity)).mpr
    linarith only [hcast]
  have hcap : (2:ℝ)^k*r^k ≤ η^(k+1) := calc
    _ = (2*r)^k := (mul_pow ..).symm
    _ ≤ (η^2)^k := pow_le_pow_left₀ (by positivity) hsmall _
    _ = η^(2*k) := (pow_mul ..).symm
    _ ≤ η^(k+1) := pow_le_pow_of_le_one hη.le hη₁ (by omega)
  have he : r/((k:ℝ)+1)=1/(4*m) := by dsimp only [r]; field_simp
  rw [←he]
  exact (covering_capacity_iff k (by positivity) hr (by positivity) (by positivity)).mpr hcap

#print axioms logarithmic_marking
#print axioms covering_capacity_iff
#print axioms useful_selected_marking
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
