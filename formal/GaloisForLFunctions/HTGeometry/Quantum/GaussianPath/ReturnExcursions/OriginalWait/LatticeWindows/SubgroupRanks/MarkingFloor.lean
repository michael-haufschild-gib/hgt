import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.BoxCapacity

/-! # A residual floor forces a lower marking ratio -/

open Finset Filter
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
noncomputable section

/-- The optimal ratio between the marking cube and the subgroup threshold
is determined exactly by the product of the physical half-widths. -/
theorem marked_box_iff {m : ℕ} {Q η : ℝ} {h : Fin m→ℝ}
    (hQ : 0<Q) (hη : 0<η) (hh : ∀ i, 0<h i) :
    AdmissibleBoxScales m (Q/η) (fun i => h i/η) ↔
      Q*(∏ i,h i) ≤ (1/((m:ℝ)+1))^m*η^(m+1) := by
  rw [admissibleBoxScales_iff (div_pos hQ hη) (fun i => div_pos (hh i) hη),
    prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_mul_div_comm,
    ←pow_succ',div_le_iff₀ (pow_pos hη _)]

/-- The common inverse-rank padding gives an attained threshold
Q r^m ≤ η^(m+1), including the large-winding penalty. -/
theorem uniform_marking_iff (m : ℕ) {Q r η : ℝ} (hQ : 0<Q) (hr : 0<r) (hη : 0<η) :
    AdmissibleBoxScales m (Q/η) (fun _ => (r/((m:ℝ)+1))/η) ↔ Q*r^m≤η^(m+1) := by
  let R := 1/((m:ℝ)+1)
  have hR : 0<R := by dsimp only [R]; positivity
  have hz : r/((m:ℝ)+1)=r*R := by dsimp only [R]; ring
  simp_rw [hz]
  rw [marked_box_iff hQ hη (fun _ => mul_pos hr hR),prod_const,card_univ,Fintype.card_fin,mul_pow]
  change Q*(r^m*R^m) ≤ R^m*η^(m+1) ↔ _
  rw [←mul_assoc,mul_comm (R^m),mul_le_mul_iff_left₀ (pow_pos hR _)]

/-- Dimension and full covolume prevent a small error-to-marking ratio
when every residual axis has a common inverse-rank padding. -/
theorem marking_ratio_floor {m : ℕ} {a Q ε ρ r : ℝ} (w h : Fin m→ℝ) (ha : 0<a)
    (hQ : 1≤Q) (hρ : 0<ρ) (hr : r∈Set.Ioc (0:ℝ) 1) (hw : ∀ i, 0<w i)
    (hd : ρ≤a*∏ i,w i) (hrk : ((m:ℝ)+1)*ρ≤1)
    (ht : a*Q≤ε) (hbox : ∀ i, w i*h i≤ε) (hfloor : ∀ i, r/((m:ℝ)+1)≤h i) :
    r ≤ ε/ρ := by
  have hm : 0<(m:ℝ)+1 := by positivity
  have haε : a ≤ ε := (le_mul_of_one_le_right ha.le hQ).trans ht
  have hε := ha.trans_le haε
  have hf (i) : w i*(ρ*r) ≤ ε := by
    refine (mul_le_mul_of_nonneg_left (le_trans ?_ (hfloor i)) (hw i).le).trans (hbox i)
    apply (le_div_iff₀ hm).mpr
    calc (ρ*r)*((m:ℝ)+1)=(((m:ℝ)+1)*ρ)*r := by ring
         _ ≤ 1*r := mul_le_mul_of_nonneg_right hrk hr.1.le
         _ = r := one_mul _
  have hprod : (∏ i,w i)*(ρ*r)^m ≤ ε^m := by
    have h := prod_le_prod (s:=univ) (fun i _ => mul_nonneg (hw i).le (mul_pos hρ hr.1).le) (fun i _ => hf i)
    simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow] using h
  have hp : ρ*(ρ*r)^m ≤ ε^(m+1) := calc
    _ ≤ (a*∏ i,w i)*(ρ*r)^m := mul_le_mul_of_nonneg_right hd (pow_pos (mul_pos hρ hr.1) _).le
    _ = a*((∏ i,w i)*(ρ*r)^m) := by ring
    _ ≤ ε*ε^m := mul_le_mul haε hprod (mul_pos (prod_pos (fun i _ => hw i)) (pow_pos (mul_pos hρ hr.1) _)).le hε.le
    _ = _ := by rw [pow_succ,mul_comm]
  apply (le_div_iff₀ hρ).mpr
  by_contra! hh
  have hpow := pow_lt_pow_left₀ hh hε.le (Nat.succ_ne_zero m)
  have hbase : (r*ρ)^(m+1) ≤ ρ*(ρ*r)^m := by
    rw [pow_succ,mul_comm r ρ,mul_comm ρ ((ρ*r)^m)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hρ.le hr.2) (pow_pos (mul_pos hρ hr.1) _).le
  exact hpow.not_ge (hbase.trans hp)

/-- With fixed positive padding, the rank factor alone exhausts the
general nondivergence estimate, even at the largest exponent α=1. -/
theorem marking_prefactor {r C : ℝ} (hr : r∈Set.Ioc (0:ℝ) 1) (hC : 0<C) :
    ∀ᶠ m : ℕ in atTop, ∀ Q η α : ℝ, 1≤Q → 0<η → α∈Set.Icc (0:ℝ) 1 →
      AdmissibleBoxScales m (Q/η) (fun _ => (r/((m:ℝ)+1))/η) → 1≤((m:ℝ)+1)*C*η^α := by
  obtain ⟨l,hl⟩ := exists_nat_gt (1/(C*r))
  filter_upwards [eventually_ge_atTop l] with m hm Q η α hQ hη hα hbox
  have hc := (uniform_marking_iff m (zero_lt_one.trans_le hQ) hr.1 hη).mp hbox
  have hηr : r≤η := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h hη.le (Nat.succ_ne_zero m)
    have hrpow : r^(m+1)≤r^m := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_pos hr.1 _).le hr.2
    exact hp.not_ge (hrpow.trans ((le_mul_of_one_le_left (pow_pos hr.1 _).le hQ).trans hc))
  have hx : r≤η^α := by
    rcases le_total η 1 with h|h
    · exact hηr.trans (Real.self_le_rpow_of_le_one hη.le h hα.2)
    · exact hr.2.trans (Real.one_le_rpow h hα.1)
  have hh : (1:ℝ)≤((m:ℝ)+1)*(C*r) := (div_le_iff₀ (mul_pos hC hr.1)).mp
    (hl.le.trans ((Nat.cast_le.mpr hm).trans (le_add_of_nonneg_right zero_le_one)))
  rw [←mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hx (by positivity))

#print axioms marking_ratio_floor
#print axioms uniform_marking_iff
#print axioms marking_prefactor
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
