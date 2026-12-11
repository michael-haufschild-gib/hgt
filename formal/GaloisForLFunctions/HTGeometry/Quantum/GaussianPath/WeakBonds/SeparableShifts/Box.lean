import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.Quantitative.BoxMass
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.Quantitative.Prefactor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.DiagonalCap.CarrierBox

/-! # Gaussian price of a square-root-width physical seam -/

namespace GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
noncomputable section
open Set Finset MeasureTheory ProbabilityTheory Real
open Dephasing.GappedSpin.CentralCut
open private spacingScale carrier_box_center from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.DiagonalCap.CarrierBox

/-- The reference has bounded ternary onsite fields and no bond couplings. A
single physical edge can shrink by a square-root clock factor at price T⁻⁹ᐟ². -/
theorem gaussian_seam_box {β : ℝ} (hβ : β ∈ Ioc (0:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) (a : Fin (n+1)) (T : ℝ), 1 ≤ T →
      let K := n+2
      let M := Fintype.card (PathLabel n)
      let r := β / ((M:ℝ)*3^K)
      let w := sepCarrier n (1/3^K) 0
      ∃ E : Set (PathLabel n → ℝ), MeasurableSet E ∧
        exp (-C*(K:ℝ)^2) ≤ (sqrt T)^9*(Measure.pi (fun _ : PathLabel n => gaussianReal 0 1)).real E ∧
        ∀ x∈E, (∀ i, |x i-w i| ≤ r) ∧ ∀ j, |x (.inr (a,j))| ≤ r/sqrt T := by
  classical
  let f := (sqrt (2*π))⁻¹
  have hf : 0 < f := by dsimp [f]; positivity
  obtain ⟨c,hc,hprice⟩ := quadratic_box_prefactor (mul_pos (mul_pos two_pos hf) hβ.1)
  refine ⟨144*c,mul_pos (by norm_num) hc,?_⟩
  intro n a T hT K M r w
  have hcount : M=(n+2)*3+(n+1)*(3*3) := by
    simp only [M,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have hKM : K ≤ M := by dsimp only [K]; omega
  have hM : 1 ≤ M := by omega
  have hM₁ : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hMhi : (M:ℝ) ≤ 12*(K:ℝ) := by exact_mod_cast (show M ≤ 12*K by dsimp only [K]; omega)
  have hr : 0 < r := div_pos hβ.1 (by positivity)
  have hr₁ : r ≤ 1 := (div_le_self hβ.1.le (one_le_mul_of_one_le_of_one_le hM₁
    (one_le_pow₀ (by norm_num : (1:ℝ)≤3) (n:=K)))).trans hβ.2
  let s := sqrt T
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hT
  let edge (j : Fin 3 × Fin 3) : PathLabel n := .inr (a,j)
  let S := Finset.univ.image edge
  have hcard : S.card = 9 := by
    have hi : Function.Injective edge := fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  let g (i : PathLabel n) := if i∈S then r/s else r
  let E := Set.univ.pi (fun i => Icc (w i-g i) (w i+g i))
  let μ := Measure.pi (fun _ : PathLabel n => gaussianReal 0 1)
  have hfloor := gaussian_rectangular_floor S w.ofLp hr hr₁ hs
  change (2*f*r)^M * exp (-(∑ i, (|w i|+1)^2)/2) ≤ s^S.card * μ.real E at hfloor
  rw [hcard] at hfloor
  refine ⟨E,MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Icc),?_,?_⟩
  · have hcenter (i : PathLabel n) : |w i|≤1 := carrier_box_center n i
    have hsq : ∑ i, (|w i|+1)^2 ≤ (M:ℝ)*4 := by
      calc _ ≤ ∑ _ : PathLabel n, (2:ℝ)^2 := Finset.sum_le_sum fun i _ =>
                  pow_le_pow_left₀ (by positivity) (by linarith only [hcenter i]) _
           _ = _ := by simp only [M,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show (2:ℝ)^2=4 by norm_num]
    have he : exp (-(9*(M:ℝ)+(2*M+6)^2)/2) ≤ exp (-(∑ i, (|w i|+1)^2)/2) := by
      apply exp_le_exp.mpr
      nlinarith only [hsq,hM₁,sq_nonneg (2*(M:ℝ)+6)]
    have hbase : 2*f*r=(2*f*β)/((M:ℝ)*3^K) := by dsimp only [r]; ring
    have hprice' := hprice M K hM hKM
    rw [←hbase] at hprice'
    have hd : 1 ≤ (1800:ℝ)^14 := one_le_pow₀ (by norm_num)
    have hl := hprice'.trans ((div_le_self (by positivity) hd).trans
      ((mul_le_mul_of_nonneg_left he (by positivity)).trans hfloor))
    have hM₂ := pow_le_pow_left₀ (Nat.cast_nonneg M) hMhi 2
    exact (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hM₂ hc.le])).trans hl
  · intro x hx
    have hbound (i) : |x i-w i| ≤ g i := by
      have h := hx i (Set.mem_univ i)
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    refine ⟨fun i => (hbound i).trans (by dsimp [g]; split <;> first | exact div_le_self hr.le hs | rfl),
      fun j => ?_⟩
    have hj : edge j ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hw : w (edge j)=0 := by
      change (if j=(2,2) then (0:ℝ) else 0)=0
      simp
    simpa only [g,if_pos hj,hw,sub_zero] using hbound (edge j)

#print axioms gaussian_seam_box
end
end GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
