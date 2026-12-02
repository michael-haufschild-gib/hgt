import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.PrescribedDelays.AngularData.Grid

/-! # Radial observation windows at the actual minimum forbidden lag -/

open Set MeasureTheory ProbabilityTheory Real
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.PrescribedDelays
open PrescribedTimes ShortWindows LocalPatches.RampWindows.SparseReadings
open private angular_grid from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.PrescribedDelays.AngularData.Grid
open private coordinate_card from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ShortWindows.MesoscopicDelay
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

/-- Within the smaller of the forbidden-lag horizon and the Gaussian
dilation range, disjoint trials need only twice the minimum lag plus
four observation widths. This also prices a single instant. -/
theorem angular_width_price {k s : ℕ} (P : Option ℕ) (D : Set (PrefixIndex (k+1)→ℝ))
    (hD : MeasurableSet D) (hdir : ∀ x (u : ℝ), 0<u → u • x∈D → x∈D)
    {l H T w : ℝ} (hl : 0<l) (hH : 0<H) (hT : 0<T) (hw : 0≤w) :
    let K : ℝ := (k+3:ℕ)
    let b := min (H/2) (T/(16*K))
    pathPauliDisorderLaw.real (prefixPoint k ⁻¹'
      ((visit (k+1) s P T w \ cheapLag (k+1) s l H)∩D))≤
      (2*exp 1*(2*l+4*w)/b)*pathPauliDisorderLaw.real (prefixPoint k ⁻¹' D) := by
  intro K b
  let Z := prefixPoint k ⁻¹' ((visit (k+1) s P T w \ cheapLag (k+1) s l H)∩D)
  let M := pathPauliDisorderLaw.real (prefixPoint k ⁻¹' D)
  let g := 2*l+4*w
  have hK : 1≤K := by dsimp only [K]; exact_mod_cast (by omega : 1≤k+3)
  have hden : 0<16*K := by linarith only [hK]
  have hb : 0<b := lt_min (half_pos hH) (div_pos hT hden)
  have hg : 0<g := by dsimp only [g]; linarith only [hl,hw]
  have hM : 0≤M := measureReal_nonneg
  have he := Real.one_le_exp (by norm_num : (0:ℝ)≤1)
  change pathPauliDisorderLaw.real Z≤(2*exp 1*g/b)*M
  by_cases hlarge : 2≤b/g
  · let m := ⌊b/g⌋₊
    have hn : 1 ≤ m := Nat.floor_pos.mpr (le_trans (by norm_num) hlarge)
    have hm : 1≤(m:ℝ) := by exact_mod_cast hn
    have hm' := zero_lt_one.trans_le hm
    have hmg : (m:ℝ)*g≤b := (le_div_iff₀ hg).mp (Nat.floor_le (div_nonneg hb.le hg.le))
    have hJ := (le_div_iff₀ hden).mp (hmg.trans (min_le_right ..))
    have hmg₀ := mul_nonneg hm'.le hg.le
    have hsize : (m:ℝ)*g≤T := by
      nlinarith only [hJ,mul_le_mul_of_nonneg_right hK hmg₀,hmg₀]
    have hcost : (Fintype.card (PrefixIndex (k+1)):ℝ)*((m:ℝ)*g)≤T :=
      (mul_le_mul_of_nonneg_right (coordinate_card k) hmg₀).trans
        ((mul_comm _ _).le.trans hJ)
    have htime : (m:ℝ)*g+2*w≤H := by
      have hspan := hmg.trans (min_le_left ..)
      have hwidth : 2*w≤g := by dsimp only [g]; linarith only [hl,hw]
      linarith only [hspan,hwidth,mul_le_mul_of_nonneg_right hm hg.le]
    have hlo : l≤g/2-2*w := by dsimp only [g]; linarith
    have hmass := angular_grid (m:=m) (s:=s) P D hD hdir hg.le hT hsize hcost hw hlo htime
    have hfloor := (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one (b/g))
    have hhalf : b≤2*g*(m:ℝ) := by
      linarith only [hfloor,mul_le_mul_of_nonneg_right hm hg.le]
    have hprice : exp 1/(m:ℝ)≤2*exp 1*g/b := (div_le_div_iff₀ hm' hb).mpr (by
      calc
        _ ≤ exp 1*(2*g*(m:ℝ)) := mul_le_mul_of_nonneg_left hhalf (exp_pos _).le
        _ = _ := by ring)
    apply le_trans _ (mul_le_mul_of_nonneg_right hprice hM)
    rw [div_mul_eq_mul_div,le_div_iff₀ hm',mul_comm _ (m:ℝ)]
    exact hmass
  · have hsmall := (div_lt_iff₀ hg).mp (lt_of_not_ge hlarge)
    have h₁ : 1≤2*exp 1*g/b := (le_div_iff₀ hb).mpr (by
      linarith only [hsmall,mul_le_mul_of_nonneg_right he hg.le])
    have hz : Z⊆prefixPoint k ⁻¹' D := fun _ h => h.2
    exact (measureReal_mono hz).trans (le_mul_of_one_le_left hM h₁)

#print axioms angular_width_price
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.PrescribedDelays
