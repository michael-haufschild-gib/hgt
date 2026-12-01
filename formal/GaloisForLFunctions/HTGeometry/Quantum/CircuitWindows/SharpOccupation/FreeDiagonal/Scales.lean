import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.PhysicalTolerance

/-! # Fixed meshes and block sizes at any base above the scalar return rate -/

open Set Filter Topology
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
noncomputable section

private theorem block_entropy (M τ v y : ℝ) (hτ : 0<τ) (hv : 0<v) (hvy : v<y) :
    ∃ l : ℕ, let q : ℕ := 2^l
      ((q:ℝ)*M/τ)*v^q≤y^q := by
  have hy := hv.trans hvy
  have ht := (tendsto_self_mul_const_pow_of_lt_one (div_nonneg hv.le hy.le)
    ((div_lt_one hy).mpr hvy)).const_mul (M/τ)
  have hlim : ∀ᶠ q : ℕ in atTop, (M/τ)*((q:ℝ)*(v/y)^q)<1 := by
    simpa only [mul_zero] using ht.eventually_lt_const (by simp : (M/τ)*0<1)
  have hp : Tendsto (fun l : ℕ => (2:ℕ)^l) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨l,hl⟩ := (hp.eventually hlim).exists
  refine ⟨l,?_⟩
  let q : ℕ := 2^l
  change (M/τ)*((q:ℝ)*(v/y)^q)<1 at hl
  rw [div_pow,←mul_div_assoc,←mul_div_assoc,div_lt_one (pow_pos hy _)] at hl
  change ((q:ℝ)*M/τ)*v^q≤y^q
  exact (by ring : ((q:ℝ)*M/τ)*v^q=(M/τ)*((q:ℝ)*v^q)).le.trans hl.le

/-- The scale choices include positive fitting slack, a frame mesh and
a positive admissible bound on every entry in the measured frame. -/
theorem compression_scales {ε b : ℝ} (hε : ε∈Ioo (0:ℝ) (Real.sqrt 2)) (hb : physicalArc ε<b) :
    ∃ y∈Ioo (0:ℝ) b, ∃ x∈Ico (0:ℝ) 1, ∃ τ∈Ioc (0:ℝ) 1, ∃ m : ℕ, 0 < m ∧ ∃ l : ℕ,
      ∃ δ > (0:ℝ), ∃ a > (0:ℝ), ∃ η > (0:ℝ), ∃ e > ε,
      let q : ℕ := 2^l
      let E := e+η+2*Real.pi/m+η
      0≤zeroGateArcTolerance x ∧ E^2+4*δ<2 ∧ E^2+4*δ≤(zeroGateArcTolerance x)^2 ∧
      ((q:ℝ)*(a+η))^2≤δ^2 ∧ ((q:ℝ)*m/τ)*(x+τ)^q≤y^q := by
  obtain ⟨hphys,heq⟩ := physicalArc_spec hε.1 hε.2
  obtain ⟨x,hpx,hx⟩ := exists_between (lt_min hb hphys.2)
  have hxb := hx.trans_le (min_le_left ..)
  have hxh := hx.trans_le (min_le_right ..)
  have hxpos := hphys.1.trans hpx
  obtain ⟨y,hxy,hyb⟩ := exists_between hxb
  let τ := min (1/2:ℝ) ((y-x)/2)
  have hτ : 0<τ := lt_min (by norm_num) (half_pos (sub_pos.mpr hxy))
  have hτ₁ : τ≤1 := (min_le_left ..).trans (by norm_num)
  have hvy : x+τ<y := by linarith only [min_le_right (1/2:ℝ) ((y-x)/2),hxy]
  let u := zeroGateArcTolerance x
  have hu : ε<u := heq ▸ strictMonoOn_zeroGateArcTolerance ⟨hphys.1.le,hphys.2.le⟩ ⟨hxpos.le,hxh.le⟩ hpx
  have hus : u<Real.sqrt 2 := by
    have hh := strictMonoOn_zeroGateArcTolerance ⟨hxpos.le,hxh.le⟩ (Set.right_mem_Icc.mpr (by norm_num)) hxh
    have hv : zeroGateArcTolerance (1/2)=Real.sqrt 2 := by
      unfold zeroGateArcTolerance
      rw [show Real.pi*(1/2)/2=Real.pi/4 by ring,Real.sin_pi_div_four]; ring
    exact hh.trans_eq hv
  let v := (u+ε)/2
  have hev : ε<v := by dsimp [v]; linarith only [hu]
  have hvu : v<u := by dsimp [v]; linarith only [hu]
  let d := (v-ε)/4
  have hd : 0<d := div_pos (sub_pos.mpr hev) (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*Real.pi/d)
  have hmpos : 0<(m:ℝ) := (div_pos (mul_pos zero_lt_two Real.pi_pos) hd).trans hm
  have hmesh : 2*Real.pi/m≤d := (div_le_iff₀ hmpos).mpr (by linarith only [(div_lt_iff₀ hd).mp hm])
  obtain ⟨l,hl⟩ := block_entropy m τ (x+τ) y hτ (add_pos hxpos hτ) hvy
  let q : ℕ := 2^l
  have hq : 0<(q:ℝ) := Nat.cast_pos.mpr (pow_pos (by decide : 0<(2:ℕ)) _)
  let δ := (u^2-v^2)/8
  have hsq := pow_lt_pow_left₀ hvu (hε.1.trans hev).le (by decide : 2≠0)
  have hδ : 0<δ := div_pos (sub_pos.mpr hsq) (by norm_num)
  let a := δ/(2*(q:ℝ))
  let η := min d a
  have ha : 0<a := div_pos hδ (mul_pos zero_lt_two hq)
  have hη : 0<η := lt_min hd ha
  refine ⟨y,⟨hxpos.trans hxy,hyb⟩,x,⟨hxpos.le,by linarith only [hxh]⟩,τ,⟨hτ,hτ₁⟩,m,
    Nat.cast_pos.mp hmpos,l,δ,hδ,a,ha,η,hη,ε+d,lt_add_of_pos_right _ hd,?_⟩
  let E := ε+d+η+2*Real.pi/m+η
  have hE : E≤v := by dsimp only [E,d,η] at *; linarith only [hmesh,min_le_left ((v-ε)/4) a]
  have hEpos : 0≤E := by
    have hepos := hε.1
    dsimp only [E]
    positivity
  have hbs : E^2+4*δ≤u^2 := by
    dsimp only [δ]
    linarith only [pow_le_pow_left₀ hEpos hE 2,hsq]
  have hu₂ : u^2<2 := by
    have hh := pow_lt_pow_left₀ hus (hε.1.trans hu).le (by decide : 2≠0)
    rwa [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at hh
  refine ⟨(hε.1.trans hu).le,hbs.trans_lt hu₂,hbs,?_,hl⟩
  apply pow_le_pow_left₀ (mul_nonneg hq.le (add_nonneg ha.le hη.le))
  have hprod : 2*(q:ℝ)*a=δ := by dsimp only [a]; field_simp
  linarith only [hprod,mul_le_mul_of_nonneg_left (min_le_right d a) hq.le]

#print axioms compression_scales
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
