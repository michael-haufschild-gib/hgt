import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Packets
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Window

/-! # Contrast forced by an actual circuit fit after a common initial zero -/

open Set Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
open AngularWindings.PhysicalTubes
open private persistence from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.Laboratory
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

def witnessTime (H : selfAdjoint (Mat I)) := (1/200)/(1+‖H.val‖)

/-- A fit inside the window contributes through actual principal minors
and the same contractive reading that vanishes at the crossing. -/
theorem laboratory_contrast (H : selfAdjoint (Mat I)) (W : unitary (Mat I)) (L : Mat I →L[ℂ] ℂ)
    {σ v T : ℝ} (hv : v∈Icc σ (σ+T)) (hfit : v∈laboratoryDates H W (1/10))
    (hL : ‖L‖≤1) (hz : L (unitaryEvolution H.val σ)=0)
    (hlarge : 3/250<‖L (unitaryEvolution H.val v)‖) (q : ℕ) (hq : q≤Fintype.card I) :
    let δ := witnessTime H
    let w := T+δ
    let d := min q (Fintype.card I-q)
    let B : ℝ := (Fintype.card I).choose q
    δ/w*((B*(1-(9/80:ℝ)^2/2)^d)*(1/200))^2 ≤
      forwardContrast (coefficient H W L σ (q:=q)) (frequency H.2.isHermitian.eigenvalues) w := by
  intro δ w d B
  have hpos : 0<δ := by dsimp [δ,witnessTime]; positivity
  have hT : 0≤T := by linarith only [hv.1,hv.2]
  have hw : 0<w := add_pos_of_nonneg_of_pos hT hpos
  have hδ : δ*(1+‖H.val‖)=1/200 := div_mul_cancel₀ _ (by positivity)
  have hclr : δ≤clearanceTime H :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  apply contrast_of_interval _ _ (v:=v-σ) hw (sub_nonneg.mpr hv.1) hpos.le
    (by dsimp only [w]; linarith only [hv.2])
  · rw [packet_at,add_zero,hz,mul_zero]
  intro h hh
  let t := σ+h
  have ht : t∈Icc v (v+δ) := by dsimp only [t]; constructor <;> linarith only [hh.1,hh.2]
  have hclose := persistence H W hfit ⟨ht.1,ht.2.trans (add_le_add le_rfl hclr)⟩
  have hmin := laboratory_fit H W hclose (by norm_num) q hq
  have hd := norm_unitaryEvolution_time_sub_le H.2 t v
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hd
  have hleft : t-v≤δ := by linarith only [ht.2]
  have hstep := mul_le_mul_of_nonneg_left hleft (norm_nonneg H.val)
  have hdist := L.le_opNorm (unitaryEvolution H.val t-unitaryEvolution H.val v)
  rw [map_sub] at hdist
  have hread : (1/200:ℝ)≤‖L (unitaryEvolution H.val t)‖ := by
    have h := hdist.trans (mul_le_of_le_one_left (norm_nonneg _) hL)
    linarith only [norm_sub_norm_le (L (unitaryEvolution H.val v)) (L (unitaryEvolution H.val t)),
      norm_sub_rev (L (unitaryEvolution H.val v)) (L (unitaryEvolution H.val t)),h,hd,hstep,hlarge,
      hδ,hpos.le,mul_comm δ (1+‖H.val‖)]
  rw [packet_at,norm_mul]
  apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (by norm_num : 0≤1-(9/80:ℝ)^2/2) _)) (by norm_num : (0:ℝ)≤1/200))
  exact mul_le_mul hmin hread (by norm_num) (norm_nonneg _)

#print axioms laboratory_contrast
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
