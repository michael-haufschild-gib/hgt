import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Timing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Events
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Windows

/-! # Excluding a hit in an entire interval of a spectral reading

All perturbations in the chosen angular interval are compared to
one affine prediction. The Gaussian normalization cancels from
the product of clock rate and visit time. -/

open MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
noncomputable section
open FiniteDates Dephasing.PairedFields OrderedResponse Repulsion UniformResponse
open Orbit Retimed
variable {n : ℕ}

def deadline (K : ℕ) := ((2:ℝ)^K)^40*horizon K^2
def radiusAt (K : ℕ) (L : ℝ) := radius (2^K) (horizon K) L

private theorem width_bounds (K : ℕ) (hk : 4096 ≤ K) :
    8 ≤ (width K:ℝ) ∧ (width K:ℝ) ≤ ((2:ℝ)^K)^2 := by
  have hh : 8 ≤ width K := by
    unfold width
    exact (by norm_num : 8 ≤ 2^3).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h : width K ≤ (2^K)^2 := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨by exact_mod_cast hh,by exact_mod_cast h⟩

theorem angular_price (x y : Coeff n) (hk : 4096 ≤ n+2)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2) (hy : mass y ≤ ((n+2:ℕ):ℝ)^2)
    (hr : ∀ z, rise variation x z ≤ UniformResponse.rate n*mass z^2)
    (hgood : Avoids x y) (c : Reading n) (hc : mass c ≤ 2^(n+2))
    {L u : ℝ} (hl : deadline (n+2) ≤ L) (hu : u ∈ Icc L (2^(n+2)*L)) :
    volume.real (angularSection (event c u) (radiusAt (n+2) L) (fun i => (x i,y i))) ≤
      1/(2:ℝ)^((n+2)/16)*radiusAt (n+2) L := by
  let K := n+2
  let D := (2:ℝ)^K
  let J := horizon K
  let R := radiusAt K L
  let w : ℝ := width K
  let S := angularSection (event c u) R (fun i => (x i,y i))
  let W := clock c x
  let A := drift c x y
  have hd : 4 ≤ D := (by norm_num : (4:ℝ) ≤ 2^2).trans
    (pow_le_pow_right₀ (by norm_num) (by unfold K; omega))
  have hd₁ : 1 ≤ D := by linarith only [hd]
  have hj : 1 ≤ J := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hR : 0 < R := (radius_bounds hd hj hl).2.1
  obtain ⟨hw,hw'⟩ := width_bounds K hk
  have hc' : mass c*((K:ℝ)^2) ≤ D^3 := by
    rw [show D^3=D*D^2 by ring]
    exact mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by unfold D; exact_mod_cast Nat.lt_two_pow_self.le) 2) (by positivity) (by positivity)
  have hc₀ : 0 ≤ mass c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA : |A| ≤ D^3 :=
    (drift_bound c x y).trans ((mul_le_mul_of_nonneg_left hy hc₀).trans hc')
  have hW : W ≤ D^3 := (le_abs_self W).trans
    ((clock_bound c x).trans ((mul_le_mul_of_nonneg_left hx hc₀).trans hc'))
  let t := u/W
  let a := -A/W
  have move_hit (ρ : ℝ) (hρ : ρ ∈ S) :
      1 ≤ W ∧ ∃ v ∈ SharpOccupation.visitSet (generator (x+ρ • y)) (budget K) (1/10),
        |v-(t+a*(t*ρ))| ≤ w/2 := by
    obtain ⟨hg,v,hv,hfit⟩ := move_event c u ρ x y hρ.2
    have h := retime hd hj hl hu hw hρ.1 hA (drift_error x y c hk hr hy hc hρ.1.1) hg hv
    exact ⟨h.1,v,hfit,h.2⟩
  rcases S.eq_empty_or_nonempty with hs|⟨ρ₀,hρ₀⟩
  · change volume.real S ≤ 1/(2:ℝ)^(K/16)*R
    rw [hs,measureReal_empty]
    positivity
  have hW' := (move_hit ρ₀ hρ₀).1
  obtain ⟨ht,hB,hcap⟩ := clock_bounds hd hj hl hu ⟨hW',hW⟩
  let b := -(w/2)
  have hab : |a|+|b|+w ≤ D^5 := by
    have ha : |a| ≤ D^3 := by
      rw [show a = -A/W from rfl,abs_div,abs_neg,abs_of_pos (zero_lt_one.trans_le hW')]
      exact (div_le_self (abs_nonneg _) hW').trans hA
    have hbw : |b| = w/2 := by
      rw [show b= -(w/2) from rfl,abs_neg,abs_of_nonneg (by unfold w; positivity)]
    have hwD : w ≤ D^3 := hw'.trans (pow_le_pow_right₀ hd₁ (by omega))
    have hh : 4*D^3 ≤ D^5 := by
      rw [show D^5=D^2*D^3 by ring]
      exact mul_le_mul_of_nonneg_right (hd.trans (by rw [sq]; exact le_mul_of_one_le_left (by positivity) hd₁)) (by positivity)
    linarith only [ha,hbw,hwD,hh,abs_nonneg a]
  let P := visits x y t (t*R) (fun _ => a) (fun _ => b)
  have hp : volume.real P ≤ 1/(2:ℝ)^(K/16)*(t*R) :=
    hgood _ hB _ (one_le_pow₀ hd₁) _ hcap _ _ (fun _ => hab)
  let f (ρ : ℝ) := t*ρ
  have hpre : f ⁻¹' P ⊆ Icc 0 R := by
    intro ρ hρ
    exact ⟨le_of_mul_le_mul_left (by rw [mul_zero]; exact hρ.1.1) ht,
      le_of_mul_le_mul_left hρ.1.2 ht⟩
  have hsub : S ⊆ f ⁻¹' P := by
    intro ρ hρ
    obtain ⟨v,hfit,hv⟩ := (move_hit ρ hρ).2
    let j : Fin (Orbit.count K) := ⟨0,by unfold Orbit.count; positivity⟩
    refine ⟨⟨mul_nonneg ht.le hρ.1.1,mul_le_mul_of_nonneg_left hρ.1.2 ht.le⟩,j,
      v-(t+a*(t*ρ)),⟨(abs_le.mp hv).1,?_⟩,?_⟩
    · exact (abs_le.mp hv).2.trans_eq (show w/2=b+w by unfold b; ring)
    · change t+a*(t*ρ)+(v-(t+a*(t*ρ))) ∈ SharpOccupation.visitSet
        (generator (shiftField x y t (t*ρ))) (budget K) (1/10)
      rwa [shiftField,mul_div_cancel_left₀ _ ht.ne',
        show t+a*(t*ρ)+(v-(t+a*(t*ρ)))=v by ring]
  apply (measureReal_mono hsub (measure_ne_top_of_subset hpre measure_Icc_lt_top.ne)).trans
  rw [Measure.real,Real.volume_preimage_mul_left ht.ne',ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (inv_pos.mpr ht)]
  apply (mul_le_mul_of_nonneg_left hp (inv_pos.mpr ht).le).trans_eq
  change t⁻¹*(1/(2:ℝ)^(K/16)*(t*R)) = 1/(2:ℝ)^(K/16)*R
  change 0 < t at ht
  field_simp

#print axioms angular_price

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
