import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Blind.Change
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Blind.Cover
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Averaging
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenChain

/-! # One hidden parameter for two complete field arrays

The two rotated fields remain independent at each fixed angle.
Changing the origin of the angular coordinate moves the first
field along exactly the directions of the local estimate. -/

open Set MeasureTheory Filter
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding.Blind
noncomputable section
open Dephasing.PairedFields
variable {n : ℕ}
open private continuous_move from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Averaging

abbrev Arrays := PathPauliDisorder × PathPauliDisorder

def frame (n : ℕ) (a : ℝ) := observationPair n (normalize a) (-(normalize a*a))

def field (n : ℕ) (z : Arrays) (a : ℝ) : Coeff n :=
  fun i => normalize a*(pathPauliDisorderShell z.1 n i-a*pathPauliDisorderShell z.2 n i)

private theorem unit (a : ℝ) : normalize a^2*(1+a^2)=1 := by
  rw [normalize,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

theorem frame_law (n : ℕ) (a : ℝ) :
    MeasurePreserving (frame n a) twoChains (pairLaw n) := by
  apply observation_law
  exact Eq.trans (by ring) (unit a)

private theorem composition {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let r := relative a b
    b*(1-a*r) = a+r ∧ normalize r*normalize a*(1-a*r)=normalize b := by
  intro r
  have hp : 0 < 1+a*b := by positivity
  have he : b*(1-a*r)=a+r := by unfold r relative; field_simp; ring
  have hd : 0 < 1-a*r := by
    rw [sub_pos,show a*r = a*(b-a)/(1+a*b) by unfold r relative; rw [←mul_div_assoc],div_lt_one hp]
    linarith only [sq_nonneg a]
  refine ⟨he,(sq_eq_sq₀ (mul_nonneg (mul_nonneg (normalize_pos r).le
    (normalize_pos a).le) hd.le) (normalize_pos b).le).mp ?_⟩
  apply mul_right_cancel₀ (show 1+b^2≠0 by positivity)
  rw [unit b,mul_pow,mul_pow,mul_assoc]
  have hh : (1-a*r)^2*(1+b^2) = (1+a^2)*(1+r^2) := by
    rw [mul_add,mul_one,mul_comm _ (b^2),←mul_pow,he]
    ring
  rw [hh,←mul_assoc,mul_assoc (normalize r^2),unit a,mul_one,unit r]

theorem change_base (z : Arrays) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    move (relative a b) (frame n a z) = field n z b := by
  let r := relative a b
  obtain ⟨he,h⟩ := composition ha hb
  funext i
  let x := pathPauliDisorderShell z.1 n i
  let y := pathPauliDisorderShell z.2 n i
  change normalize r*(normalize a*x+ -(normalize a*a)*y) +
    normalize r*r*(-(normalize a*a)*x-normalize a*y) = normalize b*(x-b*y)
  rw [←h]
  change b*(1-a*r)=a+r at he
  linear_combination normalize r*normalize a*y*he

/-- Each successful good angle bounds all successes just to its right.
The length estimate survives a change of origin in the field plane. -/
theorem over_angles {F : Set (Coeff n)} (hf : MeasurableSet F) (z : Arrays)
    {R p : ℝ} (hr : 0 < R) (hr' : R ≤ 1/2) (hp : 0 ≤ p)
    (S : Set ℝ) (hs : S ⊆ Icc (0:ℝ) 1)
    (h : ∀ a ∈ S, field n z a ∈ F ∧ frame n a z ∉ heavy F R p) :
    volume.real S ≤ 16*p := by
  rw [show 16*p=2*(8*p) by ring]
  apply cover hs hr (hr'.trans (by norm_num)) (by positivity)
  intro a ha
  let A := angularSection F R (frame n a z)
  have hA : MeasurableSet A := measurableSet_Icc.inter
    (hf.preimage ((continuous_move n).comp (continuous_const.prodMk continuous_id)).measurable)
  have hsub : A ⊆ Icc (0:ℝ) (1/2) := fun _ hu => ⟨hu.1.1,hu.1.2.trans hr'⟩
  have hlen : volume.real A ≤ p*R := le_of_not_gt (h a ha).2
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hlen (by norm_num : (0:ℝ) ≤ 8))
  apply angular_length (hs ha) hA hsub
  intro b hb
  refine ⟨(hs hb.1).1,relative_mem (hs ha) hb.2,?_⟩
  rw [change_base z (hs ha).1 (hs hb.1).1]
  exact (h b hb.1).1

#print axioms frame_law
#print axioms over_angles

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding.Blind
