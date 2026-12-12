import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Antipodes.Cube

/-! # Resolving a sign from two opposite observations

The unknown common phase cancels. The resulting three points
are at distance √3. This leaves room for four observation errors
of 21/50 each. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates

theorem unit_turn (x t : ℝ) : ‖turn x t‖ = 1 := by simp [turn,Complex.norm_exp]

theorem turn_add (x a b : ℝ) : turn x (a+b) = turn x a * turn x b := by
  rw [turn,turn,turn,←Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem root_angle (d e : Digit) (h : d ≠ e) :
    Real.cos (2*(angle d-angle e)) = -(1/2) := by
  have h₁ : Real.cos (2*(Real.pi/3)) = -(1/2) := by
    rw [Real.cos_two_mul,Real.cos_pi_div_three]
    norm_num
  have h₂ : Real.cos (2*(2*(Real.pi/3))) = -(1/2) := by
    rw [Real.cos_two_mul,h₁]
    norm_num
  have hm₁ := (Real.cos_neg (2*(Real.pi/3))).trans h₁
  have hm₂ := (Real.cos_neg (2*(2*(Real.pi/3)))).trans h₂
  rcases d with _|(_|_) <;> rcases e with _|(_|_) <;> try exact (h rfl).elim
  all_goals
    simp only [angle]
    first
    | exact Eq.trans (congrArg Real.cos (by ring)) h₁
    | exact Eq.trans (congrArg Real.cos (by ring)) h₂
    | exact Eq.trans (congrArg Real.cos (by ring)) hm₁
    | exact Eq.trans (congrArg Real.cos (by ring)) hm₂

private theorem root_distance (d e : Digit) (h : d ≠ e) :
    ‖turn (angle d) 2-turn (angle e) 2‖^2 = 3 := by
  let x := 2*(angle d-angle e)
  let z := Complex.exp ((↑(-x):ℂ)*Complex.I)
  have he : turn (angle d) 2 = z * turn (angle e) 2 := by
    unfold z
    rw [turn,turn,←Complex.exp_add]
    congr 1
    unfold x
    push_cast
    ring
  rw [he,←sub_one_mul,norm_mul,unit_turn,mul_one]
  have h₁ := root_angle d e h
  change Real.cos x = _ at h₁
  have hc : Real.cos (-x) = -(1/2) := (Real.cos_neg x).trans h₁
  have hs := Real.sin_sq_add_cos_sq (-x)
  rw [hc] at hs
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,sub_zero]
  unfold z
  rw [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,hc]
  linarith only [hs]

/-- Reading two phases after allowing an arbitrary rotation
common to the two samples. -/
def reads (u v : ℂ) (d : Digit) :=
  ∃ b : ℂ, ‖b‖ = 1 ∧ ‖b*turn (angle d) 1-u‖ ≤ 21/50 ∧
    ‖b*turn (-angle d) 1-v‖ ≤ 21/50

private theorem divide_sign (b : ℂ) (d : Digit) :
    b*turn (angle d) 1 = (b*turn (-angle d) 1)*turn (angle d) 2 := by
  rw [mul_assoc,turn,turn,turn,←Complex.exp_add]
  congr 2
  push_cast
  ring

theorem reads_unique (u v : ℂ) (d e : Digit) (hd : reads u v d) (he : reads u v e) : d=e := by
  obtain ⟨a,ha,ha₁,ha₂⟩ := hd
  obtain ⟨b,_,hb₁,hb₂⟩ := he
  let p := a*turn (-angle d) 1
  let q := b*turn (-angle e) 1
  let r := turn (angle d) 2
  let s := turn (angle e) 2
  rw [divide_sign a d] at ha₁
  rw [divide_sign b e] at hb₁
  have h₁ : ‖p*r-q*s‖ ≤ 21/50+21/50 :=
    (norm_sub_le_norm_sub_add_norm_sub _ u _).trans
      (add_le_add ha₁ ((norm_sub_rev ..).le.trans hb₁))
  have h₂ : ‖q*s-p*s‖ ≤ 21/50+21/50 := by
    unfold s
    rw [←sub_mul,norm_mul,unit_turn,mul_one]
    exact (norm_sub_le_norm_sub_add_norm_sub _ v _).trans
      (add_le_add hb₂ ((norm_sub_rev ..).le.trans ha₂))
  have h := (norm_sub_le_norm_sub_add_norm_sub _ (q*s) _).trans (add_le_add h₁ h₂)
  rw [←mul_sub,norm_mul,show ‖p‖ = 1 by unfold p; rw [norm_mul,ha,unit_turn,mul_one],one_mul] at h
  by_contra hne
  have hz := pow_le_pow_left₀ (norm_nonneg _) h 2
  exact (show ¬ (3:ℝ) ≤ (21/50+21/50+(21/50+21/50))^2 by norm_num)
    ((root_distance d e hne).symm.le.trans hz)

#print axioms reads_unique

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
