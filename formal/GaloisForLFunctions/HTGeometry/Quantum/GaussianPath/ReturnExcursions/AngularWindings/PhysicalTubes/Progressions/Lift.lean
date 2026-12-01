import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

/-! # Relative winding increments along a progression of fitting dates -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.AngularWindings.PhysicalTubes.Progressions
noncomputable section

/-- Residuals in a narrow box fix the relative winding increment at
every step. Telescoping then divides the endpoint uncertainty by the
number of steps, with one common scalar for all energy levels. -/
theorem lag_lift {I : Type*} [Nonempty I] (A d : I → ℝ) (p : ℕ → ℝ) (z : ℕ → I → ℤ)
    (a h x : ℝ) (m : ℕ) (hm : 0<m) (hx : 4*x<1)
    (hb : ∀ j≤m, ∀ i, |(a+(j:ℝ)*h)*A i-(d i+(z j i:ℝ))-p j|≤x/2) :
    ∃ β : ℝ, ∃ n : I → ℤ, ∀ i, |h*A i-(n i:ℝ)-β|≤x/(m:ℝ) := by
  classical
  let o : I := Classical.choice inferInstance
  let b (j : ℕ) (i : I) := (a+(j:ℝ)*h)*A i-(d i+(z j i:ℝ))-p j
  have bh (j : ℕ) (hj : j≤m) (i : I) : |b j i|≤x/2 := hb j hj i
  let k (j : ℕ) (i : I) := (z (j+1) i-z j i)-(z (j+1) o-z j o)
  have step (j : ℕ) (hj : j<m) (i : I) :
      |h*(A i-A o)-(k j i:ℝ)|≤2*x := by
    have he : h*(A i-A o)-(k j i:ℝ)=b (j+1) i-b j i-(b (j+1) o-b j o) := by
      dsimp only [b,k]; push_cast; ring
    rw [he]
    have bounds (u : I) : |b (j+1) u-b j u|≤x := by
      rw [sub_eq_add_neg]
      apply (abs_add_le ..).trans
      rw [abs_neg]
      linarith only [bh (j+1) hj u,bh j hj.le u]
    rw [sub_eq_add_neg]
    apply (abs_add_le ..).trans
    rw [abs_neg]
    linarith only [bounds i,bounds o]
  have fixed (j : ℕ) (hj : j<m) (i : I) : k j i=k 0 i := by
    obtain ⟨ha,hb'⟩ := abs_le.mp (step j hj i)
    obtain ⟨hc,hd⟩ := abs_le.mp (step 0 hm i)
    have h₁ : (k j i:ℝ)<(k 0 i:ℝ)+1 := by linarith only [ha,hd,hx]
    have h₂ : (k 0 i:ℝ)<(k j i:ℝ)+1 := by linarith only [hb',hc,hx]
    have h₃ : k j i<k 0 i+1 := by exact_mod_cast h₁
    have h₄ : k 0 i<k j i+1 := by exact_mod_cast h₂
    omega
  have telescope (j : ℕ) (hj : j≤m) (i : I) :
      (z j i-z 0 i)-(z j o-z 0 o)=(j:ℤ)*k 0 i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := fixed j hj i
      dsimp only [k] at hs
      rw [Nat.cast_succ,add_mul,one_mul,←ih (by omega)]
      dsimp only [k]
      omega
  let β := (p m-p 0+(z m o-z 0 o:ℤ))/(m:ℝ)
  refine ⟨β,k 0,fun i => ?_⟩
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hz : ((z m i:ℝ)-z 0 i)-((z m o:ℝ)-z 0 o)=(m:ℝ)*(k 0 i:ℝ) := by
    exact_mod_cast telescope m le_rfl i
  have he : h*A i-(k 0 i:ℝ)-β=(b m i-b 0 i)/(m:ℝ) := by
    dsimp only [b,β]
    push_cast
    field_simp [hm'.ne']
    linarith only [hz]
  rw [he,abs_div,abs_of_pos hm']
  apply div_le_div_of_nonneg_right _ hm'.le
  rw [sub_eq_add_neg]
  apply (abs_add_le ..).trans
  rw [abs_neg]
  linarith only [bh m le_rfl i,bh 0 (Nat.zero_le m) i]

#print axioms lag_lift
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.AngularWindings.PhysicalTubes.Progressions
