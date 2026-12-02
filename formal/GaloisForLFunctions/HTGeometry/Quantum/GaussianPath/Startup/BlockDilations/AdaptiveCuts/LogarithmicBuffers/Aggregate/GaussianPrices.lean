import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.TimeScale

/-! # Gaussian tail exponents and commutator price at the ninth-root bond scale -/

open Real
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section

/-- The reciprocal square of this weight is the typical linear size of
the least bond among N candidates. -/
def seamWeight (N : ℕ) := (N:ℝ)^(1/18:ℝ)

theorem seamWeight_pos {N : ℕ} (hN : 0<N) : 0<seamWeight N :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

theorem seamWeight_sq {N : ℕ} : seamWeight N^2=(N:ℝ)^(1/9:ℝ) := by
  unfold seamWeight
  rw [show (1/9:ℝ)=(1/18:ℝ)*(2:ℕ) by norm_num,rpow_mul (Nat.cast_nonneg N),rpow_natCast]

theorem seamWeight_pow {N : ℕ} : seamWeight N^18=(N:ℝ) := by
  have h := rpow_mul (Nat.cast_nonneg (α:=ℝ) N) (1/18:ℝ) ((18:ℕ):ℝ)
  rw [rpow_natCast] at h
  norm_num at h
  exact h.symm

def typicalBox (f : ℝ) (N : ℕ) := 1/(f*seamWeight N^2)

theorem typicalBox_positive {f : ℝ} (hf : 0<f) {N : ℕ} (hN : 0<N) : 0<typicalBox f N :=
  one_div_pos.mpr (mul_pos hf (sq_pos_of_pos (seamWeight_pos hN)))

/-- Both the selected energy and the energy on its independent neighbours
exceed their cutoffs with probability at most exp(-q). -/
theorem buffer_energy_exponents {f : ℝ} (hf : 0<f) {N : ℕ} (hN : 0<N) (q : ℕ) :
    (2:ℝ)^q*exp (-((q:ℝ)*N*(2*f*typicalBox f N)^9))≤exp (-(q:ℝ)) ∧
    (sqrt 2)^(387*q)/exp (1600*q/4)≤exp (-(q:ℝ)) := by
  let z := seamWeight N
  have hz : 0<z := seamWeight_pos hN
  have he : (q:ℝ)*N*(2*f*typicalBox f N)^9=512*q := by
    change (q:ℝ)*N*(2*f*(1/(f*z^2)))^9=_
    calc
      (q:ℝ)*N*(2*f*(1/(f*z^2)))^9=(q:ℝ)*z^18*(2*f*(1/(f*z^2)))^9 := by
        rw [show z^18=(N:ℝ) from seamWeight_pow]
      _ = _ := by field_simp [hz.ne',hf.ne']; ring
  have ht : (2:ℝ)≤exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have hpow {x : ℝ} (hx : 0≤x) (h : x≤exp 1) (m : ℕ) : x^m≤exp (m:ℝ) := by
    simpa only [←exp_nat_mul,mul_one] using pow_le_pow_left₀ hx h m
  constructor
  · rw [he]
    apply (mul_le_mul_of_nonneg_right (hpow zero_le_two ht q) (exp_pos _).le).trans
    rw [←exp_add]
    apply exp_le_exp.mpr
    linarith only [Nat.cast_nonneg (α:=ℝ) q]
  · apply (div_le_div_of_nonneg_right (hpow (sqrt_nonneg 2) ((show sqrt (2:ℝ)≤2 by norm_num).trans ht) (387*q))
      (exp_pos _).le).trans
    rw [←exp_sub,Nat.cast_mul,Nat.cast_ofNat]
    apply exp_le_exp.mpr
    linarith only [Nat.cast_nonneg (α:=ℝ) q]

/-- Balancing cut and neighbouring energies leaves one power N^(-1/9)
in each buffer's contribution to the boundary commutator. -/
theorem buffer_energy_price {f : ℝ} (hf : 0<f) {N : ℕ} (hN : 0<N) (q : ℝ) :
    let z := seamWeight N
    84*(z^2*(18*q*(typicalBox f N)^2)+z⁻¹^2*(1600*q))=
      (84*(18/f^2+1600))*q/(N:ℝ)^(1/9:ℝ) := by
  intro z
  rw [←seamWeight_sq]
  change 84*(z^2*(18*q*(1/(f*z^2))^2)+z⁻¹^2*(1600*q))=84*(18/f^2+1600)*q/z^2
  have hz : z≠0 := (seamWeight_pos hN).ne'
  field_simp

#print axioms buffer_energy_exponents
#print axioms buffer_energy_price
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
