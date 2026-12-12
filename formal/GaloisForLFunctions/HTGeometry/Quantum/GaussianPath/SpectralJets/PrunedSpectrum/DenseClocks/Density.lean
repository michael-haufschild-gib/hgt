import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.DenseClocks.Transport

/-! # Sharp scalar return rate from a fixed-resolution upper bound -/

open Filter Topology MeasureTheory Set
open scoped Pointwise
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.DenseClocks
noncomputable section

private theorem scales {l x : ℝ} (hl : 0 < l) (hlx : l < x) (hx : x ≤ 1) :
    ∃ b : ℝ, 1 < b ∧ ∃ k L : ℕ, 0 < k ∧ k ≤ L ∧
      ((k:ℝ)+1)*k ≤ L*(x/2) ∧ l*L*(k+1:ℝ)*b^2 ≤ 2*(k:ℝ)^3 := by
  have hx' := hl.trans hlx
  have hh : ∀ᶠ b : ℝ in 𝓝 1, l*b^4 < x :=
    (show ContinuousAt (fun b : ℝ => l*b^4) 1 by fun_prop).eventually_lt continuousAt_const
      (by simpa using hlx)
  obtain ⟨b,hb,h'⟩ := (eventually_mem_nhdsWithin.and (hh.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 1)))).exists
  change 1 < b at hb
  have hb' := sub_pos.mpr hb
  obtain ⟨k,hk⟩ := exists_nat_gt (2/(b-1))
  have hk' := (div_lt_iff₀ hb').mp hk
  have hk₀ : 0 < k := Nat.cast_pos.mp ((by positivity : 0 < 2/(b-1)).trans hk)
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk₀
  let L := ⌈2*((k:ℝ)+1)*k/x⌉₊
  have hleft : 2*((k:ℝ)+1)*k ≤ L*x := (div_le_iff₀ hx').mp (Nat.le_ceil _)
  have hright : L*x ≤ 2*(k:ℝ)*(k+2) := by
    have hu : (L:ℝ) < 2*((k:ℝ)+1)*k/x + 1 := Nat.ceil_lt_add_one (by positivity)
    have hu' := mul_lt_mul_of_pos_right hu hx'
    rw [add_mul,div_mul_cancel₀ _ hx'.ne',one_mul] at hu'
    linarith only [hu',hx,hk₁]
  have hkl : k ≤ L := by
    have ha := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg L)
    exact Nat.cast_le (α:=ℝ) |>.mp (by linarith only [ha,hleft,hk₁,sq_nonneg (k:ℝ)])
  refine ⟨b,hb,k,L,hk₀,hkl,by linarith only [hleft],?_⟩
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hmul : ((k:ℝ)+2)*(k+1) ≤ (k*b)*(k*b) :=
    mul_le_mul (by linarith only [hk']) (by linarith only [hk']) (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ hx'
  calc
    _ = l*b^2*((k:ℝ)+1)*(L*x) := by ring
    _ ≤ l*b^2*((k:ℝ)+1)*(2*k*(k+2)) := mul_le_mul_of_nonneg_left hright (by positivity)
    _ = 2*k*l*b^2*(((k:ℝ)+2)*(k+1)) := by ring
    _ ≤ 2*k*l*b^2*((k*b)*(k*b)) := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = 2*(k:ℝ)^3*(l*b^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h'.le (by positivity)

private theorem recover (d : ℕ) {l L k b p S M V : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hk : 0 < k) (hb : 0 < b) (hp : 0 < p)
    (hprice : l*L*(k+1)*b^2 ≤ 2*k^3) (hsel : k^d*p ≤ 2*S*(b^d*p))
    (hdiff : 2^d*S^2 ≤ (k+1)^d*M) (hmass : M*(k^d*p) ≤ 4*V) :
    l^d*(L^d*p) ≤ 16*V := by
  have hsel' : k^d ≤ 2*S*b^d := le_of_mul_le_mul_right (hsel.trans_eq (by ring)) hp
  apply le_of_mul_le_mul_right _ (show 0 < (k+1)^d*(b^d)^2 by positivity)
  calc
    _ = (l*L*(k+1)*b^2)^d*p := by rw [mul_pow,mul_pow,mul_pow,←pow_mul,Nat.mul_comm d 2,pow_mul]; ring
    _ ≤ (2*k^3)^d*p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hprice d) hp.le
    _ = (k^d)^2*(2^d*(k^d*p)) := by rw [mul_pow,←pow_mul,Nat.mul_comm 3 d,pow_mul]; ring
    _ ≤ (2*S*b^d)^2*(2^d*(k^d*p)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsel' _) (by positivity)
    _ = (2^d*S^2)*(4*(b^d)^2*(k^d*p)) := by ring
    _ ≤ ((k+1)^d*M)*(4*(b^d)^2*(k^d*p)) := mul_le_mul_of_nonneg_right hdiff (by positivity)
    _ = (M*(k^d*p))*(4*(k+1)^d*(b^d)^2) := by ring
    _ ≤ 4*V*(4*(k+1)^d*(b^d)^2) := mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = _ := by ring

/-- Only a fixed grid of the phase torus is needed to recover the
sharp scalar exponent at the identity. The number of divisions
depends on the two arc widths alone, independently of dimension. -/
theorem density {l x : ℝ} (hl : 0 < l) (hlx : l < x) (hx : x ≤ 1) :
    ∃ L : ℕ, 0 < L ∧ ∃ b : ℝ, 1 < b ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (ω : I → ℝ) {T : ℝ}, 0 < T →
      (∀ z : Grid I L, mass ω T z ≤ (b/L)^Fintype.card I*T) →
      l^Fintype.card I*T ≤ 16*volume.real (returns ω x ∩ Icc 0 T) := by
  obtain ⟨b,hb,k,L,hk,hkl,hs,hprice⟩ := scales hl hlx hx
  have hL := hk.trans_le hkl
  have hb' := zero_lt_one.trans hb
  letI : NeZero L := NeZero.of_pos hL
  refine ⟨L,hL,b,hb,?_⟩
  intro I _ _ ω T ht hw
  let d := Fintype.card I
  let p := T/(L:ℝ)^d
  have hp : 0 < p := by unfold p; positivity
  have he : (L:ℝ)^d*p = T := mul_div_cancel₀ _ (by positivity)
  have hw' (z : Grid I L) : mass ω T z ≤ b^d*p := by
    apply (hw z).trans_eq
    rw [div_pow,div_mul_eq_mul_div,mul_div_assoc]
  obtain ⟨z,r,hr,s,ha,hsel,hrow⟩ := select k k hk (mass ω T) hp.le (by positivity) hw'
    (he.trans (mass_total ω ht.le).symm).le
  have hd : (2:ℝ)^d*(s.card:ℝ)^2 ≤ (k+1:ℝ)^d*(s-s).card := by
    exact_mod_cast difference_grid s (digits_width ha)
  have hm := return_mass hkl hs hx ha hr hrow
  exact (show l^d*T = l^d*((L:ℝ)^d*p) by rw [he]).le.trans
    (recover d hl (by positivity) (by positivity) hb' hp hprice hsel hd hm)

#print axioms density
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.DenseClocks
