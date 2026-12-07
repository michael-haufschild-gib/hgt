import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.ScaledWindows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.BallisticWindows.SingleWindow

/-!
# Gaussian chains: blocks whose centre is a clean window

Cut the rows of the disorder into blocks of 16m+13 rows and compare the
couplings of a block with λ times the reference of the window of 4m+2 bonds
(-1 on the letters σ¹σ⁰ of the bonds to the right of the centre, 0 elsewhere).
If they agree up to λη, with 21 m (16m+11) η ≤ 1/50, the centre of the block
is a clean window for the chain with couplings divided by λ, whose dates are
those of the chain multiplied by λ:

  at the dates m - 1 ≤ 2λt ≤ m no unitary V of spread r, 16(r+2) ≤ m, has
  ‖exp(-itH) - zV‖ ≤ 1/20 for a phase z.

Every box of positive width is realised by some block of a long chain,
almost surely. With the box of the short-date spread floor this gives:
almost surely, for every horizon T and all large chains, at each date t ≤ T
no unitary of spread r ≤ t/8 - 2 is within 1/20 of the evolution.
-/

open Matrix Finset Real MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites RepeatedGates.PhysicalBlocks.CollectiveSignals
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
variable {n : ℕ}

/-- The tolerance of the short-date window of 4m+2 bonds is negligible up to
the date m/2. -/
theorem spreadEps_date {m : ℕ} {τ : ℝ} (hτ : 2*τ ≤ m) : τ*spreadEps (4*m+1) ≤ 1/100 := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hc : ((4*m+1:ℕ):ℝ)=4*(m:ℝ)+1 := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have hb : 2*(4*(m:ℝ)+1+2) ≤ (2*(4*(m:ℝ)+1+2))^(4*m+1+1) :=
    le_self_pow₀ (by linarith only [hm0]) (by omega)
  have h1 := mul_le_mul_of_nonneg_left hb (by linarith only [hm0] : (0:ℝ) ≤ 2*(4*(m:ℝ)+1+1))
  unfold spreadEps
  rw [hc,mul_one_div,div_le_iff₀ (by positivity)]
  linarith only [h1,hτ,hm0,mul_nonneg hm0 hm0]

theorem boxRadius_date (m : ℕ) : (m:ℝ)*(21*(16*(m:ℝ)+11)*boxRadius (4*m+1)) ≤ 1/50 := by
  have e : 21*(16*(m:ℝ)+11)*boxRadius (4*m+1)=spreadEps (4*m+1) := by
    rw [boxRadius]
    push_cast
    rw [mul_div_assoc',div_eq_iff (by positivity)]
    ring
  rw [e]
  have h := spreadEps_date (m := m) (τ := (m:ℝ)/2) (by linarith only [])
  linarith only [h]

/-- **A block in a scaled box around the window of 4m+2 bonds.** At the dates
m - 1 ≤ 2λt ≤ m no unitary of spread r, 16(r+2) ≤ m, is within 1/20 of the
evolution up to a phase. -/
theorem ballistic_floor_of_scaled_box (ω : PathPauliDisorder) {m r k : ℕ} {lam t η : ℝ}
    (hlam : 0 < lam) (hη : 0 ≤ η) (hηm : (m:ℝ)*(21*(16*(m:ℝ)+11)*η) ≤ 1/50)
    (hr : 16*(r+2) ≤ m) (hk : (4*(4*m+1)+9)*(k+1) ≤ n+2)
    (hbox : ∀ j, ω (blockCoord (4*m+1) (k,j)) ∈
      Set.Icc (lam*(boxCentre (4*m+1) j-η)) (lam*(boxCentre (4*m+1) j+η)))
    (ht1 : (m:ℝ)-1 ≤ 2*(lam*t)) (ht2 : 2*(lam*t) ≤ m)
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread r V) {z : ℂ}
    (hz : ‖z‖=1) :
    1/20 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  obtain ⟨R,hR⟩ : ∃ R : ℕ, R=4*m+1 := ⟨_,rfl⟩
  rw [←hR] at hk hbox
  have hbox' : ∀ j, lam⁻¹*ω (blockCoord R (k,j)) ∈
      Set.Icc (boxCentre R j-η) (boxCentre R j+η) := fun j =>
    ⟨(le_inv_mul_iff₀ hlam).mpr (hbox j).1,(inv_mul_le_iff₀ hlam).mpr (hbox j).2⟩
  have hval := blockSite_val (n := n) hk
  have hstep : (4*R+9)*(k+1)=(4*R+9)*k+(4*R+9) := by ring
  have hend : (blockSite (n := n) R k).val+R+1 ≤ n+1 := by
    rw [hval]
    omega
  have hg := good_of_couplings (pathPauliDisorderShell (fun x => lam⁻¹*ω x) n) (blockSite R k)
    (R := R) (p := 2*R+3) (by omega) hend hη
    (couplings_of_box (fun x => lam⁻¹*ω x) hk hbox')
  have e : 21*(2*((2*R+3:ℕ):ℝ)+1)*η=21*(16*(m:ℝ)+11)*η := by
    rw [hR]
    push_cast
    ring
  rw [e,hR] at hg
  rw [hR] at hend
  have hε : lam*t*(21*(16*(m:ℝ)+11)*η) ≤ 1/100 := by
    have h0 : 0 ≤ 21*(16*(m:ℝ)+11)*η := mul_nonneg (by positivity) hη
    have h1 := mul_le_mul_of_nonneg_right ht2 h0
    linarith only [h1,hηm]
  have h := ballistic_window_floor (pathPauliDisorderShell (fun x => lam⁻¹*ω x) n)
    (blockSite (4*m+1) k) hr (by omega) hend hg ht1 ht2 hε hV hspread hz
  rwa [disorderShell_scale,unitaryEvolution_smul_shell,←mul_assoc,inv_mul_cancel₀ hlam.ne',
    one_mul] at h

/-- **Every box occurs.** Almost surely every long chain has a block of
4R+9 rows whose couplings lie in a given box of positive width. -/
theorem block_in_box_eventually (R : ℕ) (lo hi : Fin (4*R+9) × PathPauliDirections → ℝ)
    (hbox : ∀ j, lo j < hi j) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∃ k, (4*R+9)*(k+1) ≤ n+2 ∧
      ∀ j, ω (blockCoord R (k,j)) ∈ Set.Icc (lo j) (hi j) := by
  obtain ⟨hq,hae⟩ := gaussian_disjoint_box_half_mass (blockCoord R) (blockCoord_injective R)
    lo hi hbox
  obtain ⟨q,hqd⟩ : ∃ q : ℝ, q=gaussianBoxMass lo hi/2 := ⟨_,rfl⟩
  rw [←hqd] at hq hae
  filter_upwards [hae] with ω hω
  have htend : Tendsto (fun n : ℕ => (n+2)/(4*R+9)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨(4*R+9)*b,fun n hn =>
      (Nat.le_div_iff_mul_le (by omega)).mpr (by
        rw [mul_comm]
        omega)⟩
  filter_upwards [htend.eventually hω,htend.eventually (eventually_ge_atTop 1)] with n hQ hM
  have hpos : 0 < ((Finset.range ((n+2)/(4*R+9))).filter
      (fun k => ∀ j, ω (blockCoord R (k,j)) ∈ Set.Icc (lo j) (hi j))).card := by
    have h1 : (0:ℝ) < q*(((n+2)/(4*R+9) : ℕ):ℝ) := mul_pos hq (Nat.cast_pos.mpr hM)
    exact_mod_cast lt_of_lt_of_le h1 hQ
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hpos
  exact ⟨k,(Nat.mul_le_mul_left (4*R+9) (Nat.succ_le_of_lt
    (mem_range.mp (mem_filter.mp hk).1))).trans (Nat.mul_div_le _ _),(mem_filter.mp hk).2⟩

/-- **The spread of a fit grows linearly with the date.** Almost surely, for
every horizon T and all large chains of K = n+2 sites: at each date t ≤ T no
unitary of spread r ≤ t/8 - 2 is within 1/20 of exp(-itH) up to a phase. -/
theorem gaussian_ballistic_spread_floor :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ T : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, t ≤ T →
      ∀ r : ℕ, 8*((r:ℝ)+2) ≤ t → ∀ V : Reg (n+2), V ∈ unitary (Reg (n+2)) → HasSpread r V →
        ∀ z : ℂ, ‖z‖=1 →
          1/20 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  have hall : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ k, (4*(4*m+1)+9)*(k+1) ≤ n+2 ∧ ∀ j, ω (blockCoord (4*m+1) (k,j)) ∈
        Set.Icc (boxCentre (4*m+1) j-boxRadius (4*m+1))
          (boxCentre (4*m+1) j+boxRadius (4*m+1)) :=
    ae_all_iff.mpr fun m => block_in_box_eventually (4*m+1) _ _
      (fun j => by linarith only [boxRadius_pos (4*m+1)])
  filter_upwards [hall] with ω hω T
  obtain ⟨M,hM⟩ : ∃ M : ℕ, M=⌈2*T⌉₊ := ⟨_,rfl⟩
  filter_upwards [(eventually_all_finset (Finset.range (M+1))).mpr fun m _ => hω m]
    with n hn t hT r hr V hV hspread z hz
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨m,hm⟩ : ∃ m : ℕ, m=⌈2*t⌉₊ := ⟨_,rfl⟩
  have hm2 : 2*t ≤ m := by
    rw [hm]
    exact Nat.le_ceil _
  have hm1 : (m:ℝ)-1 ≤ 2*t := by
    have h := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2*t by linarith only [hr,hr0])
    rw [←hm] at h
    linarith only [h]
  have hmM : m ≤ M := by
    rw [hm,hM]
    exact Nat.ceil_mono (by linarith only [hT])
  have hrm : 16*(r+2) ≤ m := by
    have h : ((16*(r+2):ℕ):ℝ) ≤ m := by
      push_cast
      linarith only [hr,hm2]
    exact_mod_cast h
  obtain ⟨k,hk,hbox⟩ := hn m (Finset.mem_range.mpr (Nat.lt_succ_of_le hmM))
  refine ballistic_floor_of_scaled_box ω one_pos (boxRadius_pos (4*m+1)).le (boxRadius_date m)
    hrm hk (fun j => ?_) ?_ ?_ hV hspread hz
  · rw [one_mul,one_mul]
    exact hbox j
  · rw [one_mul]
    exact hm1
  · rw [one_mul]
    exact hm2

#print axioms ballistic_floor_of_scaled_box
#print axioms gaussian_ballistic_spread_floor
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
