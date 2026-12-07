import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.GaussianSupport
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AlternatingBondProbe

/-!
# A unitary near the orbit that maps the chain to a chain changes it by a bounded operator

For two chains H(u), H(v) the operator distance controls the ℓ¹ distance of
the couplings: product states isolate the onsite couplings of one direction
and, on alternate bonds, the bond couplings of one pair of directions, so
∑|u_l - v_l| ≤ 21 ‖H(u) - H(v)‖. The commutator is bounded the other way:
each term of H(v) - H(u) fails to commute with at most 42 terms of H(u), so
‖[H(u), H(v)]‖ ≤ 84 b ∑|u_l - v_l| with b the largest coupling of u.

The commutator is therefore linear in ‖H(u) - H(v)‖, and the energy rotation
law, which is quadratic in it, gives a bound that does not grow with the
number of sites: if V H(u) V* = H(v) and V is at squared distance 2(1-δ)
from the evolution at some date, up to a phase, then

  δ ‖H(u) - H(v)‖ ≤ 441 π² b,   δ ∑|u_l - v_l| ≤ 9261 π² b.

For a Pauli word Q this bounds the total reversed coupling. All letters of
Q except 9261 π² b/(2 δ r) of them sit on sites with two onsite couplings
below r, and on Gaussian disorder the support of Q is at most of order
(K log K)^(1/3)/δ.
-/

open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SparseWords
open EnergyRotation
noncomputable section
variable {n : ℕ}

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

/-- The ℓ¹ distance of the couplings of two chains is at most 21 times
their operator distance. -/
theorem l1_le_pathHamiltonian_dist (u v : PathShell n) :
    ∑ l, |u l-v l| ≤ 21*‖pathHamiltonian u-pathHamiltonian v‖ := by
  have hon : ∑ s : Fin (n+2), ∑ a : Fin 3, |u (.inl (s,a))-v (.inl (s,a))| ≤
      3*‖pathHamiltonian u-pathHamiltonian v‖ := by
    rw [sum_comm]
    have h (a : Fin 3) : ∑ s : Fin (n+2), |u (.inl (s,a))-v (.inl (s,a))| ≤
        ‖pathHamiltonian u-pathHamiltonian v‖ :=
      signed_onsite_sum_le_pathHamiltonian_dist u v fun _ => a
    apply (sum_le_sum fun a _ => h a).trans_eq
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have hbond : ∑ e : Fin (n+1), ∑ a : Fin 3 × Fin 3, |u (.inr (e,a))-v (.inr (e,a))| ≤
      18*‖pathHamiltonian u-pathHamiltonian v‖ := by
    rw [sum_comm]
    have h (a : Fin 3 × Fin 3) : ∑ e : Fin (n+1), |u (.inr (e,a))-v (.inr (e,a))| ≤
        2*‖pathHamiltonian u-pathHamiltonian v‖ := by
      have h0 : (∑ e : Fin (n+1),
          if (e.val+0)%2=0 then |u (.inr (e,a))-v (.inr (e,a))| else 0) ≤
          ‖pathHamiltonian u-pathHamiltonian v‖ :=
        alternating_bond_abs_sum_le_pathHamiltonian_dist u v 0 a
      have h1 : (∑ e : Fin (n+1),
          if (e.val+1)%2=0 then |u (.inr (e,a))-v (.inr (e,a))| else 0) ≤
          ‖pathHamiltonian u-pathHamiltonian v‖ :=
        alternating_bond_abs_sum_le_pathHamiltonian_dist u v 1 a
      have hsplit : ∑ e : Fin (n+1), |u (.inr (e,a))-v (.inr (e,a))| =
          (∑ e : Fin (n+1), if (e.val+0)%2=0 then |u (.inr (e,a))-v (.inr (e,a))| else 0)+
          ∑ e : Fin (n+1), if (e.val+1)%2=0 then |u (.inr (e,a))-v (.inr (e,a))| else 0 := by
        rw [←sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        rcases Nat.mod_two_eq_zero_or_one e.val with h|h
        · rw [if_pos (by omega),if_neg (by omega),add_zero]
        · rw [if_neg (by omega),if_pos (by omega),zero_add]
      rw [hsplit]
      linarith only [h0,h1]
    apply (sum_le_sum fun a _ => h a).trans_eq
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact (add_le_add hon hbond).trans_eq (by ring)

/-- The commutator of two chains is at most 84 times the largest coupling
of one of them times the ℓ¹ distance of their couplings. -/
theorem norm_commutator_le_l1 (u v : PathShell n) {b : ℝ} (hb : ∀ l, |u l| ≤ b) :
    ‖pathHamiltonian u*pathHamiltonian v-pathHamiltonian v*pathHamiltonian u‖ ≤
      84*b*∑ l, |u l-v l| := by
  classical
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb (.inl (0,0)))
  have hm (l : PathLabel n) : localMass u l ≤ 42*b := by
    rw [localMass]
    apply (sum_le_sum fun q _ => hb q).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pathOverlaps_card_le l) hb0
  have h : ∑ l, |v l-u l| * localMass u l ≤ ∑ l, |u l-v l| * (42*b) :=
    sum_le_sum fun l _ => by
      rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hm l) (abs_nonneg _)
  rw [←sum_mul] at h
  linarith only [h,norm_commutator_le_localMass u v]

/-- A unitary carrying the chain H(u) to the chain H(v), at squared distance
2(1-δ) from the evolution of H(u) at some date and up to a phase, changes
the chain by an operator of norm at most 441π²b/δ. -/
theorem energy_change_of_intertwiner (u v : PathShell n) {V : Reg (n+2)}
    (hV : V ∈ unitary (Reg (n+2)))
    (hconj : V*pathHamiltonian u*star V=pathHamiltonian v) (t : ℝ) (z : ℂ) (hz : ‖z‖=1)
    {δ : ℝ} (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2 ≤ 2*(1-δ))
    {b : ℝ} (hb : ∀ l, |u l| ≤ b) :
    δ*‖pathHamiltonian u-pathHamiltonian v‖ ≤ 441*π^2*b := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb (.inl (0,0)))
  have hrot : 4*(1-‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2/2)*
      ‖pathHamiltonian u-V*pathHamiltonian u*star V‖^2 ≤
      π^2*‖pathHamiltonian u*(V*pathHamiltonian u*star V)-
        V*pathHamiltonian u*star V*pathHamiltonian u‖ :=
    energy_rotation_sqrt_two ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩ ⟨V,hV⟩ t z hz
  rw [hconj] at hrot
  have hc := (norm_commutator_le_l1 u v hb).trans
    (mul_le_mul_of_nonneg_left (l1_le_pathHamiltonian_dist u v)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 84) hb0))
  have hD0 : 0 ≤ ‖pathHamiltonian u-pathHamiltonian v‖ := norm_nonneg _
  generalize ‖pathHamiltonian u-pathHamiltonian v‖=D at hrot hc hD0 ⊢
  generalize ‖pathHamiltonian u*pathHamiltonian v-pathHamiltonian v*pathHamiltonian u‖=c
    at hrot hc
  have h1 := mul_le_mul_of_nonneg_right
    (by linarith only [hfit] :
      4*δ ≤ 4*(1-‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2/2)) (sq_nonneg D)
  have h2 := mul_le_mul_of_nonneg_left hc (sq_nonneg π)
  rcases hD0.eq_or_lt with h0|hpos
  · rw [←h0,mul_zero]
    exact mul_nonneg (by positivity) hb0
  · have h3 : (4*δ*D)*D ≤ (1764*π^2*b)*D := by linarith only [h1,hrot,h2]
    linarith only [le_of_mul_le_mul_right h3 hpos]

/-- The couplings of the two chains differ by at most 9261π²b/δ in ℓ¹. -/
theorem coupling_change_of_intertwiner (u v : PathShell n) {V : Reg (n+2)}
    (hV : V ∈ unitary (Reg (n+2)))
    (hconj : V*pathHamiltonian u*star V=pathHamiltonian v) (t : ℝ) (z : ℂ) (hz : ‖z‖=1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2 ≤ 2*(1-δ))
    {b : ℝ} (hb : ∀ l, |u l| ≤ b) :
    δ*∑ l, |u l-v l| ≤ 9261*π^2*b := by
  have h := energy_change_of_intertwiner u v hV hconj t z hz hfit hb
  have hl := mul_le_mul_of_nonneg_left (l1_le_pathHamiltonian_dist u v) hδ
  linarith only [h,hl]

section Words
variable (u : PathShell n) (Q : Fin (n+2) → Option (Fin 3))

/-- A Pauli word at squared distance 2(1-δ) from the orbit reverses
couplings of total size at most 9261π²b/(2δ). -/
theorem pauli_reversed_mass (t : ℝ) (z : ℂ) (hz : ‖z‖=1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖^2 ≤ 2*(1-δ))
    {b : ℝ} (hb : ∀ l, |u l| ≤ b) :
    δ*‖pathHamiltonian u-pathHamiltonian (flipShell Q u)‖ ≤ 441*π^2*b ∧
      δ*∑ l, |u l-flipShell Q u l| ≤ 9261*π^2*b :=
  ⟨energy_change_of_intertwiner u (flipShell Q u) (finitePauliMatrix_mem_unitary Q)
      (conj_shell Q u) t z hz hfit hb,
    coupling_change_of_intertwiner u (flipShell Q u) (finitePauliMatrix_mem_unitary Q)
      (conj_shell Q u) t z hz hδ hfit hb⟩

/-- Every letter on a site with a transverse onsite coupling of size r
reverses coupling 2r. -/
theorem strong_le_l1 {r : ℝ} :
    2*r*(strongSites u Q r).card ≤ ∑ l, |u l-flipShell Q u l| := by
  classical
  have hsite (s) (hs : s ∈ strongSites u Q r) :
      2*r ≤ ∑ a : Fin 3, |u (.inl (s,a))-flipShell Q u (.inl (s,a))| := by
    obtain ⟨j,hQ,hj,hrj⟩ := (mem_filter.mp hs).2
    have he : |u (.inl (s,j))-flipShell Q u (.inl (s,j))|=2*|u (.inl (s,j))| := by
      rw [flipShell_apply,flipSign_onsite Q s j hQ hj,neg_one_mul,sub_neg_eq_add,←two_mul,
        abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc 2*r ≤ 2*|u (.inl (s,j))| := by linarith only [hrj]
      _ = |u (.inl (s,j))-flipShell Q u (.inl (s,j))| := he.symm
      _ ≤ _ := single_le_sum
        (f := fun a : Fin 3 => |u (.inl (s,a))-flipShell Q u (.inl (s,a))|)
        (fun _ _ => abs_nonneg _) (mem_univ j)
  calc 2*r*(strongSites u Q r).card=∑ _s ∈ strongSites u Q r, 2*r := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ s ∈ strongSites u Q r, ∑ a : Fin 3, |u (.inl (s,a))-flipShell Q u (.inl (s,a))| :=
        sum_le_sum hsite
    _ ≤ ∑ s, ∑ a : Fin 3, |u (.inl (s,a))-flipShell Q u (.inl (s,a))| :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ ∑ l, |u l-flipShell Q u l| := by
        rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

/-- All letters of a word at squared distance 2(1-δ) from the orbit, except
9261π²b/(2δr) of them, sit on sites with two onsite couplings below r. -/
theorem pauli_strong_letters (t : ℝ) (z : ℂ) (hz : ‖z‖=1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖^2 ≤ 2*(1-δ))
    {b : ℝ} (hb : ∀ l, |u l| ≤ b) {r : ℝ} (hr : 0 ≤ r) :
    2*δ*r*((labelSupport Q).card-(weakSites u r).card) ≤ 9261*π^2*b := by
  classical
  have hcard : ((labelSupport Q).card:ℝ) ≤ (strongSites u Q r).card+(weakSites u r).card := by
    exact_mod_cast (card_le_card (support_subset u Q r)).trans (card_union_le _ _)
  have hs := strong_le_l1 u Q (r := r)
  have hm := (pauli_reversed_mass u Q t z hz hδ hfit hb).2
  have h1 := mul_le_mul_of_nonneg_left
    (by linarith only [hcard] :
      ((labelSupport Q).card:ℝ)-(weakSites u r).card ≤ (strongSites u Q r).card)
    (mul_nonneg zero_le_two hr)
  have h2 := mul_le_mul_of_nonneg_left (h1.trans hs) hδ
  linarith only [h2,hm]

end Words

/-- On one Gaussian draw and for every long prefix: a Pauli word at squared
distance 2(1-δ) from the orbit, at any date and for any phase, changes the
chain by an operator of norm at most 882π²(log(BK))^(1/2)/δ, and all but
9261π²(log(BK))^(1/2)/(δr) of its letters sit on weak sites of radius r. -/
theorem gaussian_pauli_energy_change :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let u := pathPauliDisorderShell ω n
      ∀ Q : Fin (n+2) → Option (Fin 3), ∀ t : ℝ, ∀ z : ℂ, ‖z‖=1 → ∀ δ : ℝ, 0 ≤ δ →
        ‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖^2 ≤ 2*(1-δ) →
        δ*‖pathHamiltonian u-
            finitePauliMatrix Q*pathHamiltonian u*star (finitePauliMatrix Q)‖ ≤
          882*π^2*√(log (B*((n+2:ℕ):ℝ))) ∧
        ∀ r : ℝ, 0 ≤ r → δ*r*((labelSupport Q).card-(weakSites u r).card) ≤
          9261*π^2*√(log (B*((n+2:ℕ):ℝ))) := by
  obtain ⟨B,hB,hA⟩ := gaussian_pauli_transverse_local
  refine ⟨B,hB,?_⟩
  filter_upwards [hA] with ω hω
  filter_upwards [hω] with n hn
  intro u Q t z hz δ hδ hfit
  have hb (l : PathLabel n) : |u l| ≤ 2*√(log (B*((n+2:ℕ):ℝ))) := by
    have h := Real.abs_le_sqrt (hn.1 l)
    rwa [show (4:ℝ)*log (B*((n+2:ℕ):ℝ))=2^2*log (B*((n+2:ℕ):ℝ)) by norm_num,
      Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)] at h
  have h1 := (pauli_reversed_mass u Q t z hz hδ hfit hb).1
  rw [←conj_shell] at h1
  refine ⟨by linarith only [h1],fun r hr => ?_⟩
  linarith only [pauli_strong_letters u Q t z hz hδ hfit hb hr]

private theorem log_le_twice_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 2*√x-2 := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith only [h]

/-- On one Gaussian draw, every Pauli word at squared distance 2(1-δ) from
the orbit of a long prefix has support at most of order (K log K)^(1/3)/δ,
uniformly in the word, the date and the phase. -/
theorem gaussian_pauli_support_cube :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let u := pathPauliDisorderShell ω n
      ∀ Q : Fin (n+2) → Option (Fin 3), ∀ t : ℝ, ∀ z : ℂ, ‖z‖=1 → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        ‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖^2 ≤ 2*(1-δ) →
        (δ*((labelSupport Q).card:ℝ))^3 ≤ C*((n+2:ℕ):ℝ)*log ((n+2:ℕ):ℝ) := by
  obtain ⟨B,hB,hA⟩ := gaussian_pauli_energy_change
  refine ⟨2*(9261*π^2+48)^3,by positivity,?_⟩
  filter_upwards [hA,gaussian_weak_sites] with ω hω hweak
  filter_upwards [hω,hweak,eventually_ge_atTop ⌈exp 1/B+4*B⌉₊] with n hn hw hN
  intro u Q t z hz δ hδ hδ1 hfit
  set K : ℝ := ((n+2:ℕ):ℝ) with hKdef
  have hKN : exp 1/B+4*B ≤ K := by
    have h1 : exp 1/B+4*B ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    rw [hKdef]
    push_cast
    linarith only [h1]
  have hdiv : 0 < exp 1/B := div_pos (exp_pos 1) hB
  have hK4 : 4*B ≤ K := by linarith only [hKN,hdiv]
  have hK0 : 0 < K := by linarith only [hK4,hB]
  have hBK : exp 1 ≤ B*K := by
    have h : exp 1/B ≤ K := by linarith only [hKN,hB]
    calc exp 1 = B*(exp 1/B) := by field_simp
      _ ≤ B*K := mul_le_mul_of_nonneg_left h hB.le
  set L : ℝ := log (B*K) with hLdef
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le (mul_pos hB hK0)).mpr hBK
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  have hLK : L ≤ K := by
    have h := log_le_twice_sqrt (mul_pos hB hK0)
    have hsq : √(B*K) ≤ K/2 := Real.sqrt_le_iff.mpr ⟨by linarith only [hK0],by
      nlinarith only [mul_le_mul_of_nonneg_right hK4 hK0.le]⟩
    linarith only [h,hsq]
  have hL2 : L ≤ 2*log K := by
    rw [hLdef,Real.log_mul hB.ne' hK0.ne']
    linarith only [Real.log_le_log hB (by linarith only [hK4,hB] : B ≤ K)]
  have hK1 : 1 ≤ K := hL1.trans hLK
  have hKL : K ≤ K*L := by nlinarith only [hL1,hK0]
  set σ : ℝ := √L with hσdef
  have hσ2 : σ^2=L := Real.sq_sqrt hL0.le
  have hσ1 : 1 ≤ σ := (Real.le_sqrt' one_pos).mpr (by rw [one_pow]; exact hL1)
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos hσ1
  have hσK : σ ≤ K := by nlinarith only [hσ1,hσ2,hLK,sq_nonneg (σ-1)]
  have hx0 : 0 < σ/K := div_pos hσ0 hK0
  have hKσ : K*(σ/K)=σ := by field_simp
  -- the radius ρ with ρ³ = (log(BK))^(1/2)/K
  obtain ⟨ρ,hρdef⟩ : ∃ ρ : ℝ, ρ=(σ/K)^((1:ℝ)/3) := ⟨_,rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    exact Real.rpow_pos_of_pos hx0 _
  have hρ3 : ρ^3=σ/K := by
    rw [hρdef,←Real.rpow_natCast,←Real.rpow_mul hx0.le]
    norm_num
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef]
    exact Real.rpow_le_one hx0.le ((div_le_one hK0).mpr hσK) (by norm_num)
  have hKρ3 : K*ρ^3=σ := by rw [hρ3,hKσ]
  have hKr : 1 ≤ K*ρ := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (mul_pos hK0 hρ0).le ?_
    rw [one_pow,mul_pow,hρ3]
    have e : K^3*(σ/K)=K^2*σ := by
      calc K^3*(σ/K)=K^2*(K*(σ/K)) := by ring
        _ = K^2*σ := by rw [hKσ]
    rw [e]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) hσ1
  obtain ⟨y,hydef⟩ : ∃ y : ℝ, y=K*ρ^2 := ⟨_,rfl⟩
  have hy0 : 0 < y := by
    rw [hydef]
    positivity
  have hy3 : y^3=K*L := by
    calc y^3=K*(K*ρ^3)^2 := by rw [hydef]; ring
      _ = K*L := by rw [hKρ3,hσ2]
  have hlog : log K ≤ 2*K*ρ^2 := by
    have h1 : log K ≤ log (y^3) := by
      rw [hy3]
      exact Real.log_le_log hK0 hKL
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 := log_le_twice_sqrt hy0
    have h3 : 0 ≤ (√y-3/2)^2 := sq_nonneg _
    have h4 : (√y)^2=y := Real.sq_sqrt hy0.le
    rw [show 2*K*ρ^2=2*y by rw [hydef]; ring]
    linarith only [h1,h2,h3,h4]
  have hWr : ((weakSites (pathPauliDisorderShell ω n) ρ).card:ℝ) ≤ 48*K*ρ^2 :=
    hw ρ hρ0 hρ1 hKr hlog
  have hS : δ*ρ*(((labelSupport Q).card:ℝ)-
      ((weakSites (pathPauliDisorderShell ω n) ρ).card:ℝ)) ≤ 9261*π^2*σ :=
    (hn Q t z hz δ hδ hfit).2 ρ hρ0.le
  have ha0 : (0:ℝ) ≤ (labelSupport Q).card := Nat.cast_nonneg _
  have hW0 : (0:ℝ) ≤ (weakSites (pathPauliDisorderShell ω n) ρ).card := Nat.cast_nonneg _
  generalize ((labelSupport Q).card:ℝ)=a at hS ha0 ⊢
  generalize ((weakSites (pathPauliDisorderShell ω n) ρ).card:ℝ)=W at hS hWr hW0
  have h1 : δ*ρ*a ≤ (9261*π^2+48)*σ := by
    have hρW : ρ*W ≤ ρ*(48*K*ρ^2) := mul_le_mul_of_nonneg_left hWr hρ0.le
    have hδρW : δ*(ρ*W) ≤ 1*(ρ*W) := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hρ0.le hW0)
    have e : ρ*(48*K*ρ^2)=48*σ := by
      rw [←hKρ3]
      ring
    linarith only [hS,hρW,hδρW,e]
  have h0 : 0 ≤ δ*ρ*a := mul_nonneg (mul_nonneg hδ hρ0.le) ha0
  have hcube := pow_le_pow_left₀ h0 h1 3
  have e2 : (δ*ρ*a)^3=(δ*a)^3*(σ/K) := by
    rw [←hρ3]
    ring
  rw [e2] at hcube
  have h3 := mul_le_mul_of_nonneg_right hcube hK0.le
  have e3 : (δ*a)^3*(σ/K)*K=(δ*a)^3*σ := by
    rw [mul_assoc,mul_comm (σ/K) K,hKσ]
  rw [e3] at h3
  have h4 : (δ*a)^3 ≤ (9261*π^2+48)^3*L*K :=
    le_of_mul_le_mul_right (h3.trans_eq (by rw [←hσ2]; ring)) hσ0
  calc (δ*a)^3 ≤ (9261*π^2+48)^3*L*K := h4
    _ ≤ (9261*π^2+48)^3*(2*log K)*K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by positivity)) hK0.le
    _ = 2*(9261*π^2+48)^3*K*log K := by ring

/-- Two left Pauli corrections of one operator, each within 1/2 of the
orbit at some date, differ on at most of order (K log K)^(1/3) sites. -/
theorem gaussian_frame_diameter_cube :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let H := pathHamiltonian (pathPauliDisorderShell ω n)
      ∀ X : Matrix (Fin (n+2) → Bool) (Fin (n+2) → Bool) ℂ,
      ∀ P Q : Fin (n+2) → Option (Fin 3), ∀ s t : ℝ, ∀ z w : ℂ, ‖z‖=1 → ‖w‖=1 →
      ‖unitaryEvolution H s-z • (finitePauliMatrix P*X)‖ ≤ 1/2 →
      ‖unitaryEvolution H t-w • (finitePauliMatrix Q*X)‖ ≤ 1/2 →
      ((univ.filter fun i => P i ≠ Q i).card:ℝ)^3 ≤ C*((n+2:ℕ):ℝ)*log ((n+2:ℕ):ℝ) := by
  obtain ⟨C,hC,hA⟩ := gaussian_pauli_support_cube
  refine ⟨8*C,by positivity,?_⟩
  filter_upwards [hA] with ω hω
  filter_upwards [hω] with n hn
  intro H X P Q s t z w hz hw hp hq
  let R := optMulLabel Q P
  let a := optPhaseProd Q P
  let A := finitePauliMatrix P*X
  have hpq : finitePauliMatrix Q*finitePauliMatrix P=a • finitePauliMatrix R :=
    finitePauliMatrix_mul' Q P
  have hU := mul_mem (finitePauliMatrix_mem_unitary Q) (finitePauliMatrix_mem_unitary P)
  have ha := CStarRing.norm_of_mem_unitary hU
  rw [hpq,norm_smul,norm_finitePauliMatrix,mul_one] at ha
  have hright : a • (finitePauliMatrix R*A)=finitePauliMatrix Q*X := by
    rw [←Matrix.smul_mul,←hpq]
    dsimp only [A]
    rw [mul_assoc,←mul_assoc (finitePauliMatrix P),finitePauliMatrix_mul_self,one_mul]
  have hwa : ‖w*a‖=1 := by rw [norm_mul,hw,ha,one_mul]
  have hfit : ‖unitaryEvolution H t-(w*a) • (finitePauliMatrix R*A)‖ ≤ 1/2 := by
    rwa [←smul_smul,hright]
  obtain ⟨v,hv,hvfit⟩ := pauli_lag (⟨H,isSelfAdjoint_pathHamiltonian _⟩) R A s t z (w*a) hz hwa
  have hone : ‖unitaryEvolution H (t-s)-v • finitePauliMatrix R‖ ≤ 1 :=
    hvfit.trans (by linarith only [hp,hfit])
  have hr := hn R (t-s) v hv (1/2) (by norm_num) (by norm_num)
    ((pow_le_one₀ (norm_nonneg _) hone).trans_eq (by norm_num))
  have hs : labelSupport R=univ.filter fun i => P i ≠ Q i := by
    ext i
    simp only [mem_labelSupport,R,optMulLabel,ne_eq,optMul_eq_none_iff,mem_filter,mem_univ,true_and]
    exact not_congr eq_comm
  rw [hs] at hr
  linarith only [hr]

#print axioms energy_change_of_intertwiner
#print axioms gaussian_pauli_energy_change
#print axioms gaussian_pauli_support_cube
#print axioms gaussian_frame_diameter_cube
end
end GaloisForLFunctions.HTGeometry.SparseWords
