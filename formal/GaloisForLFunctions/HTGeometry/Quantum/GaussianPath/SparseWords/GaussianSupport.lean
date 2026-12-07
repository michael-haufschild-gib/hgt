import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.WeakSites
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.SqrtTwoRotation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.EnergyRotation.PauliFrames

/-!
# Support of the Pauli words seen on a Gaussian orbit

On a Gaussian chain of K sites the squared couplings are at most 4 log(BK)
and at most 48 K r² sites are weak at radius r. Inserting both into the
deterministic bound, support ≤ 2·(weak sites) + O(log(BK)/(δ r²)), and
choosing r⁴ = log(BK)/K shows that every Pauli word at squared distance
2(1-δ) from the orbit, at any date and with any phase, has at most of order
(K log K)^(1/2)/δ letters. The distance √2 is where the bound stops, and it
is attained at the date zero.

Consequences: two left Pauli corrections of one operator that are both
visited within 1/2 differ on at most of order (K log K)^(1/2) sites; at most
exp(O(K^(1/2) (log K)^(3/2))) corrections of one operator are ever visited;
and a word with support at least ηK stays at squared distance 2 - O(1/K)
from the orbit at every date.
-/

open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SparseWords
open EnergyRotation
noncomputable section

private theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 2*√x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith only [h]

/-- On one Gaussian draw, every Pauli word at squared distance 2(1-δ) from
the orbit of a long prefix has support at most of order (K log K)^(1/2)/δ,
uniformly in the word, the date and the phase. -/
theorem gaussian_pauli_support_sqrt_two :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let u := pathPauliDisorderShell ω n
      ∀ Q : Fin (n+2) → Option (Fin 3), ∀ t : ℝ, ∀ z : ℂ, ‖z‖=1 → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        ‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖^2 ≤ 2*(1-δ) →
        (δ*((labelSupport Q).card:ℝ))^2 ≤ C*((n+2:ℕ):ℝ)*log ((n+2:ℕ):ℝ) := by
  obtain ⟨B,hB,hA⟩ := gaussian_pauli_transverse_local
  refine ⟨2*(1764*π^2+96)^2,by positivity,?_⟩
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
    have h := log_le_two_sqrt (mul_pos hB hK0)
    have hsq : √(B*K) ≤ K/2 := Real.sqrt_le_iff.mpr ⟨by linarith only [hK0],by
      nlinarith only [mul_le_mul_of_nonneg_right hK4 hK0.le]⟩
    linarith only [h,hsq]
  have hL2 : L ≤ 2*log K := by
    rw [hLdef,Real.log_mul hB.ne' hK0.ne']
    linarith only [Real.log_le_log hB (by linarith only [hK4,hB] : B ≤ K)]
  have hK1 : 1 ≤ K := hL1.trans hLK
  have hLKpos : 0 < L/K := div_pos hL0 hK0
  -- the radius: s = r² with s² = L/K
  set s : ℝ := √(L/K) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hLKpos
  have hs2 : s^2=L/K := Real.sq_sqrt hLKpos.le
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hK0).mpr hLK)
  set r : ℝ := √s with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.mpr hs0
  have hr2 : r^2=s := Real.sq_sqrt hs0.le
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr hs1
  have hsr : s ≤ r := (Real.le_sqrt' hs0).mpr (by nlinarith only [hs0,hs1])
  have hKs2 : K*s^2=L := by
    rw [hs2]
    field_simp
  have hp2 : (K*s)^2=K*L := by
    rw [mul_pow,hs2]
    field_simp
  have hp0 : 0 ≤ K*s := (mul_pos hK0 hs0).le
  have hKL : K ≤ K*L := by nlinarith only [hL1,hK0]
  have hp : 1 ≤ K*s := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hp0 ?_
    rw [one_pow,hp2]
    exact hK1.trans hKL
  have hKr : 1 ≤ K*r := hp.trans (mul_le_mul_of_nonneg_left hsr hK0.le)
  have hlog : log K ≤ 2*K*r^2 := by
    rw [hr2]
    have h := log_le_two_sqrt hK0
    have hsq : √K ≤ K*s := Real.sqrt_le_iff.mpr ⟨hp0,by rw [hp2]; exact hKL⟩
    linarith only [h,hsq]
  have hWr : ((weakSites (pathPauliDisorderShell ω n) r).card:ℝ) ≤ 48*K*r^2 :=
    hw r hr0 hr1 hKr hlog
  have hSr : δ*r^2*(((labelSupport Q).card:ℝ)-
      2*((weakSites (pathPauliDisorderShell ω n) r).card:ℝ)) ≤ 1764*π^2*L := by
    have hβ : ∀ l, ((pathPauliDisorderShell ω n) l)^2 ≤ 4*L := hn.1
    have h := pauli_support_sqrt_two (pathPauliDisorderShell ω n) Q t z hz hδ hfit hβ hr0.le
    linarith only [h]
  rw [hr2] at hWr hSr
  have ha0 : (0:ℝ) ≤ (labelSupport Q).card := Nat.cast_nonneg _
  have hW0 : (0:ℝ) ≤ (weakSites (pathPauliDisorderShell ω n) r).card := Nat.cast_nonneg _
  set a : ℝ := ((labelSupport Q).card:ℝ) with hadef
  set W : ℝ := ((weakSites (pathPauliDisorderShell ω n) r).card:ℝ) with hWdef
  have h1 : δ*s*a ≤ (1764*π^2+96)*L := by
    have hsW : s*W ≤ s*(48*K*s) := mul_le_mul_of_nonneg_left hWr hs0.le
    have hδsW : δ*(s*W) ≤ 1*(s*W) := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hs0.le hW0)
    have e : s*(48*K*s)=48*L := by
      rw [←hKs2]
      ring
    linarith only [hSr,hsW,hδsW,e]
  have h0 : 0 ≤ δ*s*a := mul_nonneg (mul_nonneg hδ hs0.le) ha0
  have hsq := pow_le_pow_left₀ h0 h1 2
  have e2 : (δ*s*a)^2=(δ*a)^2*(L/K) := by
    rw [←hs2]
    ring
  rw [e2] at hsq
  have h3 := mul_le_mul_of_nonneg_right hsq hK0.le
  have e3 : (δ*a)^2*(L/K)*K=(δ*a)^2*L := by field_simp
  rw [e3] at h3
  have h4 : (δ*a)^2 ≤ (1764*π^2+96)^2*L*K :=
    le_of_mul_le_mul_right (h3.trans_eq (by ring)) hL0
  calc (δ*a)^2 ≤ (1764*π^2+96)^2*L*K := h4
    _ ≤ (1764*π^2+96)^2*(2*log K)*K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)) hK0.le
    _ = 2*(1764*π^2+96)^2*K*log K := by ring

/-- The same bound for a word within 1-δ of the orbit. -/
theorem gaussian_pauli_support :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let u := pathPauliDisorderShell ω n
      ∀ Q : Fin (n+2) → Option (Fin 3), ∀ t : ℝ, ∀ z : ℂ, ‖z‖=1 → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        ‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖ ≤ 1-δ →
        (δ*((labelSupport Q).card:ℝ))^2 ≤ C*((n+2:ℕ):ℝ)*log ((n+2:ℕ):ℝ) := by
  obtain ⟨C,hC,hA⟩ := gaussian_pauli_support_sqrt_two
  refine ⟨C,hC,?_⟩
  filter_upwards [hA] with ω hω
  filter_upwards [hω] with n hn
  intro u Q t z hz δ hδ hδ1 hfit
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hfit 2
  have hδ' : δ ≤ 1-(1-δ)^2/2 := by nlinarith only [hδ,hδ1]
  have h := hn Q t z hz (1-(1-δ)^2/2) (hδ.trans hδ') (by nlinarith only [sq_nonneg (1-δ)])
    (hsq.trans_eq (by ring))
  have ha : (0:ℝ) ≤ (labelSupport Q).card := Nat.cast_nonneg _
  exact (pow_le_pow_left₀ (mul_nonneg hδ ha) (mul_le_mul_of_nonneg_right hδ' ha) 2).trans h

/-- Two left Pauli corrections of one operator, each within 1/2 of the
orbit at some date, differ on at most of order (K log K)^(1/2) sites. -/
theorem gaussian_frame_diameter_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let H := pathHamiltonian (pathPauliDisorderShell ω n)
      ∀ X : Matrix (Fin (n+2) → Bool) (Fin (n+2) → Bool) ℂ,
      ∀ P Q : Fin (n+2) → Option (Fin 3), ∀ s t : ℝ, ∀ z w : ℂ, ‖z‖=1 → ‖w‖=1 →
      ‖unitaryEvolution H s-z • (finitePauliMatrix P*X)‖ ≤ 1/2 →
      ‖unitaryEvolution H t-w • (finitePauliMatrix Q*X)‖ ≤ 1/2 →
      ((univ.filter fun i => P i ≠ Q i).card:ℝ)^2 ≤ C*((n+2:ℕ):ℝ)*log ((n+2:ℕ):ℝ) := by
  obtain ⟨C,hC,hA⟩ := gaussian_pauli_support_sqrt_two
  refine ⟨4*C,by positivity,?_⟩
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

/-- Number of words within Hamming distance m of a word P, by an
exponential tilt of the distance. -/
private theorem card_hamming_le {K : ℕ} (F : Finset (Fin K → Option (Fin 3)))
    (P : Fin K → Option (Fin 3)) {θ m : ℝ} (hθ : 0 ≤ θ)
    (hF : ∀ Q ∈ F, ((univ.filter fun i => P i ≠ Q i).card:ℝ) ≤ m) :
    (F.card:ℝ) ≤ exp (3*exp (-θ)*K+θ*m) := by
  classical
  let w (i : Fin K) (a : Option (Fin 3)) : ℝ := if P i ≠ a then exp (-θ) else 1
  have hcol (i : Fin K) : ∑ a, w i a=1+3*exp (-θ) := by
    have h (a) : w i a=(if P i=a then 1-exp (-θ) else 0)+exp (-θ) := by
      by_cases he : P i=a <;> simp [w,he]
    simp only [h,sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,
      Fintype.card_option,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hrow (Q : Fin K → Option (Fin 3)) :
      (∏ i, w i (Q i))=exp (-θ*((univ.filter fun i => P i ≠ Q i).card:ℝ)) := by
    dsimp only [w]
    rw [←prod_filter,prod_const,←Real.exp_nat_mul]
    congr 1
    exact mul_comm _ _
  have hpart : (∑ Q : Fin K → Option (Fin 3),
      exp (-θ*((univ.filter fun i => P i ≠ Q i).card:ℝ)))=(1+3*exp (-θ))^K := by
    have h := Fintype.prod_sum w
    simpa only [hcol,prod_const,card_univ,Fintype.card_fin,hrow] using h.symm
  have he (Q) (hQ : Q ∈ F) :
      exp (-θ*m) ≤ exp (-θ*((univ.filter fun i => P i ≠ Q i).card:ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hF Q hQ) (neg_nonpos.mpr hθ))
  have h := (sum_le_sum he).trans (sum_le_sum_of_subset_of_nonneg (subset_univ F)
    (fun q _ _ => (Real.exp_pos _).le))
  rw [sum_const,nsmul_eq_mul,hpart] at h
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 1+3*exp (-θ))
    ((add_comm 1 (3*exp (-θ))).le.trans (Real.add_one_le_exp _)) K
  rw [←Real.exp_nat_mul] at hs
  have hh := (le_div_iff₀ (Real.exp_pos _)).mpr (h.trans hs)
  rw [←Real.exp_sub] at hh
  exact hh.trans_eq (by congr 1; ring)

/-- Among the 4^K left Pauli corrections of one operator, the orbit visits
at most exp(3 + (C K log K)^(1/2) log K) within 1/2. -/
theorem gaussian_frame_count_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let H := pathHamiltonian (pathPauliDisorderShell ω n)
      ∀ X : Matrix (Fin (n+2) → Bool) (Fin (n+2) → Bool) ℂ,
      ∀ F : Finset (Fin (n+2) → Option (Fin 3)),
        (∀ Q ∈ F, ∃ t : ℝ, ∃ z : ℂ, ‖z‖=1 ∧
          ‖unitaryEvolution H t-z • (finitePauliMatrix Q*X)‖ ≤ 1/2) →
        (F.card:ℝ) ≤
          exp (3+√(C*((n+2:ℕ):ℝ)*log ((n+2:ℕ):ℝ))*log ((n+2:ℕ):ℝ)) := by
  obtain ⟨C,hC,hA⟩ := gaussian_frame_diameter_sqrt
  refine ⟨C,hC,?_⟩
  filter_upwards [hA] with ω hω
  filter_upwards [hω] with n hn
  intro H X F hF
  rcases F.eq_empty_or_nonempty with h0|h0
  · rw [h0,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  obtain ⟨P,hP⟩ := h0
  obtain ⟨s,z,hz,hs⟩ := hF P hP
  have hK1 : (1:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+2 by omega)
  have hK0 : (0:ℝ) < ((n+2:ℕ):ℝ) := by positivity
  have hθ : 0 ≤ log ((n+2:ℕ):ℝ) := Real.log_nonneg hK1
  have hdist (Q) (hQ : Q ∈ F) : ((univ.filter fun i => P i ≠ Q i).card:ℝ) ≤
      √(C*((n+2:ℕ):ℝ)*log ((n+2:ℕ):ℝ)) := by
    obtain ⟨t,w,hw,ht⟩ := hF Q hQ
    exact (le_abs_self _).trans (Real.abs_le_sqrt (hn X P Q s t z w hz hw hs ht))
  apply (card_hamming_le F P hθ hdist).trans_eq
  congr 1
  rw [Real.exp_neg,Real.exp_log hK0,mul_assoc,inv_mul_cancel₀ hK0.ne',mul_one,
    mul_comm (log _)]

/-- A Pauli word with support at least ηK stays at squared distance
2 - C/K from the orbit: uniformly in the date and the phase, its distance
tends to √2, the value attained at the date zero. -/
theorem gaussian_extensive_pauli_sqrt_two {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let H := pathHamiltonian (pathPauliDisorderShell ω n)
      ∀ Q : Fin (n+2) → Option (Fin 3), η*(n+2:ℕ) ≤ ((labelSupport Q).card:ℝ) →
        ∀ t : ℝ, ∀ z : ℂ, ‖z‖=1 →
          (2-‖unitaryEvolution H t-z • finitePauliMatrix Q‖^2)*(n+2:ℕ) ≤ C := by
  obtain ⟨c,hc,hfield⟩ := extensive_field_mass hη
  obtain ⟨_,b,_,hb,hm⟩ := gaussian_path_eventual_coefficient_mass
  refine ⟨21*π^2*b/(2*c^2),by positivity,?_⟩
  filter_upwards [hfield,hm] with ω hf hm
  filter_upwards [hf,hm] with n hf hm
  intro H Q hQ t z hz
  obtain ⟨S,j,ha,hs⟩ := hf Q hQ
  let u := pathPauliDisorderShell ω n
  let d := ‖unitaryEvolution H t-z • finitePauliMatrix Q‖
  let K : ℝ := (n+2:ℕ)
  have hK : 0 < K := by dsimp only [K]; positivity
  change (2-d^2)*K ≤ _
  by_cases hd : 0 ≤ 1-d^2/2
  · have hp := transverse_of_rotation u Q S j ha (f:=1-d^2/2)
      (energy_rotation_sqrt_two ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
        ⟨finitePauliMatrix Q,finitePauliMatrix_mem_unitary Q⟩ t z hz)
    have hsq := pow_le_pow_left₀ (mul_nonneg hc.le hK.le) hs 2
    have h := (mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hd)).trans hp
    have hlast := h.trans (mul_le_mul_of_nonneg_left hm.2 (by positivity))
    change 16*(1-d^2/2)*(c*K)^2 ≤ 84*π^2*(b*K) at hlast
    apply (le_div_iff₀ (by positivity)).mpr
    apply (mul_le_mul_iff_left₀ hK).mp
    linarith only [hlast]
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hd]) hK.le).trans (by positivity)

#print axioms gaussian_pauli_support_sqrt_two
#print axioms gaussian_frame_count_sqrt
#print axioms gaussian_extensive_pauli_sqrt_two
end
end GaloisForLFunctions.HTGeometry.SparseWords
