import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Local

/-! # A tunable exceptional probability for selected gradients -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
noncomputable section

def threshold (M K : ℕ) : ℝ := 1/(M:ℝ)^(96*K)

private theorem cost {M K : ℕ} (hK : 2 ≤ K) (hm : K ≤ M) {v : ℝ}
    (h : (1/(M:ℝ)^6)^(K^2) ≤ ((2^K:ℕ):ℝ)^K * ((M:ℝ)^3)^(K^2) * v) :
    (K.factorial:ℝ)*threshold M K^(K/8+1) < v := by
  have hm' : 1 < (M:ℝ) := by exact_mod_cast (show 1 < M from hK.trans hm)
  have hd : ((2^K:ℕ):ℝ)^K ≤ (M:ℝ)^(K^2) := by
    rw [pow_two,pow_mul (M:ℝ)]
    exact_mod_cast (Nat.pow_le_pow_left (Nat.pow_le_pow_left (hK.trans hm) K) K)
  have hv : 0 < v := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) (by positivity)
  have hval : 1/(M:ℝ)^(10*K^2) ≤ v := by
    have h' := h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (by positivity)) hv.le)
    rw [div_pow,one_pow,←pow_mul,←pow_mul,←pow_add,div_le_iff₀ (by positivity),
      mul_right_comm,←pow_add] at h'
    rw [div_le_iff₀ (by positivity),mul_comm,show 10*K^2 = K^2+3*K^2+6*K^2 by ring]
    exact h'
  apply lt_of_lt_of_le _ hval
  have hf : (K.factorial:ℝ) ≤ (M:ℝ)^K := by
    exact_mod_cast (Nat.factorial_le_pow K).trans (Nat.pow_le_pow_left hm _)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hf (pow_nonneg (by unfold threshold; positivity) _))
  rw [threshold,div_pow,one_pow,←pow_mul,←mul_div_assoc,mul_one,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  apply pow_lt_pow_right₀ hm'
  have h₁ : K ≤ K^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_left (show K < 8*(K/8+1) by omega) (show 0 < 12*K by omega)
  linarith only [h₁,h₂]

/-- The base conditions use only the entire moment determinant and the
operator norm. No spectral gap cutoff is imposed. -/
def regular {n : ℕ} (M : ℕ) (p : PathShell n) : Prop :=
  let x := fun i => p (pathCoeffEquiv n i)
  x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (n+2)) ∧
    (1/(M:ℝ)^6)^((n+2)^2) ≤ ‖(response n x).det‖ ∧ ‖pathHamiltonian p‖ ≤ (M:ℝ)^3

theorem retained {n M : ℕ} (p : PathShell n) (hm : n+2 ≤ M) (hp : regular M p) :
    let K := n+2
    ∃ (f : Fin K → (Fin K → Bool)) (S : Finset (Fin K)), Function.Injective f ∧
      S.card ≤ K/8 ∧ Controls (sites p f) S (threshold M K) := by
  intro K
  let x := fun i => p (pathCoeffEquiv n i)
  have hm' : 0 < M := by omega
  obtain ⟨hi,h,hsize⟩ := hp
  obtain ⟨f,hf,hb,hfi⟩ := qualified x hi ((matrix_size p).le.trans hsize)
  have hc : 0 < threshold M K := by unfold threshold; positivity
  have hd := cost (by omega) hm (h.trans hf)
  obtain ⟨S,hS,hctrl⟩ := condition _ hb _ hc hd
  have hin := hfi (norm_pos_iff.mp (lt_of_le_of_lt (by positivity) hd))
  obtain ⟨g,hg,he⟩ := labels p hi
  have heq : sites p (g ∘ f) = gradient n x f := by
    ext i j
    exact (he (f j) i).symm
  exact ⟨g ∘ f,S,hg.comp hin,Nat.le_of_lt_succ hS,heq.symm ▸ hctrl⟩

#print axioms retained
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
