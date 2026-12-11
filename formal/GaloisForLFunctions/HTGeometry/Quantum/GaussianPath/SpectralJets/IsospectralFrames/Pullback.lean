import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Slicing.RealDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Vanishing mixed derivatives along a smooth parameter curve -/

open Finset Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section
variable {n : ℕ} {I : Type*} [Fintype I]
private abbrev X (n : ℕ) := Fin n → ℝ

private theorem evaluate_fderiv {g : X n → ℝ} {x : X n}
    (hg : DifferentiableAt ℝ g x) (v : X n) :
    fderiv ℝ g x v = ∑ i, v i * realMixed [i] g x := by
  have he (i : Fin n) : fderiv ℝ g x (Pi.single i 1) = realMixed [i] g x := by
    have hl : HasDerivAt (realLine x i) (Pi.single i 1) 0 := by
      apply hasDerivAt_pi.mpr
      intro j
      by_cases hj : j=i
      · subst j
        simpa [realLine] using (hasDerivAt_id (0:ℝ)).const_add (x i)
      · simpa [realLine,hj,Pi.single_apply,Ne.symm hj] using (hasDerivAt_const (0:ℝ) (x j))
    have h₀ : realLine x i 0 = x := by ext j; simp [realLine]
    have hf : HasFDerivAt g (fderiv ℝ g x) (realLine x i 0) := by rw [h₀]; exact hg.hasFDerivAt
    exact (hf.comp_hasDerivAt 0 hl).deriv.symm
  conv_lhs => rw [←univ_sum_single v]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  have h : Pi.single i (v i) = v i • (Pi.single i 1 : X n) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp
    · simp [hj]
  rw [h,map_smul,he,smul_eq_mul]

def reading (F : I → X n → ℝ) (c : I → ℝ) (w : List (Fin n)) (x : X n) :=
  ∑ j, c j * realMixed w (F j) x

private theorem deriv_reading {F : I → X n → ℝ} (c : I → ℝ) (w : List (Fin n))
    {γ : ℝ → X n} {t : ℝ} (hd : DifferentiableAt ℝ γ t)
    (hf : ∀ j, DifferentiableAt ℝ (realMixed w (F j)) (γ t)) :
    deriv (fun s => reading F c w (γ s)) t =
      ∑ i, deriv γ t i * reading F c (i::w) (γ t) := by
  have he (j : I) := ((hf j).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).const_mul (c j)
  have hs := HasDerivAt.fun_sum (u:=univ) (fun j _ => he j)
  refine hs.deriv.trans ?_
  simp only [reading,mul_sum]
  rw [sum_comm (f:=fun i j => deriv γ t i * (c j * realMixed (i::w) (F j) (γ t)))]
  apply sum_congr rfl
  intro j _
  rw [evaluate_fderiv (hf j),mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem smooth_reading {F : I → X n → ℝ} (c : I → ℝ) (w : List (Fin n))
    {γ : ℝ → X n} {m : WithTop ℕ∞} (hγ : ContDiffAt ℝ m γ 0)
    (hf : ∀ j, AnalyticAt ℝ (realMixed w (F j)) (γ 0)) :
    ContDiffAt ℝ m (fun s => reading F c w (γ s)) 0 :=
  ContDiffAt.sum fun j _ => contDiffAt_const.mul ((hf j).contDiffAt.comp 0 hγ)

/-- Each differentiation along the curve adds at most one coordinate
letter. Derivatives of the direction coefficients only lower that count. -/
theorem pullback_zero {F : I → X n → ℝ} (c : I → ℝ)
    {γ : ℝ → X n} (hγ : ∀ l : ℕ, ContDiffAt ℝ l γ 0)
    (hf : ∀ w j, AnalyticAt ℝ (realMixed w (F j)) (γ 0))
    (w : List (Fin n)) (l : ℕ)
    (hz : ∀ u : List (Fin n), u.length ≤ l → reading F c (u ++ w) (γ 0) = 0) :
    ∀ k : ℕ, k ≤ l → iteratedDeriv k (fun s => reading F c w (γ s)) 0 = 0 := by
  induction l generalizing w with
  | zero =>
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk,iteratedDeriv_zero]
    exact hz [] le_rfl
  | succ l ih =>
    rintro (_|k) hk
    · rw [iteratedDeriv_zero]
      exact hz [] (Nat.zero_le _)
    let G (i : Fin n) (t : ℝ) := reading F c (i::w) (γ t)
    let v (i : Fin n) (t : ℝ) := deriv γ t i
    have hg (i) : ContDiffAt ℝ k (G i) 0 := smooth_reading c _ (hγ k) (hf _)
    have hv (i) : ContDiffAt ℝ k (v i) 0 :=
      contDiffAt_pi.mp ((hγ (k+1)).derivWithin (m:=k) (by norm_cast)) i
    have he : deriv (fun s => reading F c w (γ s)) =ᶠ[𝓝 0] fun t => ∑ i, (v i * G i) t := by
      have hne : ∀ᶠ t in 𝓝 0, ∀ j, AnalyticAt ℝ (realMixed w (F j)) (γ t) :=
        eventually_all.mpr fun j => (hγ 1).continuousAt.tendsto.eventually (hf w j).eventually_analyticAt
      filter_upwards [hne,(hγ 1).eventually (by simp)] with t ht hd
      exact deriv_reading c w (hd.differentiableAt (by simp)) (fun j => (ht j).differentiableAt)
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq,
      iteratedDeriv_fun_sum (f:=fun i => v i * G i) (fun i _ => (hv i).mul (hg i))]
    apply sum_eq_zero
    intro i _
    rw [iteratedDeriv_mul (hv i) (hg i)]
    refine sum_eq_zero fun j _ => ?_
    have hsub (u : List (Fin n)) (hu : u.length ≤ l) :
        reading F c (u ++ i::w) (γ 0) = 0 := by
      simpa only [List.append_assoc,List.singleton_append] using
        hz (u ++ [i]) (by simp only [List.length_append,List.length_singleton]; omega)
    have hvan : iteratedDeriv (k-j) (G i) 0 = 0 := ih (i::w) hsub (k-j) (by omega)
    rw [hvan,mul_zero]

/-- A polynomial detected in a smoothly rescaled response forces a
nonzero coordinate derivative of at most its degree. -/
theorem detect_polynomial {F : I → X n → ℝ} (c : I → ℝ)
    {γ : ℝ → X n} (hγ : ∀ l : ℕ, ContDiffAt ℝ l γ 0)
    (hf : ∀ w j, AnalyticAt ℝ (realMixed w (F j)) (γ 0))
    (w : List (Fin n)) {p : Polynomial ℝ} (hp : p ≠ 0)
    {a : ℝ → ℝ} (ha : ContDiffAt ℝ p.natDegree a 0)
    (he : (fun t => p.eval t) =ᶠ[𝓝 0] (a * fun t => reading F c w (γ t))) :
    ∃ u : List (Fin n), u.length ≤ p.natDegree ∧ reading F c (u ++ w) (γ 0) ≠ 0 := by
  by_contra! h
  have hz := pullback_zero c hγ hf w p.natDegree h
  have heval (l : ℕ) : iteratedDeriv l (fun t => p.eval t) =
      fun t => (Polynomial.derivative^[l] p).eval t := by
    induction l with
    | zero => rw [iteratedDeriv_zero,Function.iterate_zero_apply]
    | succ l ih =>
      rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
      exact funext fun _ => Polynomial.deriv _
  have hzero : iteratedDeriv p.natDegree (fun t => p.eval t) 0 = 0 := by
    rw [he.iteratedDeriv_eq,iteratedDeriv_mul ha (smooth_reading c w (hγ _) (hf w))]
    exact sum_eq_zero fun i _ => by rw [hz _ (Nat.sub_le _ _),mul_zero]
  rw [heval] at hzero
  dsimp only at hzero
  rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative,
    zero_add,Nat.descFactorial_self,nsmul_eq_mul] at hzero
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (Polynomial.leadingCoeff_ne_zero.mpr hp)) hzero

#print axioms detect_polynomial
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
