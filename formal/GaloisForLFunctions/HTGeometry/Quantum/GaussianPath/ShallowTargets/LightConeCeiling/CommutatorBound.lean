import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.ConjugationTaylor

/-!
# A Lieb–Robinson bound from nested cuts

Let a be a skew-adjoint element of a C*-algebra and z(t) = e^{-ta} z e^{ta}.
Suppose that at the cuts k = 0, …, R the generator splits as
a = inn_k + adv_k + rest_k, where the evolution under inn_k keeps a level
S_k, the bracket with adv_k carries S_k into S_{k+1}, rest_k commutes with
S_k, and a detector q commutes with S_0, …, S_R. Then for z in S_0, t ≥ 0,

  ‖[z(t), q]‖ ≤ 2 ‖z‖ ‖q‖ ∏_{k ≤ R} 2‖adv_k‖ · t^(R+1)/(R+1)!.

Duhamel against the evolution under inn_k gives
z(t) - z_inn(t) = ∫_0^t ([z_inn(t-s), adv_k])(s) ds; the first term commutes
with q and the integrand lies one level higher. Downward induction on the
level, with the boundary form of the mean value inequality, produces the
factorial. Only the terms across the cuts enter, never the norm of a.
-/

open NormedSpace Finset
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open LocalPatches SpanningDensity.BondTransfer
open private transported_norm from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.RelativeRemainder
open private monomial_deriv from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.ConjugationTaylor
noncomputable section
variable {A : Type*} [CStarAlgebra A]
local instance instRatAlgebraLightCone : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A

private theorem comm_le (y q : A) : ‖y*q-q*y‖ ≤ 2*‖y‖*‖q‖ :=
  ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans_eq
    (by rw [mul_comm ‖q‖ ‖y‖]; ring)

private theorem step_norm (a y : A) : ‖bracketStep a y‖ ≤ 2*‖a‖*‖y‖ :=
  ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans_eq
    (by rw [mul_comm ‖y‖ ‖a‖]; ring)

private theorem transported_at_zero (a x : A) : transported a 0 x=x := by
  simp only [transported,zero_smul,exp_zero,one_mul,mul_one]

/-- Backward evolution, differentiated in the starting time. -/
private theorem reverse_deriv (b z : A) (t s : ℝ) :
    HasDerivAt (fun r : ℝ => transported b (t-r) z)
      (b*transported b (t-s) z-transported b (t-s) z*b) s := by
  have hL : HasDerivAt (fun r : ℝ => exp ((t-r) • (-b))) (b*exp ((t-s) • (-b))) s := by
    simpa [Function.comp_def] using (hasDerivAt_exp_smul_const' (-b) (t-s)).scomp s
      ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  have hR : HasDerivAt (fun r : ℝ => exp ((t-r) • b)) (-(exp ((t-s) • b)*b)) s := by
    simpa [Function.comp_def] using (hasDerivAt_exp_smul_const b (t-s)).scomp s
      ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  have h := (hL.mul_const z).mul hR
  have h' : HasDerivAt (fun r : ℝ => transported b (t-r) z) _ s := h
  convert h' using 1
  simp only [transported]
  noncomm_ring

/-- **Duhamel.** Evolving under a for the time s after evolving under b for
the time t-s has derivative the evolved bracket with a - b. -/
private theorem duhamel_deriv (a b z : A) (t s : ℝ) :
    HasDerivAt (fun r : ℝ => transported a r (transported b (t-r) z))
      (transported a s (bracketStep (a-b) (transported b (t-s) z))) s := by
  have hY := reverse_deriv b z t s
  have hL : HasDerivAt (fun r : ℝ => exp (r • (-a))) (exp (s • (-a))*(-a)) s :=
    hasDerivAt_exp_smul_const (-a) s
  have hR : HasDerivAt (fun r : ℝ => exp (r • a)) (a*exp (s • a)) s :=
    hasDerivAt_exp_smul_const' a s
  have h := (hL.mul hY).mul hR
  have h' : HasDerivAt (fun r : ℝ => transported a r (transported b (t-r) z)) _ s := h
  convert h' using 1
  simp only [transported,bracketStep,Pi.mul_apply]
  noncomm_ring

/-- Nested cuts of a generator a seen by a detector q: at the cut k,
a = inn k + adv k + rest, the evolution under inn k keeps the level S k, the
bracket with adv k carries S k into S (k+1), the rest commutes with S k, and
q commutes with the levels up to R. -/
structure IsLightCone (R : ℕ) (a : A) (inn adv : ℕ → A) (S : ℕ → A → Prop) (q : A) : Prop where
  skew : ∀ k, k ≤ R → inn k ∈ skewAdjoint A
  keep : ∀ k, k ≤ R → ∀ (s : ℝ) y, S k y → S k (transported (inn k) s y)
  step : ∀ k, k ≤ R → ∀ y, S k y → S (k+1) (bracketStep (adv k) y)
  far : ∀ k, k ≤ R → ∀ y, S k y → bracketStep (a-inn k-adv k) y=0
  blind : ∀ k, k ≤ R → ∀ y, S k y → y*q=q*y

namespace IsLightCone
variable {R : ℕ} {a : A} {inn adv : ℕ → A} {S : ℕ → A → Prop} {q : A}

/-- The bound from the level k, for z in S k and m = R+1-k cuts left. -/
theorem commutator_le (h : IsLightCone R a inn adv S q) (ha : a ∈ skewAdjoint A)
    {β : ℕ → ℝ} (hβ : ∀ k, k ≤ R → ‖adv k‖ ≤ β k) :
    ∀ m k, k+m=R+1 → ∀ z, S k z → ∀ t : ℝ, 0 ≤ t →
      ‖transported a t z*q-q*transported a t z‖ ≤
        2*‖z‖*‖q‖*((∏ j ∈ Ico k (R+1), 2*β j)*(t^m/(m.factorial:ℝ))) := by
  intro m
  induction m with
  | zero =>
    intro k hk z _ t _
    have hk' : k=R+1 := by omega
    subst hk'
    rw [Ico_self,prod_empty,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,mul_one,
      ←transported_norm a ha t z]
    exact comm_le _ _
  | succ m ih =>
    intro k hk z hz t ht
    have hkR : k ≤ R := by omega
    obtain ⟨P,hP⟩ : ∃ P : ℝ, P=∏ j ∈ Ico (k+1) (R+1), 2*β j := ⟨_,rfl⟩
    have hβ0 : ∀ j, j ≤ R → 0 ≤ β j := fun j hj => (norm_nonneg _).trans (hβ j hj)
    have hP0 : 0 ≤ P := by
      rw [hP]
      refine prod_nonneg fun j hj => ?_
      have hjR : j ≤ R := by
        have := (mem_Ico.mp hj).2
        omega
      have := hβ0 j hjR
      linarith only [this]
    have hprod : ∏ j ∈ Ico k (R+1), 2*β j=2*β k*P := by
      rw [hP,prod_eq_prod_Ico_succ_bot (by omega)]
    have hd (s : ℝ) : HasDerivAt
        (fun r : ℝ => transported a r (transported (inn k) (t-r) z)*q-
          q*transported a r (transported (inn k) (t-r) z))
        (transported a s (bracketStep (adv k) (transported (inn k) (t-s) z))*q-
          q*transported a s (bracketStep (adv k) (transported (inn k) (t-s) z))) s := by
      have h1 := duhamel_deriv a (inn k) z t s
      have e : bracketStep (a-inn k) (transported (inn k) (t-s) z)=
          bracketStep (adv k) (transported (inn k) (t-s) z) := by
        have h0 := h.far k hkR _ (h.keep k hkR (t-s) z hz)
        have e2 : bracketStep (a-inn k) (transported (inn k) (t-s) z)=
            bracketStep (adv k) (transported (inn k) (t-s) z)+
              bracketStep (a-inn k-adv k) (transported (inn k) (t-s) z) := by
          simp only [bracketStep]
          noncomm_ring
        rw [e2,h0,add_zero]
      rw [e] at h1
      exact (h1.mul_const q).sub (h1.const_mul q)
    obtain ⟨C,hC⟩ : ∃ C : ℝ, C=2*‖z‖*‖q‖*(2*β k*P) := ⟨_,rfl⟩
    have hbound (s : ℝ) (hs : s ∈ Set.Ico 0 t) :
        ‖transported a s (bracketStep (adv k) (transported (inn k) (t-s) z))*q-
          q*transported a s (bracketStep (adv k) (transported (inn k) (t-s) z))‖ ≤
            C*(s^m/(m.factorial:ℝ)) := by
      have hy := h.step k hkR _ (h.keep k hkR (t-s) z hz)
      have h1 := ih (k+1) (by omega) _ hy s hs.1
      rw [←hP] at h1
      have hY : ‖transported (inn k) (t-s) z‖=‖z‖ := transported_norm (inn k) (h.skew k hkR) (t-s) z
      have hn : ‖bracketStep (adv k) (transported (inn k) (t-s) z)‖ ≤ 2*β k*‖z‖ := by
        have h2 := step_norm (adv k) (transported (inn k) (t-s) z)
        rw [hY] at h2
        have h3 := mul_le_mul_of_nonneg_right (hβ k hkR) (norm_nonneg z)
        linarith only [h2,h3]
      have hm0 : 0 ≤ s^m/(m.factorial:ℝ) := by
        have := hs.1
        positivity
      calc _ ≤ _ := h1
        _ ≤ 2*(2*β k*‖z‖)*‖q‖*(P*(s^m/(m.factorial:ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hn (by norm_num)) (norm_nonneg q)) (mul_nonneg hP0 hm0)
        _ = C*(s^m/(m.factorial:ℝ)) := by
            rw [hC]
            ring
    have hB (s : ℝ) : HasDerivAt (fun r : ℝ => C*(r^(m+1)/((m+1).factorial:ℝ)))
        (C*(s^m/(m.factorial:ℝ))) s := (monomial_deriv m s).const_mul C
    have h0 : ‖transported a 0 (transported (inn k) (t-0) z)*q-
        q*transported a 0 (transported (inn k) (t-0) z)‖ ≤ C*((0:ℝ)^(m+1)/((m+1).factorial:ℝ)) := by
      rw [transported_at_zero,h.blind k hkR _ (h.keep k hkR (t-0) z hz),sub_self,norm_zero,
        zero_pow (Nat.succ_ne_zero m),zero_div,mul_zero]
    have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt) h0 hB hbound ⟨ht,le_rfl⟩
    rw [sub_self,transported_at_zero] at hmain
    calc _ ≤ C*(t^(m+1)/((m+1).factorial:ℝ)) := hmain
      _ = _ := by
          rw [hC,hprod]
          ring

/-- **Lieb–Robinson bound.** For z in the level 0 and t ≥ 0,
‖[z(t), q]‖ ≤ 2‖z‖‖q‖ ∏_{k ≤ R} 2β_k · t^(R+1)/(R+1)!. -/
theorem commutator_bound (h : IsLightCone R a inn adv S q) (ha : a ∈ skewAdjoint A)
    {β : ℕ → ℝ} (hβ : ∀ k, k ≤ R → ‖adv k‖ ≤ β k) {z : A} (hz : S 0 z) {t : ℝ} (ht : 0 ≤ t) :
    ‖transported a t z*q-q*transported a t z‖ ≤
      2*‖z‖*‖q‖*((∏ j ∈ range (R+1), 2*β j)*(t^(R+1)/((R+1).factorial:ℝ))) := by
  have h1 := h.commutator_le ha hβ (R+1) 0 (by omega) z hz t ht
  rwa [←range_eq_Ico] at h1

end IsLightCone

#print axioms IsLightCone.commutator_bound
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
