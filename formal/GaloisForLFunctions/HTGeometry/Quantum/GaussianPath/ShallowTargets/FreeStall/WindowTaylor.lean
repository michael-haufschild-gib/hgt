import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.FreeStall.PathFrames
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.FreeStall.StallCore

/-!
# The window wave to third order

For a Majorana family f_0, …, f_6 and a = ∑_{j<6} f_j f_{j+1} the bracket
B y = y a - a y acts on combinations ∑ v_k f_k as 2·hop on the coefficients,
truncated at the site 6. Iterating three times from f_j gives the Taylor
polynomial of order < 4 of e^{-ta} f_j e^{ta}: for j ∈ {0, 1, 5, 6} its
coefficients are the vectors tay_j(2t) of the stall inequality. The remainder
is at most t⁴/4! · (2‖a‖)⁴ ≤ 864 t⁴ when ‖a‖ ≤ 6.

A reflection Q commuting with a passes through every bracket, so the same
coefficients describe the partners i Q f_j.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.FreeStall
open LocalPatches SpanningDensity.BondTransfer UntouchedSites
noncomputable section

section Vectors
variable {A : Type*} [CStarAlgebra A] {L : ℕ} {f : ℕ → A}

/-- One bracket step on the coefficients of the sites 0, …, L. -/
def step (L : ℕ) (v : ℕ → ℝ) : ℕ → ℝ := fun k => if k ≤ L then 2*hop v k else 0

/-- The unit vector at the site j. -/
def unitVec (j : ℕ) : ℕ → ℝ := fun k => if k=j then 1 else 0

theorem combo_congr {v w : ℕ → ℝ} (h : ∀ k, k ≤ L → v k=w k) : combo L f v=combo L f w :=
  sum_congr rfl fun k hk => by rw [h k (Nat.lt_succ_iff.mp (mem_range.mp hk))]

theorem combo_unitVec {j : ℕ} (hj : j ≤ L) : combo L f (unitVec j)=f j := by
  rw [combo,sum_eq_single j (fun k _ hk => by rw [unitVec,if_neg hk,zero_smul])
    (fun h => absurd (mem_range.mpr (by omega)) h),unitVec,if_pos rfl,one_smul]

theorem iterate_combo (hf : IsMajoranaFamily L f) :
    ∀ m (v : ℕ → ℝ), v (L+1)=0 →
      (bracketStep (hopGen L f))^[m] (combo L f v)=combo L f ((step L)^[m] v)
  | 0, _, _ => rfl
  | m+1, v, hv => by
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,hf.bracket_combo v hv,
      combo_congr (w := step L v) fun k hk => by rw [step,if_pos hk]]
    exact iterate_combo hf m _ (by rw [step,if_neg (by omega)])

/-- The Taylor polynomial of a combination is the combination of the Taylor
polynomials of the coefficients. -/
theorem taylor_combo (hf : IsMajoranaFamily L f) {v : ℕ → ℝ} (hv : v (L+1)=0) (m : ℕ) (s : ℝ) :
    bracketTaylor (hopGen L f) (combo L f v) m s=
      combo L f fun l => ∑ k ∈ range m, s^k/(k.factorial:ℝ)*(step L)^[k] v l := by
  have e : ∀ k ∈ range m, (s^k/(k.factorial:ℝ)) • (bracketStep (hopGen L f))^[k] (combo L f v)=
      ∑ l ∈ range (L+1), (s^k/(k.factorial:ℝ)*(step L)^[k] v l) • f l := fun k _ => by
    rw [iterate_combo hf k v hv,combo,smul_sum]
    exact sum_congr rfl fun l _ => smul_smul _ _ _
  rw [bracketTaylor,sum_congr rfl e,sum_comm,combo]
  exact sum_congr rfl fun l _ => (sum_smul ..).symm

private theorem sum_four (g : (ℕ → ℝ) → ℕ → ℝ) (v : ℕ → ℝ) (s : ℝ) (l : ℕ) :
    ∑ k ∈ range 4, s^k/(k.factorial:ℝ)*g^[k] v l=
      v l+s*g v l+s^2/2*g (g v) l+s^3/6*g (g (g v)) l := by
  have e1 : g^[1] v=g v := rfl
  have e2 : g^[2] v=g (g v) := rfl
  have e3 : g^[3] v=g (g (g v)) := rfl
  simp only [sum_range_succ,sum_range_zero,zero_add,e1,e2,e3,Function.iterate_zero,id_eq,
    Nat.factorial,Nat.cast_one,Nat.cast_mul]
  ring

private theorem taylor_unit (hf : IsMajoranaFamily 6 f) {j : ℕ} (hj : j ≤ 6) (t : ℝ)
    {τ : ℕ → ℝ}
    (hτ : ∀ l, l ≤ 6 → unitVec j l+t*step 6 (unitVec j) l+
      t^2/2*step 6 (step 6 (unitVec j)) l+t^3/6*step 6 (step 6 (step 6 (unitVec j))) l=τ l) :
    bracketTaylor (hopGen 6 f) (f j) 4 t=combo 6 f τ := by
  rw [← combo_unitVec (f := f) hj,taylor_combo hf (by rw [unitVec,if_neg (by omega)])]
  exact combo_congr fun l hl => by rw [sum_four,hτ l hl]

theorem taylor_zero (hf : IsMajoranaFamily 6 f) (t : ℝ) :
    bracketTaylor (hopGen 6 f) (f 0) 4 t=combo 6 f (tay0 (2*t)) :=
  taylor_unit hf (by norm_num) t fun l hl => by
    interval_cases l <;> simp only [step,hop,unitVec,tay0] <;> norm_num <;> ring

theorem taylor_one (hf : IsMajoranaFamily 6 f) (t : ℝ) :
    bracketTaylor (hopGen 6 f) (f 1) 4 t=combo 6 f (tay1 (2*t)) :=
  taylor_unit hf (by norm_num) t fun l hl => by
    interval_cases l <;> simp only [step,hop,unitVec,tay1] <;> norm_num <;> ring

theorem taylor_five (hf : IsMajoranaFamily 6 f) (t : ℝ) :
    bracketTaylor (hopGen 6 f) (f 5) 4 t=combo 6 f (tay5 (2*t)) :=
  taylor_unit hf (by norm_num) t fun l hl => by
    interval_cases l <;> simp only [step,hop,unitVec,tay5] <;> norm_num <;> ring

theorem taylor_six (hf : IsMajoranaFamily 6 f) (t : ℝ) :
    bracketTaylor (hopGen 6 f) (f 6) 4 t=combo 6 f (tay6 (2*t)) :=
  taylor_unit hf (by norm_num) t fun l hl => by
    interval_cases l <;> simp only [step,hop,unitVec,tay6] <;> norm_num <;> ring

end Vectors

section Brackets
variable {A : Type*} [CStarAlgebra A]

private theorem bracket_norm (a y : A) : ‖bracketStep a y‖ ≤ 2*‖a‖*‖y‖ := by
  have h := (norm_sub_le (y*a) (a*y)).trans (add_le_add (norm_mul_le y a) (norm_mul_le a y))
  have e : ‖y‖*‖a‖=‖a‖*‖y‖ := mul_comm _ _
  show ‖y*a-a*y‖ ≤ _
  linarith only [h,e]

private theorem iterate_bracket_norm (a y : A) :
    ∀ m, ‖(bracketStep a)^[m] y‖ ≤ (2*‖a‖)^m*‖y‖
  | 0 => by rw [Function.iterate_zero,id_eq,pow_zero,one_mul]
  | m+1 => by
    rw [Function.iterate_succ_apply',pow_succ]
    have h := iterate_bracket_norm a y m
    calc _ ≤ 2*‖a‖*‖(bracketStep a)^[m] y‖ := bracket_norm _ _
      _ ≤ 2*‖a‖*((2*‖a‖)^m*‖y‖) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring

/-- **Third-order remainder.** -/
theorem taylor_remainder {a x : A} (ha : a ∈ skewAdjoint A) (han : ‖a‖ ≤ 6) (hxn : ‖x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : ‖transported a t x-bracketTaylor a x 4 t‖ ≤ 864*t^4 := by
  have h := conj_taylor_remainder a ha 4 x t ht
  have h2 := iterate_bracket_norm a x 4
  have h3 : (2*‖a‖)^4*‖x‖ ≤ 12^4*1 :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [han]) 4) hxn (norm_nonneg _)
      (by positivity)
  have e : ((4:ℕ).factorial:ℝ)=24 := by norm_num [Nat.factorial]
  rw [e] at h
  calc _ ≤ t^4/24*‖(bracketStep a)^[4] x‖ := h
    _ ≤ t^4/24*(12^4*1) := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = 864*t^4 := by ring

/-- A reflection commuting with the generator passes through the bracket. -/
theorem bracket_partner {Q a : A} (hQa : Commute Q a) (c : ℂ) (y : A) :
    bracketStep a (c • (Q*y))=c • (Q*bracketStep a y) := by
  show c • (Q*y)*a-a*(c • (Q*y))=c • (Q*(y*a-a*y))
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,mul_sub,mul_assoc,← mul_assoc a Q y,← hQa.eq,
    mul_assoc]

theorem iterate_partner {Q a : A} (hQa : Commute Q a) (c : ℂ) (y : A) :
    ∀ m, (bracketStep a)^[m] (c • (Q*y))=c • (Q*(bracketStep a)^[m] y)
  | 0 => rfl
  | m+1 => by rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      iterate_partner hQa c y m,bracket_partner hQa]

theorem taylor_partner {Q a : A} (hQa : Commute Q a) (c : ℂ) (y : A) (m : ℕ) (s : ℝ) :
    bracketTaylor a (c • (Q*y)) m s=c • (Q*bracketTaylor a y m s) := by
  simp only [bracketTaylor,iterate_partner hQa c,mul_sum,smul_sum,mul_smul_comm]
  exact sum_congr rfl fun k _ => smul_comm _ _ _

/-- The hopping generator of a Hermitian Majorana family is skew-adjoint. -/
theorem hopGen_skew {L : ℕ} {f : ℕ → A} (hf : IsMajoranaFamily L f)
    (hs : ∀ k, k ≤ L → star (f k)=f k) : hopGen L f ∈ skewAdjoint A := by
  rw [skewAdjoint.mem_iff,hopGen,star_sum,← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [star_mul,hs j (by omega),hs (j+1) (by omega),hf.anti (j+1) j (by omega) (by omega) (by omega)]

theorem norm_hopGen_le {L : ℕ} {f : ℕ → A} (hn : ∀ k, k ≤ L → ‖f k‖ ≤ 1) :
    ‖hopGen L f‖ ≤ L := by
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j ∈ range L, ‖f j*f (j+1)‖ ≤ 1 := fun j hj => by
    have hj' := mem_range.mp hj
    exact (norm_mul_le _ _).trans (by
      nlinarith only [hn j (by omega),hn (j+1) (by omega),norm_nonneg (f j),norm_nonneg (f (j+1))])
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,mul_one]

end Brackets
end
end GaloisForLFunctions.HTGeometry.ShallowTargets.FreeStall
