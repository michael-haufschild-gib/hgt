import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ScaleSelection

/-!
# A stochastic experiment with a variable endpoint

An affine three by three stochastic matrix mixes the readings after
rescaling. At one endpoint it relaxes the second increment toward the
first. At the other only a transfer from the first to the second remains.
Vary the transfer while keeping both initial probabilities fixed.
The multiplier c of the transfer rescales all positive moments by c,
leaving the zeroth moment equal to one.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

open HilbertMetric.PolynomialFrame Contacts
open Matrix
variable {c : ℝ}

def feed (a c : ℝ) : ℝ[X] := C (1-a) * (1+C (c-1)*X)

/-- The factor 1/4 and the common averaging row keep every entry positive. -/
def channel (a c : ℝ) : PolyMatrix (Fin 3) (Fin 3) :=
  C (1/4 : ℝ) •
    !![2,1,1; 1+X,2-X,1; 1+X-feed a c,1+C (1-a)*(1-X)+feed a c,1+C a*(1-X)]

def gain (a c u : ℝ) := (1-a)*(1+(c-1)*u)

theorem at_point (a c u : ℝ) : atScale u (channel a c) =
    (1/4 : ℝ) • !![2,1,1; 1+u,2-u,1; 1+u-gain a c u,
      1+(1-a)*(1-u)+gain a c u,1+a*(1-u)] := by
  apply Matrix.ext
  intro i j
  change (channel a c i j).eval u = _
  fin_cases i <;> fin_cases j <;> simp [channel,feed,gain,smul_eq_mul]

theorem stochastic (ha : 0 < a) (hu : a < 1) (hc : 0 < c) (ht : c ≤ 2)
    {u : ℝ} (h : 0 ≤ u) (k : u ≤ 1) :
    (∀ i j, 0 < atScale u (channel a c) i j) ∧
      ∀ i, ∑ j, atScale u (channel a c) i j = 1 := by
  have hp := sub_pos.mpr hu
  have hx := sub_nonneg.mpr k
  have h₁ : 0 ≤ gain a c u := mul_nonneg hp.le (by
    rw [show 1+(c-1)*u = (1-u)+c*u by ring]
    exact add_nonneg hx (mul_nonneg hc.le h))
  have h₂ : 0 < 1+u-gain a c u := by
    have h₃ : 0 ≤ 1-(1-a)*(c-1) := by
      have z := mul_le_mul_of_nonneg_left (show c-1 ≤ 1 by linarith) hp.le
      linarith
    rw [gain,show 1+u-(1-a)*(1+(c-1)*u) = a+u*(1-(1-a)*(c-1)) by ring]
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg h h₃)
  rw [at_point]
  constructor
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul]
    refine mul_pos (by norm_num : (0 : ℝ) < 1/4) ?_
    fin_cases i <;> fin_cases j
    · exact zero_lt_two
    · exact one_pos
    · exact one_pos
    · exact add_pos_of_pos_of_nonneg one_pos h
    · exact sub_pos.mpr (k.trans_lt one_lt_two)
    · exact one_pos
    · exact h₂
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp.le hx)) h₁
    · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha.le hx)
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_three,cons_val_two,smul_eq_mul] <;> ring

def response (a b c : ℝ) (j : ℕ) := if j = 0 then 1 else c * geometricKallenLehmannMoment a b j

theorem response_one (a b : ℝ) (hu : a < 1) :
    response a b 1 = geometricKallenLehmannMoment a b := by
  funext j
  by_cases hj : j = 0
  · simp [response,hj,geometricKallenLehmannMoment,div_self (sub_pos.mpr hu).ne']
  simp [response,hj]

def error (a b c : ℝ) (s : ℝ[X]) := (1-X)*(s-C a*scale b s)-feed a c

theorem reads_error (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)
    (c : ℝ) (s : ℝ[X]) (h : ℕ) :
    X^h ∣ error a b c s ↔ ∀ j < h, s.coeff j = response a b c j := by
  have e : error a b c s =
      (1-X)*((s-C a*scale b s)-C ((1-a)*(1-c))) - C (c*(1-a)) := by
    simp only [error,feed,map_mul,map_sub,map_one]
    ring
  rw [e,geometric_prefix]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [coeff_sub,coeff_sub,coeff_C_mul,scale_coeff,response,coeff_C]
  by_cases hj : j = 0
  · subst j
    simp only [if_true,pow_zero,mul_one]
    constructor
    · intro he
      rw [← mul_right_inj' (sub_pos.mpr hu).ne']
      linear_combination he
    rintro e₀
    rw [e₀]
    ring
  simp only [if_neg hj,sub_zero]
  rw [show s.coeff j - a*(s.coeff j*b^j) = (1-a*b^j)*s.coeff j by ring,
    ← geometricKallenLehmannMoment_constraint ha.le hu hb.le hv.le j,
    mul_left_comm c]
  exact mul_right_inj' (geometricKallenLehmannMoment_denominator_pos ha.le hu hb.le hv.le j).ne'

/-- The probability average contributes only to the common reading. -/
theorem apply_channel (a c : ℝ) (N : ℕ) (x u v : ℝ[X]) :
    channel a c *ᵥ triple (X^N) (X^0) x u v =
      triple (X^N) (X^0) (C (1/4 : ℝ)*(4*x+X^N*(2*u+v)))
        (C (1/4 : ℝ)*((1-X)*u)) (C (1/4 : ℝ)*(C a*(1-X)*v+feed a c*u)) := by
  rw [channel,smul_mulVec]
  apply ext3 <;>
    simp only [Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Fin.sum_univ_three,of_apply,
      cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons,first,middle,last,
      pow_zero,map_sub,map_one] <;> ring

def FitsChannel (a b c : ℝ) (m D : ℕ) (L : Family (Fin 3)) :=
  Transforms (frame D L) ((X:ℝ[X])^m • (channel a c * move b (frame D L)))

theorem bounded_channel {D : ℕ} {L : Family (Fin 3)}
    (hd : Depth D L) (a b c : ℝ) (m : ℕ) :
    FitsChannel a b c m D L ↔ ∀ z ∈ L, (X:ℝ[X])^m • (channel a c *ᵥ dilate b z) ∈ L := by
  rw [FitsChannel,bounded_transform (frame_det hd)]
  constructor
  · rintro ⟨S,hs⟩ x hx
    obtain ⟨y,rfl⟩ := (represents hd _).mp hx
    apply (represents hd _).mpr
    exact ⟨S *ᵥ dilate b y, by rw [mulVec_mulVec,hs,smul_mulVec,move_apply,mulVec_mulVec]⟩
  intro e
  apply (solve_columns _ _).mpr
  exact fun j => (represents hd _).mp (e _ (cols_mem (represents hd) j))

theorem channel_test {D : ℕ} (g : good N 0 (power h) s) (hd : Depth D (family g))
    (hb : 0 < b) (a c : ℝ) (m : ℕ) :
    FitsChannel a b c m D (family g) ↔ X^h ∣ X^m * error a b c s := by
  rw [bounded_channel hd]
  have test (x u v : ℝ[X]) :
      (X:ℝ[X])^m • (channel a c *ᵥ dilate b (triple (X^N) (X^0) x u v)) ∈ family g ↔
        X^h ∣ X^m*C a*(1-X)*scale b (v-s*u) - X^m*error a b c s*scale b u := by
    rw [rescale,apply_channel,scaled,mem,law_triple,power,Ideal.mem_span_singleton,
      show X^m*(C (1/4 : ℝ)*(C a*(1-X)*(C (b^N)*scale b v)+feed a c*(C (b^N)*scale b u))) -
        s*(X^m*(C (1/4 : ℝ)*((1-X)*(C (b^N)*scale b u)))) =
          C ((1/4 : ℝ)*b^N) * (X^m*C a*(1-X)*scale b (v-s*u) -
            X^m*error a b c s*scale b u) by
          rw [map_sub (scale b),map_mul (scale b),error,map_mul C (1/4 : ℝ) (b^N)]
          ring,
      X_pow_dvd_iff,X_pow_dvd_iff]
    refine forall_congr' fun j => forall_congr' fun _ => ?_
    rw [coeff_C_mul,mul_eq_zero,or_iff_right (show (1/4 : ℝ)*b^N ≠ 0 by positivity)]
  constructor
  · intro e
    have h₁ := (test 0 1 s).mp (e _ (slope_in g))
    rwa [mul_one,sub_self,map_zero,mul_zero,map_one,mul_one,zero_sub,dvd_neg] at h₁
  rintro e _ ⟨x,u,v,rfl,hv⟩
  exact (test x u v).mpr (dvd_sub
    (dvd_mul_of_dvd_right (scale_divides b (Ideal.mem_span_singleton.mp hv)) _)
    (dvd_mul_of_dvd_left e _))

variable (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)

def MarkovTest (a b c : ℝ) (N h : ℕ) (A : System) :=
  Stratum N h A ∧ FitsChannel a b c 0 (N+0+N) (underlying A)

theorem target (a b c : ℝ) (hn : 0 < N) (hh : h ≤ N) :
    good N 0 (power h) (jet N (response a b c)) := by
  have he : (jet N (response a b c)).coeff 0 = 1 := by
    rw [jet_coeff _ hn,response,if_pos rfl]
  refine good_of_units hh (by rw [he];exact one_ne_zero) ?_
  rw [pow_zero,one_mul,coeff_add,coeff_one,he]
  norm_num

include ha hu hb hv

theorem channel_distance {D : ℕ} (c : ℝ) (hn : 0 < N) (hh : h ≤ N)
    (g : good N 0 (power h) s) (hd : Depth D (family g)) (m : ℕ) :
    FitsChannel a b c m D (family g) ↔
      lag (family g) (family (target a b c hn hh)) ≤ m := by
  rw [channel_test g hd hb,shrink,reads_error ha hu hb hv,delay_level,shrink,← neg_sub s,
    dvd_neg,agrees_iff _ _ ((Nat.sub_le h m).trans hh)]

theorem channel_identifies (c : ℝ) (hn : 0 < N) (hh : h ≤ N) (A : System) :
    MarkovTest a b c N h A ↔ A = law (target a b c hn hh) := by
  have f (s : ℝ[X]) (g : good N 0 (power h) s) :
      FitsChannel a b c 0 (N+0+N) (family g) ↔ law g = law (target a b c hn hh) := by
    rw [channel_test g (depth g) hb,shrink,Nat.sub_zero,reads_error ha hu hb hv,law_eq,
      and_iff_right rfl,power,Ideal.mem_span_singleton,agrees_iff _ _ hh]
  constructor
  · rintro ⟨e,hf⟩
    obtain ⟨_,s,g,rfl⟩ := (stratum A).mp e
    exact (f s g).mp hf
  rintro rfl
  exact ⟨⟨law_pairs _,tree_height _⟩,(f _ _).mpr rfl⟩

theorem equal_experiments (hn : 0 < N) (hh : h ≤ N) (A : System) :
    MarkovTest a b 1 N h A ↔ Selected a b N h A := by
  rw [channel_identifies ha hu hb hv _ hn hh,identifies ha hu hb hv hn hh]
  have e : law (target a b 1 hn hh) = law (chosen ha hu hb hv hn hh) := by
    rw [law_eq,and_iff_right rfl,response_one a b hu,sub_self]
    exact Submodule.zero_mem _
  rw [e]

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
