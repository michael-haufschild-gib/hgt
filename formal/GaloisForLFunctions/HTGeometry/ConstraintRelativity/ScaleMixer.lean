import GaloisForLFunctions.HTGeometry.ConstraintRelativity.SpectralResidue
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactTree
import GaloisForLFunctions.HilbertMetric.Kernels.ScaleTransport

/-!
# A single control on three sites at every resolution

Keep the first reading and apply a linear map to the two successive
differences after a common change of scale. Its coefficients have
degree at most one. The amount of attenuation needed to preserve
the law is the order of the discrepancy from the geometric moments,
measured down from the height of the law.

Use an arbitrary bounded adjustment of the inputs at each small
separation. The least power of attenuation needed to implement
the same control equals the directed distance to the selected law,
even before the maximal height is reached.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

open HilbertMetric.PolynomialFrame Contacts

open Matrix

def mixer (a : ℝ) : PolyMatrix (Fin 3) (Fin 3) :=
  !![1,0,0; X,1-X,0; C a + X - 1,C (1-a)*(2-X),C a*(1-X)]

def mix (a b : ℝ) (z : VectorPolys (Fin 3)) := mixer a *ᵥ dilate b z

/-- The control always acts on raw readings, before extracting any slope. -/
def Preserves (a b : ℝ) (m : ℕ) (L : Family (Fin 3)) :=
  ∀ z ∈ L, (X:ℝ[X])^m • mix a b z ∈ L

theorem rescale (b : ℝ) (N : ℕ) (x u v : ℝ[X]) :
    dilate b (triple (X^N) (X^0) x u v) =
      triple (X^N) (X^0) (scale b x) (C (b^N)*scale b u) (C (b^N)*scale b v) := by
  have he (z : VectorPolys (Fin 3)) (i : Fin 3) : dilate b z i = scale b (z i) := rfl
  apply ext3 <;> simp only [he,first,middle,last,pow_zero,map_add,map_mul,map_pow,
    map_one,scale_X,mul_pow] <;> ring

theorem apply_mixer (a : ℝ) (N : ℕ) (x u v : ℝ[X]) :
    mixer a *ᵥ triple (X^N) (X^0) x u v =
      triple (X^N) (X^0) x ((1-X)*u) (C a*(1-X)*v+C (1-a)*u) := by
  apply ext3 <;>
    simp only [mulVec,dotProduct,Fin.sum_univ_three,mixer,of_apply,cons_val_zero,
      cons_val_one,cons_val_two,head_cons,tail_cons,first,middle,last,pow_zero,map_sub,map_one] <;>
    ring

theorem increment (a b : ℝ) (N : ℕ) (x u v : ℝ[X]) :
    mix a b (triple (X^N) (X^0) x u v) =
      triple (X^N) (X^0) (scale b x) ((1-X)*(C (b^N)*scale b u))
        (C a*(1-X)*(C (b^N)*scale b v)+C (1-a)*(C (b^N)*scale b u)) := by
  rw [mix,rescale,apply_mixer]

theorem scale_divides (b : ℝ) (hs : X^h ∣ s) : X^h ∣ scale b s := by
  rw [X_pow_dvd_iff] at hs ⊢
  intro j hj
  rw [scale_coeff,hs j hj,zero_mul]

theorem repair (g : good N 0 (power h) s) (hb : 0 < b) (a : ℝ) (m : ℕ) :
    Preserves a b m (family g) ↔ X^h ∣ X^m * residual a b s := by
  constructor
  · intro e
    have h₁ := e _ (slope_in g)
    rw [increment,scaled,mem,law_triple,power,Ideal.mem_span_singleton,map_one,
      show X^m * (C a*(1-X)*(C (b^N)*scale b s)+C (1-a)*(C (b^N)*1)) -
        s * (X^m * ((1-X)*(C (b^N)*1))) =
        -(C (b^N) * (X^m * residual a b s)) by
          unfold residual
          ring,
      dvd_neg,X_pow_dvd_iff] at h₁
    rw [X_pow_dvd_iff]
    intro i hi
    have he := h₁ i hi
    rw [coeff_C_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hb.ne')
  rintro e _ ⟨x,u,v,rfl,hv⟩
  rw [increment,scaled,mem,law_triple,power,Ideal.mem_span_singleton,
    show X^m * (C a*(1-X)*(C (b^N)*scale b v)+C (1-a)*(C (b^N)*scale b u)) -
      s * (X^m * ((1-X)*(C (b^N)*scale b u))) =
      C (b^N) * (X^m * C a * (1-X) * scale b (v-s*u) -
        X^m * residual a b s * scale b u) by
          rw [map_sub (scale b),map_mul (scale b),residual]
          ring]
  exact dvd_mul_of_dvd_right (dvd_sub
    (dvd_mul_of_dvd_right (scale_divides b (Ideal.mem_span_singleton.mp hv)) _)
    (dvd_mul_of_dvd_left e _)) _

/-- The original frame supplies all readings of a mixed copy at relative scale b. -/
def FitsControl (a b : ℝ) (m D : ℕ) (L : Family (Fin 3)) :=
  Transforms (frame D L) ((X:ℝ[X])^m • (mixer a * move b (frame D L)))

theorem bounded_action {D : ℕ} {L : Family (Fin 3)} (hd : Depth D L) (a b : ℝ) (m : ℕ) :
    FitsControl a b m D L ↔ Preserves a b m L := by
  rw [FitsControl,bounded_transform (frame_det hd)]
  constructor
  · rintro ⟨S,hs⟩ x hx
    obtain ⟨y,rfl⟩ := (represents hd _).mp hx
    apply (represents hd _).mpr
    exact ⟨S *ᵥ dilate b y, by rw [mulVec_mulVec,hs,smul_mulVec,mix,move_apply,mulVec_mulVec]⟩
  intro e
  apply (solve_columns _ _).mpr
  exact fun j => (represents hd _).mp (e _ (cols_mem (represents hd) j))

theorem shrink (p : ℝ[X]) (h m : ℕ) :
    X^h ∣ X^m * p ↔ X^(h-m) ∣ p := by
  rw [X_pow_dvd_iff,X_pow_dvd_iff]
  constructor
  · intro e j hj
    have he := e (m+j) (by omega)
    rwa [coeff_X_pow_mul',if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at he
  intro e j hj
  rw [coeff_X_pow_mul']
  split
  · exact e _ (by omega)
  rfl

variable (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)

include ha hu hb hv

theorem chosen (hn : 0 < N) (hh : h ≤ N) :
    good N 0 (power h) (jet N (geometricKallenLehmannMoment a b)) := by
  have e : 0 < (jet N (geometricKallenLehmannMoment a b)).coeff 0 := by
    rw [jet_coeff _ hn]
    exact geometricKallenLehmannMoment_pos ha.le hu hb.le hv.le _
  refine good_of_units hh e.ne' ?_
  rw [pow_zero,one_mul,coeff_add,coeff_one]
  exact (add_pos one_pos e).ne'

theorem calibration {D : ℕ} (g : good N 0 (power h) s)
    (hd : Depth D (family g)) (m : ℕ) :
    FitsControl a b m D (family g) ↔
      ∀ j < h-m, s.coeff j = geometricKallenLehmannMoment a b j := by
  rw [bounded_action hd,repair g hb,shrink,read_moments ha hu hb hv]

theorem distance {D : ℕ} (hn : 0 < N) (hh : h ≤ N)
    (g : good N 0 (power h) s) (hd : Depth D (family g)) (m : ℕ) :
    FitsControl a b m D (family g) ↔
      lag (family g) (family (chosen ha hu hb hv hn hh)) ≤ m := by
  rw [calibration ha hu hb hv g hd,delay_level,shrink,← neg_sub s,dvd_neg,
    agrees_iff _ _ ((Nat.sub_le h m).trans hh)]

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
