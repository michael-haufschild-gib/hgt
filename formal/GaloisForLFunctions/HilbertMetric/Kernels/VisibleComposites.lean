import GaloisForLFunctions.HilbertMetric.Kernels.ControlProducts

/-!
# Which composites survive reduction?

Each comparison is kept modulo X times the space of allowed
comparisons. The composite is visible exactly on the paths in
the limiting thermal product. This criterion uses the original
sets of signals and the shared control alone.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace SharedControl
open GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
open GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree

variable {A : κ → Family ι} {L H : Family ι} {n : ℕ} {p q : ℝ[X]}

/-- Multipliers whose class at the origin is nonzero within
the permitted comparisons from v to u. -/
def Visible (A : κ → Family ι) (u v : Fin n → κ) (p : ℝ[X]) :=
  Preserves A u v p ∧ ¬ ∃ q, Preserves A u v q ∧ p = X * q

/-- Nonzero multiplication between two specified components. -/
def Survives (A : κ → Family ι) (u v w : Fin n → κ) :=
  ∃ p q, Preserves A u v p ∧ Preserves A v w q ∧ Visible A u w (p*q)

theorem chain {u v w : Fin n → κ} (hp : Preserves A u v p) (hq : Preserves A v w q) :
    Preserves A u w (p*q) := by
  intro a b hb
  rw [mul_assoc]
  exact hp _ _ (hq a b hb)

variable [Fintype κ]

theorem visible (h : ∀ i, Depth N (A i)) (u v : Fin n → κ) (p : ℝ[X]) :
    Visible A u v p ↔ (X:ℝ[X])^(orders (lags A) n u v) ∣ p ∧
      ¬ (X:ℝ[X])^(orders (lags A) n u v + 1) ∣ p := by
  unfold Visible
  simp only [principal h,pow_succ']
  refine and_congr_right (fun _ => not_congr ?_)
  constructor
  · rintro ⟨_,⟨q,rfl⟩,rfl⟩
    exact ⟨q,(mul_assoc _ _ _).symm⟩
  rintro ⟨q,rfl⟩
  exact ⟨_,dvd_mul_right _ q,mul_assoc _ _ _⟩

theorem survives (h : ∀ i, Depth N (A i)) (u v w : Fin n → κ) :
    Survives A u v w ↔
      orders (lags A) n u v + orders (lags A) n v w = orders (lags A) n u w := by
  have ht : orders (lags A) n u w ≤ orders (lags A) n u v + orders (lags A) n v w :=
    (presents_distance _).directed.2 u v w
  constructor
  · rintro ⟨p,q,hp,hq,hv⟩
    have hm := mul_dvd_mul ((principal h u v p).mp hp) ((principal h v w q).mp hq)
    rw [← pow_add] at hm
    have hn := (visible h u w _).mp hv
    by_contra he
    exact hn.2 ((pow_dvd_pow X (show orders (lags A) n u w + 1 ≤
      orders (lags A) n u v + orders (lags A) n v w by omega)).trans hm)
  intro he
  refine ⟨_,_,(principal h u v _).mpr dvd_rfl,(principal h v w _).mpr dvd_rfl,?_⟩
  rw [visible h,← pow_add,he,pow_dvd_pow_iff X_ne_zero not_isUnit_X,
    pow_dvd_pow_iff X_ne_zero not_isUnit_X]
  omega

theorem product_reading [DecidableEq κ] (h : ∀ i, Depth N (A i)) (u v w : Fin n → κ) :
    Survives A u v w ↔ product (lags A) n (fun _ b => if b = v then 1 else 0)
      (fun _ _ => 1) u w = 1 :=
  (survives h u v w).trans (product_test (lags A) u v w).symm

end SharedControl

end
end HilbertMetric.PolynomialFrame
