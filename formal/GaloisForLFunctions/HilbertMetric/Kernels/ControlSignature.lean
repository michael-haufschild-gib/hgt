import GaloisForLFunctions.HilbertMetric.Kernels.VisibleComposites
import GaloisForLFunctions.HTGeometry.Thermofield.OnePower

/-!
# Recovering delay ratios by testing composites alone

Fix a single length. The only data are which pairs of comparisons
can have nonzero composition after reduction. In the ultrametric
case a sharp word length suffices for projective recovery.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace SharedControl
open GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
open GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree

variable {A : κ → Family ι} {L H : Family ι} {n : ℕ} {p q : ℝ[X]}

variable {τ : Type*} {B : κ → Family τ} [Fintype κ] {m r : ℕ}

def Pattern (A : κ → Family ι) (B : κ → Family τ) (n : ℕ) :=
  ∀ u v w : Fin n → κ, Survives A u v w ↔ Survives B u v w

theorem pattern (h : ∀ i, Depth N (A i)) (k : ∀ i, Depth m (B i)) (n : ℕ) :
    Pattern A B n ↔ product (lags A) n = product (lags B) n := by
  constructor
  · intro hx
    have eq (u v w : Fin n → κ) := (survives h u v w).symm.trans
      ((hx u v w).trans (survives k u v w))
    funext X Y
    apply Matrix.ext
    intro u w
    have f (d : κ → κ → ℕ) : Directed (orders d n) := (presents_distance _).directed
    unfold product
    rw [(f (lags A)).geodesic,(f (lags B)).geodesic]
    simp only [eq]
  classical
  intro e u v w
  rw [product_reading h,product_reading k,e]

theorem recover (h : ∀ i, Depth N (A i)) (k : ∀ i, Depth m (B i))
    (ha : Ultra (lags A)) (hb : Ultra (lags B)) (hr : 2 ≤ r)
    (a : ∀ i j, lag (A i) (A j) ≤ r) (b : ∀ i j, lag (B i) (B j) ≤ r) :
    Pattern A B (2*r-2) ↔ Proportional (lags A) (lags B) :=
  (pattern h k _).trans (one_power ha hb hr a b)

end SharedControl

end
end HilbertMetric.PolynomialFrame
