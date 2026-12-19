import GaloisForLFunctions.HilbertMetric.Kernels.AnalyticReduction
import GaloisForLFunctions.HTGeometry.HankelHeatAdmissionFlow

/-!
# Determinant order of an analytic matrix

Congruence by a polynomial matrix of determinant X^d adds exactly
twice d to the determinant order, including when the determinant
vanishes identically. Singular positive analytic matrices lose a
positive number of orders when the first plane is removed.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] [DecidableEq ι] {G H : Path ι}

def volume (G : Path ι) : ℝ → ℝ := fun t => (G t).det

def detOrder (G : Path ι) := analyticOrderAt (volume G) 0

theorem Entries.volume (g : Entries G) : AnalyticAt ℝ (volume G) 0 :=
  HTGeometry.analyticAt_realMatrix_det g

theorem zero_order (g : Entries G) : detOrder G = 0 ↔ (G 0).det ≠ 0 :=
  g.volume.analyticOrderAt_eq_zero

theorem finite_order : detOrder G ≠ ⊤ ↔ ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0 := by
  rw [detOrder,Ne,analyticOrderAt_eq_top,Filter.Frequently]
  simp only [not_ne_iff,volume]

theorem order_change (h : Entries H) {A : PolyMatrix ι ι} {d : ℕ} (ha : A.det = X^d)
    (he : ∀ t : ℝ, G t = atScale t A * H t * (atScale t A)ᵀ) :
    detOrder G = ↑(2*d) + detOrder H := by
  have hv : volume G = (id : ℝ → ℝ)^(2*d) * volume H := by
    funext t
    simp only [volume,he,det_mul,det_transpose,← det_at,ha,eval_pow,eval_X,
      Pi.mul_apply,Pi.pow_apply,id_eq]
    rw [two_mul,pow_add,mul_right_comm]
  rw [detOrder,hv,analyticOrderAt_mul (analyticAt_id.pow _) h.volume,
    analyticOrderAt_pow analyticAt_id,analyticOrderAt_id,nsmul_one]
  all_goals rfl

theorem lower_order (g : Entries G) (hp : Nonnegative G) :
    ∃ H, Entries H ∧ Nonnegative H ∧
      (∀ t : ℝ, G t = atScale t (step (first G)) * H t * (atScale t (step (first G)))ᵀ) ∧
      detOrder G = ↑(2*missing G) + detOrder H := by
  obtain ⟨H,h,hh,e⟩ := lower g hp
  have he (t : ℝ) : G t = atScale t (step (first G)) * H t *
      (atScale t (step (first G)))ᵀ := by
    rw [← scale_transpose (step _),step_symm]
    exact e t
  exact ⟨H,h,hh,he,order_change h (step_det _) he⟩

theorem strict_drop {n : ℕ} (hn : detOrder G = ↑n) (hz : (G 0).det = 0)
    (e : detOrder G = ↑(2*missing G) + detOrder H) :
    ∃ m : ℕ, m < n ∧ detOrder H = ↑m := by
  have hf : detOrder H ≠ ⊤ := by
    intro ht
    rw [ht,add_top,hn] at e
    exact ENat.coe_ne_top _ e
  have ht := ENat.coe_toNat hf
  rw [hn,← ht,← ENat.coe_add,ENat.coe_inj] at e
  have hm := missing_pos hz
  exact ⟨(detOrder H).toNat,by omega,ht.symm⟩

end LocalGram

end
end HilbertMetric.PolynomialFrame
