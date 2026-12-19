import GaloisForLFunctions.HilbertMetric.Kernels.ContactCompression
import GaloisForLFunctions.HilbertMetric.Kernels.OmissionWidth
import GaloisForLFunctions.HilbertMetric.Kernels.MetricRestriction

/-!
# Dimension identities for delayed sources

Colength is a valuation on finite-depth families. A common shift
adds its length once per label. Consequently, adjoining the same
family to both ends of an inclusion can only shrink its length.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Attenuation

variable [Fintype ι] [DecidableEq ι] {L H U V : Family ι} {m n p q : ℕ}

open HTGeometry.ConstraintRelativity.Detector.Jets

omit [DecidableEq ι] in
theorem monotone (h : Depth N L) (k : Depth n H) (e : L ≤ H) : loss H ≤ loss L :=
  loss_anti (h.raise_order (le_max_left N n)) (k.raise_order (le_max_right N n)) e

omit [DecidableEq ι] in
theorem strict (h : Depth N L) (k : Depth n H) (e : L < H) : loss H < loss L :=
  loss_strict (h.raise_order (le_max_left N n)) (k.raise_order (le_max_right N n)) e

omit [Fintype ι] [DecidableEq ι] in
theorem jet_intersection (h : Depth N L) (k : Depth N H) :
    jets N (L ⊓ H) = jets N L ⊓ jets N H := by
  ext y
  obtain ⟨x,rfl⟩ := cut_onto N y
  rw [Submodule.mem_inf,(h.meet k).mem,h.mem,k.mem]
  rfl

omit [DecidableEq ι] in
theorem balance (h : Depth N L) (k : Depth N H) :
    loss (L ⊔ H) + loss (L ⊓ H) = loss L + loss H := by
  letI := finite_jet (D := ℝ) ℝ N
  have he := Submodule.finrank_sup_add_finrank_inf_eq (jets N L) (jets N H)
  have hm := (h.meet k).size
  have hs := (h.join k).size
  rw [jet_intersection h k] at hm
  have e : jets N (L ⊔ H) = jets N L ⊔ jets N H := by
    simp only [jets,Submodule.map_sup]
  rw [e] at hs
  have := h.size
  have := k.size
  omega

omit [DecidableEq ι] in
theorem contraction (h : Depth N L) (k : Depth n H) (u : Depth n U) (e : H ≤ U) :
    loss (L ⊔ H) + loss U ≤ loss (L ⊔ U) + loss H := by
  have a := h.raise_order (le_max_left N n)
  have b := k.raise_order (le_max_right N n)
  have c := u.raise_order (le_max_right N n)
  have := balance a b
  have := balance a c
  have := monotone (a.meet b) (a.meet c) (inf_le_inf le_rfl e)
  omega

theorem depth (h : Depth N L) (m : ℕ) : Depth (N+m) (shifted L m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact prepend_depth ⊥ ih

theorem loss_shifted (h : Depth N L) (m : ℕ) :
    loss (shifted L m) = loss L + Fintype.card ι * m := by
  induction m with
  | zero => rw [shifted,mul_zero,add_zero]
  | succ m ih =>
    have he := (prepend_depth ⊥ (depth h m)).loss_peel
    have hv : value (prepend ⊥ (shifted L m)) = ⊥ := bot_unique (prepend_value _ _)
    have hb := Submodule.finrank_quotient_add_finrank (⊥ : Submodule ℝ (ι → ℝ))
    rw [finrank_bot,finrank_pi] at hb
    rw [hv,peel_prepend hv,ih] at he
    rw [shifted,he,mul_add,mul_one]
    omega

theorem shift_mono (e : L ≤ H) (m : ℕ) : shifted L m ≤ shifted H m := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (shifted_read L m x).mp hx
  exact (shifted_read H m _).mpr ⟨y,e hy,rfl⟩

theorem shift_shift (L : Family ι) (m n : ℕ) : shifted (shifted L n) m = shifted L (m+n) := by
  ext x
  rw [shifted_read,shifted_read,pow_add]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨y,hy,rfl⟩ := (shifted_read L n _).mp hv
    exact ⟨y,hy,mul_smul _ _ _⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨_,(shifted_read _ _ _).mpr ⟨y,hy,rfl⟩,(mul_smul _ _ _).symm⟩

theorem shift_join (L H : Family ι) (m : ℕ) :
    shifted (L ⊔ H) m = shifted L m ⊔ shifted H m := by
  refine le_antisymm ?_ (sup_le (shift_mono le_sup_left m) (shift_mono le_sup_right m))
  intro x hx
  obtain ⟨v,hv,rfl⟩ := (shifted_read _ _ _).mp hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  exact Submodule.mem_sup.mpr ⟨_,(shifted_read _ _ _).mpr ⟨y,hy,rfl⟩,
    _,(shifted_read _ _ _).mpr ⟨z,hz,rfl⟩,(smul_add _ _ _).symm⟩

end Attenuation

end
end HilbertMetric.PolynomialFrame
