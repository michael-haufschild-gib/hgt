import GaloisForLFunctions.HilbertMetric.Kernels.LocalJoin
import GaloisForLFunctions.HilbertMetric.Kernels.AnalyticNormalForm

/-!
# A determinant experiment for one reading

Add one independent source with a prescribed polynomial signal. The
drop in determinant order is twice the shortest delay of that signal.
This determines every boundedness test from two scalar observations.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] [DecidableEq ι] {G H : Path ι}

variable {L M : Family ι} {n : ℕ}

theorem invertible (g : Entries G) (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), (G t).det ≠ 0 := by
  apply g.volume.eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro e
  obtain ⟨_,ht,he⟩ := (u.and_eventually e).exists
  exact ht he

theorem nonsingular_sum (a : Entries G) (g : Nonnegative G) (h : Nonnegative H)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) :
    ∃ᶠ t in 𝓝 (0:ℝ), ((G+H) t).det ≠ 0 := by
  intro e
  obtain ⟨_,ht,he⟩ := ((regular_sum g h (invertible a u)).and
    (e.filter_mono nhdsWithin_le_nhds)).exists
  exact he ht

theorem Model.volume_sum (a : Model G N L) (b : Model H n M)
    (p : Entries G) (q : Entries H) (g : Nonnegative G) (h : Nonnegative H)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) :
    detOrder (G+H) = ↑(2*loss (L ⊔ M)) := by
  obtain ⟨U,⟨d,hv,_⟩,_⟩ := normal_form (p.plus q) (g.plus h) (nonsingular_sum p g h u)
  rwa [a.join b d g h] at hv

theorem Model.volume_channel (a : Model G N L)
    (p : Entries G) (g : Nonnegative G)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (b : VectorPolys ι) :
    detOrder (G+LocalGram.channel b) = ↑(2*loss (extendBy L b)) := by
  have h := channel_nonnegative b
  obtain ⟨U,⟨d,hv,_⟩,_⟩ := normal_form (p.plus (channel_entries b))
    (g.plus h) (nonsingular_sum p g h u)
  rwa [a.extend b d g] at hv

theorem Model.volume_drop (a : Model G N L)
    (p : Entries G) (g : Nonnegative G)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (b : VectorPolys ι) :
    detOrder G = detOrder (G+LocalGram.channel b) + ↑(2*lateness L b) := by
  obtain ⟨_,e⟩ := (model_iff p g u a.1).mp a
  rw [factor_order e (frame_det a.1),a.volume_channel p g u,
    ← ENat.coe_add,← mul_add,extend_loss a.1]

theorem volume_test (p : Entries G) (g : Nonnegative G)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (b : VectorPolys ι) (k : ℕ) :
    (detOrder G).toNat ≤ (detOrder (G+channel b)).toNat + 2*k ↔
      ∃ c : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℝ), t^(2*k) * energy (G t) (readAt t b) ≤ c^2 := by
  obtain ⟨L,⟨a,hv,_⟩,_⟩ := normal_form p g u
  rw [← a.scaled_cost g (invertible p u),hv,a.volume_channel p g u,← extend_loss a.1 b]
  change 2*(loss (extendBy L b)+lateness L b) ≤ 2*loss (extendBy L b) + 2*k ↔ _
  omega

end LocalGram

end
end HilbertMetric.PolynomialFrame
