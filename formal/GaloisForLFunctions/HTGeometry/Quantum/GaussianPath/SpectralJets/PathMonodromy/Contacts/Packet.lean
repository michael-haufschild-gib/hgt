import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Variation.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Contacts.Lifts

/-! # Date and off-pair phases at contacts selected after seeing the disorder -/

open Set Filter MeasureTheory Real
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets.IsospectralFrames SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics

variable {r k : ℕ}

/-- A physical relative phase in turns at an absolute date. -/
def angle (k : ℕ) (ω : PathPauliDisorder) (t : ℝ) (l j : Level k) : UnitAddCircle :=
  ↑(-t * pivot k l j ω / (2*π))

private theorem angle_at_winding (i j : Level k) (ω : PathPauliDisorder) {q t : ℝ}
    (hq : q ≠ 0) (he : t * pivot k i j ω = 2*π*q) (l : Outside i j) :
    (↑(q * gapFrequency k i j (sample k ω) l) : UnitAddCircle) = angle k ω t l.val j := by
  have hn : pivot k i j ω ≠ 0 :=
    right_ne_zero_of_mul (he.trans_ne (mul_ne_zero two_pi_pos.ne' hq))
  change (↑(q * -(pivot k l.val j ω / pivot k i j ω)) : UnitAddCircle) =
    ↑(-t * pivot k l.val j ω / (2*π))
  congr 1
  have hq' : q = t * pivot k i j ω / (2*π) := by
    rw [he,mul_div_cancel_left₀ _ two_pi_pos.ne']
  rw [hq']
  field_simp [hn,two_pi_pos.ne']

private theorem gap_packet (k : ℕ) (i j : Level k) (hij : i ≠ j)
    (hr : r ≤ 2*(k+3)-2) (e : Fin r ↪ Outside i j) :
    Measure.QuasiMeasurePreserving (fun ω => (pivot k i j ω,
      fun a => gapFrequency k i j (sample k ω) (e a))) pathPauliDisorderLaw volume := by
  let m := fun t l => if e t = l then (1:ℝ) else 0
  have hm (u : Fin r → ℝ) (h : ∀ l, combine m u l = 0) : u = 0 := by
    funext t
    simpa [combine,m,e.injective.eq_iff,mul_ite] using h (e t)
  have he : projections k i j m = fun ω t => gapFrequency k i j (sample k ω) (e t) := by
    funext ω t
    simp [projections,m,ite_mul]
  have h : Measure.QuasiMeasurePreserving (fun ω => (pivot k i j ω,projections k i j m ω))
      pathPauliDisorderLaw volume :=
    ⟨(measurable_pivot k i j).prodMk (measurable_projections k i j m),
      pivot_projection_density k i j hij hr m hm⟩
  rwa [he] at h

/-- At a fixed tolerance all possible closing windings form a countable
family. No bound on their sizes or stopping rule is needed. -/
theorem gaussian_contact_avoidance (Q : ℤ → ℝ) {N : Set (ℝ × (Fin r → ℝ))}
    (hN : volume N = 0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k, r ≤ 2*(k+3)-2 → ∀ i j : Level k, i ≠ j →
      ∀ e : Fin r ↪ Outside i j, ∀ n : ℤ, Q n ≠ 0 → ∀ t : ℝ, t ≠ 0 →
      t * pivot k i j ω = 2*π*Q n → ∀ z : Fin r → ℝ,
      (∀ a, angle k ω t (e a).val j = ↑(z a)) → (t,z) ∉ N := by
  apply ae_all_iff.mpr
  intro k
  apply ae_all_iff.mpr
  intro hr
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro hij
  apply ae_all_iff.mpr
  intro e
  filter_upwards [(gap_packet k i j hij hr e).ae (avoid_contact_lifts Q hN)]
    with ω hω n hq t ht he z hz
  exact hω n hq t ht he z fun a => (angle_at_winding i j ω hq he (e a)).trans (hz a)

#print axioms gaussian_contact_avoidance
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
