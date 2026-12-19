import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ScaleSelection
import GaloisForLFunctions.HTGeometry.GeometricKallenLehmannHypertranscendence

/-!
# A physical spectrum determined by finite comparison experiments

Ask for the same bounded adjustment at each resolution. The readings
determine both the complex mass-resolvent germ and its propagator.
Neither satisfies an algebraic differential equation over the rational
functions. The readings need not be chosen compatibly in advance.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

open GaloisForLFunctions.HTGeometry
open scoped RatFunc

def germ (f : ℕ → ℝ) : LaurentSeries ℂ :=
  HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.mk f))

def DifferentiallyFree (f : ℕ → ℝ) : Prop :=
  letI := ratFuncOrdinaryDifferential (k := ℂ)
  letI := innerOrdinaryDifferential (k := ℂ)
  GaloisForLFunctions.HypertranscendentalOver (RatFunc ℂ) (germ f) ∧
    GaloisForLFunctions.HypertranscendentalOver (RatFunc ℂ) (propagatorGerm (germ f))

variable (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)

include ha hu hb hv

theorem transcendence {A : ℕ → System} {f : ℕ → ℝ}
    (e : Passes a b A) (v : Reports A f) : DifferentiallyFree f := by
  rw [(all_readings ha hu hb hv e f).mp v]
  exact ⟨hypertranscendentalOver_geometricResponseLaurent_ordinary a b ha hu hb hv,
    hypertranscendentalOver_geometricPropagator_ordinary a b ha hu hb hv⟩

/-- No choice of an infinite response enters the existence statement. -/
theorem forced :
    (∃ A, Passes a b A) ∧
      ∀ A, Passes a b A → (∃! f, Reports A f) ∧
        ∀ f, Reports A f → DifferentiallyFree f ∧
          (∀ n, 0 < (momentHankelMatrix f n).det) ∧
          (∀ d, ¬ FixedSpectralWidthLocalClosure d f) := by
  refine ⟨simultaneous ha hu hb hv,fun A e => ?_⟩
  have hx := all_readings ha hu hb hv e
  exact ⟨⟨_,(hx _).mpr rfl,fun f => (hx f).mp⟩,
    fun f v => ⟨transcendence ha hu hb hv e v,(support ha hu hb hv e v).2⟩⟩

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
