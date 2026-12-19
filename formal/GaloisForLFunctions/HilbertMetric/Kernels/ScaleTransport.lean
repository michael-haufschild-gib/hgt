import GaloisForLFunctions.HilbertMetric.Kernels.DilationTest

/-!
# Comparing a frame with itself at another scale

Bounded simultaneous transport of the rows at t to the rows at s·t,
for one fixed positive ratio s different from 1, detects precisely the
families with no coupling between powers. The test admits arbitrary
choices of transport at arbitrarily small nonzero scales.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

/-- Evaluate the same polynomial frame with the parameter rescaled. -/
def move (s : ℝ) (A : PolyMatrix ι κ) := A.map (compRingHom (C s * X))

theorem move_at (s t : ℝ) (A : PolyMatrix ι κ) :
    atScale t (move s A) = atScale (s*t) A := by
  ext i j
  change eval t ((A i j).comp (C s * X)) = eval (s*t) (A i j)
  rw [eval_comp,eval_mul,eval_C,eval_X]

variable [Fintype ι] [DecidableEq ι] {L : Family ι} {s : ℝ}

omit [DecidableEq ι] in
theorem move_apply (s : ℝ) (A : PolyMatrix κ ι) (x : VectorPolys ι) :
    dilate s (A *ᵥ x) = move s A *ᵥ dilate s x :=
  funext ((compRingHom (C s * X)).map_mulVec A x)

theorem transport_stable {A : PolyMatrix ι ι} {d : ℕ} (hd : A.det = X^d)
    (ha : Represents A L) (s : ℝ) : Transforms A (move s A) ↔ StableAt L s := by
  rw [bounded_transform hd]
  constructor
  · rintro ⟨S,hs⟩ x hx
    obtain ⟨y,rfl⟩ := (ha _).mp hx
    rw [move_apply,← hs,← mulVec_mulVec]
    exact (ha _).mpr ⟨_,rfl⟩
  · intro h
    apply (solve_columns _ _).mpr
    exact fun j => (ha _).mp (h _ (cols_mem ha j))

theorem transport (h : Depth N L) (hs : 0 < s) (hne : s ≠ 1) :
    Transforms (frame N L) (move s (frame N L)) ↔ Split L :=
  (transport_stable (frame_det h) (represents h) s).trans (stable_iff_split h hs hne)

theorem transport_planes (h : Depth N L) (hs : 0 < s) (hne : s ≠ 1) :
    Transforms (frame N L) (move s (frame N L)) ↔
      ∀ j < N, projector (planes L j) * projector (planes L (j+1)) =
        projector (planes L (j+1)) * projector (planes L j) :=
  (transport h hs hne).trans (split_iff_commuting h)

end
end HilbertMetric.PolynomialFrame
