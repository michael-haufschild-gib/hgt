import GaloisForLFunctions.HilbertMetric.Kernels.CommonDirections

/-!
# Coherent constant directions and the unit

A real direction belongs to every reconstructed family exactly when
each transition acts on it by its prescribed delay. Thus a unit
compatible with all the relative maps is recovered absolutely in
the realization whose families span.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {L H : Family ι} {n : ℕ} {U : PolyMatrix ι ι}

theorem fixed_transfer {m : ℕ} (e : frame N L * U = (X:ℝ[X])^m • frame n H)
    {v : ι → ℝ} (hv : C ∘ v ∈ L) (hw : C ∘ v ∈ H) :
    U *ᵥ (C ∘ v) = (X:ℝ[X])^m • (C ∘ v) := by
  apply (based_frame N L).injective
  rw [mulVec_mulVec,e,smul_mulVec,(frame_fixes _ hw).1,mulVec_smul,(frame_fixes _ hv).1]

omit [Fintype ι] [DecidableEq ι] in
theorem ones_constant : C ∘ (1:ι → ℝ) = (1:VectorPolys ι) := funext fun _ => map_one C

namespace Diagram

variable {d : κ → κ → ℕ} {S : κ → κ → PolyMatrix ι ι}

def Coherent (d : κ → κ → ℕ) (S : κ → κ → PolyMatrix ι ι) (x : VectorPolys ι) :=
  ∀ i j, S i j *ᵥ x = (X:ℝ[X])^(d i j) • x

omit [DecidableEq ι] in
theorem Carries.same {Y : κ → PolyMatrix ι ι} (c : Carries d S Y) {x : VectorPolys ι}
    (hx : Coherent d S x) (i j : κ) : Y j *ᵥ x = Y i *ᵥ x := by
  have h := congrArg (fun A : PolyMatrix ι ι => A *ᵥ x) (c i j)
  rw [← mulVec_mulVec,hx i j,mulVec_smul,smul_mulVec] at h
  exact funext fun a => mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) (congrFun h.symm a)

theorem directions (h : Diagram N d S) (v : ι → ℝ) :
    Coherent d S (C ∘ v) ↔ ∀ i, C ∘ v ∈ solution N d S i := by
  constructor
  · intro hv i
    letI : Nonempty κ := ⟨i⟩
    have hs : (⨆ j, columns (frame N (solution N d S j))) = ⊤ := by
      simp only [frame_columns (solution_depth _ _ _ _)]
      exact h.spans
    apply (represents (solution_depth _ _ _ _) _).mpr
    exact ⟨_,common_image (fun j => based_frame N (solution N d S j)) hs i (h.carries.same hv i)⟩
  exact fun hv i j => fixed_transfer (h.carries i j) (hv i) (hv j)

theorem unit (h : Diagram N d S) :
    Coherent d S 1 ↔ ∀ i, (1:VectorPolys ι) ∈ solution N d S i := by
  simpa only [ones_constant] using h.directions 1

end Diagram

end
end HilbertMetric.PolynomialFrame
