import GaloisForLFunctions.HilbertMetric.Kernels.DiagramRecognition
import GaloisForLFunctions.HilbertMetric.Kernels.ResidualComplement
import GaloisForLFunctions.HilbertMetric.Kernels.OrthogonalResidual
import GaloisForLFunctions.HilbertMetric.Kernels.ContactTransitions

/-!
# Full transition diagrams with a fixed local record

Choose the orthogonal residual map from k anchors once. Every
bounded polynomial diagram with nonvanishing arrows then occurs on
the residual summand of a family of algebra laws. On the complement
the new arrows act by scalar delays. All images on at most k sites
are independent of the diagram at a fixed precision.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Contact

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R : Matrix κ ι ℝ} {L H : Family κ}

/-- Keep the arrow on the specified summand and add a scalar shift on the complement. -/
def extend (R : Matrix κ ι ℝ) (m : ℕ) (S : PolyMatrix κ κ) :=
  constant Rᵀ * S * constant R + (X:ℝ[X])^m • constant (1 - Rᵀ * R)

theorem full_transition (hr : R * Rᵀ = 1) (hz : test R 1 = 0)
    (h : Depth N L) (k : Depth N H) :
    transition (depth (test R) h) (depth (test R) k) =
      extend R (lag L H) (transition h k) := by
  have e := complementary_transfer hr hz
    (transition_eq (depth (test R) h) (depth (test R) k))
  rw [isometry hz (test_onto hr)] at e
  rw [extend,← e,constant_difference,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,transitions hr hz h k]
  abel

theorem every_diagram [Nonempty ι] (ν : Type*) :
    ∃ R : Matrix κ (ι ⊕ κ) ℝ, R * Rᵀ = 1 ∧
      ∀ (N : ℕ) (d : ν → ν → ℕ) (S : ν → ν → PolyMatrix κ κ),
      Diagram N d S → (∀ i j, atScale 0 (S i j) ≠ 0) →
      ∃ A : ν → Family (ι ⊕ κ), ∃ h : ∀ i, Depth (2*N) (A i),
        Diagram.Realizes d (fun i j => extend R (d i j) (S i j)) A h ∧
        (∀ i j, push R (transition (h i) (h j)) = S i j) ∧
        ∀ i, AlgebraMetric (metric (2*N) (A i)) ∧
          (∀ E : Finset (ι ⊕ κ), E.card ≤ Fintype.card ι →
            onSites (A i) E = onSites (upper (test R) N) E) ∧
          push R (metric (2*N) (A i)) =
            (X:ℝ[X])^(2*N) • metric N (Diagram.solution N d S i) := by
  obtain ⟨R,hr,hz,hf⟩ := orthogonal ι κ
  refine ⟨R,hr,fun N d S g hn => ?_⟩
  let L := Diagram.solution N d S
  have h : ∀ i, Depth N (L i) := Diagram.solution_depth N d S
  have r : Diagram.Realizes d S L h := g.realizes hn
  have e (i j : ν) : lag (L i) (L j) = d i j := congrFun (congrFun r.1 i) j
  refine ⟨fun i => cover (test R) N (L i),fun i => depth (test R) (h i),
    ⟨?_,?_⟩,?_,fun i => ⟨law _ (h i),fun E he => free_sites (hf E he) N (L i),
      compressed_metric hr hz N (L i)⟩⟩
  · exact funext fun i => funext fun j => (isometry hz (test_onto hr) N _ _).trans (e i j)
  · intro i j
    exact (full_transition hr hz (h i) (h j)).trans (by rw [e,r.2 i j])
  · exact fun i j => (compressed_transition hr hz (h i) (h j)).trans (r.2 i j)

end Contact

end
end HilbertMetric.PolynomialFrame
