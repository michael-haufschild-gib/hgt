import GaloisForLFunctions.HilbertMetric.Kernels.MetricReadings

/-!
# A geometric characterization of embedded laws of jets

Among reciprocal metrics, the fixed unit and the contraction of the
Hadamard square characterize precisely the unital algebras on the
labelled branches carrying a common shift. The correspondence reflects
order and recovers the possible readings and the possible gains.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι]

def curve (A : Subalgebra ℝ (Orders ι N)) := metric N (liftLaw A)

omit [Fintype ι] [DecidableEq ι] in
theorem lift_le {A B : Subalgebra ℝ (Orders ι N)} :
    liftLaw A ≤ liftLaw B ↔ A ≤ B := by
  constructor
  · intro h x hx
    obtain ⟨b,rfl⟩ := cut_onto N x
    exact (lifted B _).mp (h ((lifted A _).mpr hx))
  · exact fun h _ hx => h hx

variable {A B : Subalgebra ℝ (Orders ι N)}

theorem curve_order (ha : ∀ u, (fun _ : ι => u) ∈ A) (hb : ∀ u, (fun _ : ι => u) ∈ B) :
    Below (curve A) (curve B) ↔ A ≤ B := (order (lift_depth B hb) (lift_depth A ha)).trans lift_le

theorem curve_injective (ha : ∀ u, (fun _ : ι => u) ∈ A) (hb : ∀ u, (fun _ : ι => u) ∈ B)
    (e : curve A = curve B) : A = B := by
  have he := (metric_eq (lift_depth B hb) (lift_depth A ha)).mp e
  exact le_antisymm (lift_le.mp he.le) (lift_le.mp he.ge)

theorem curve_algebra (ha : ∀ u, (fun _ : ι => u) ∈ A) : AlgebraMetric (curve A) :=
  (recover_law (lift_depth A ha)).mpr ⟨A,ha,rfl⟩

/-- A bijective characterization intrinsic to the matrix polynomial. -/
theorem law_classification (N : ℕ) (G : PolyMatrix ι ι) :
    Reciprocal N G ∧ AlgebraMetric G ↔
      ∃! A : Subalgebra ℝ (Orders ι N), (∀ u, (fun _ : ι => u) ∈ A) ∧ curve A = G := by
  constructor
  · rintro ⟨h,hg⟩
    obtain ⟨L,hl,rfl,_⟩ := realize_metric h
    obtain ⟨A,ha,rfl⟩ := (recover_law hl).mp hg
    exact ⟨A,⟨ha,rfl⟩,fun _ hb => curve_injective hb.1 ha hb.2⟩
  · rintro ⟨A,⟨ha,rfl⟩,_⟩
    exact ⟨metric_reciprocal _ _,curve_algebra ha⟩

/-- Membership by scalar measurements of a single signal. -/
theorem signal (ha : ∀ u, (fun _ : ι => u) ∈ A) (b : VectorPolys ι) :
    cut N b ∈ A ↔ ∃ c : ℝ, ∀ t : ℝ, |t| ≤ 1 → ∀ x : ι → ℝ,
      (x ⬝ᵥ readAt t b)^2 ≤ c^2 * form (curve A) t x :=
  member (lift_depth A ha) _

/-- Membership by the effect of the gains on all combinations. -/
theorem gain (ha : ∀ u, (fun _ : ι => u) ∈ A) (b : VectorPolys ι) :
    cut N b ∈ A ↔ ∃ c, Below (diagonal b * curve A * (diagonal b)ᵀ) (curve A) c := by
  have he (x : VectorPolys ι) : diagonal b *ᵥ x = b * x := by
    funext i
    simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]
  have h := lift_depth A ha
  rw [curve,operator_test h h]
  constructor
  · intro hb x hx
    rw [he,lifted,map_mul]
    exact A.mul_mem hb hx
  · intro hb
    have h1 : (1:VectorPolys ι) ∈ liftLaw A := by rw [lifted,map_one];exact A.one_mem
    simpa only [he,mul_one,lifted] using hb 1 h1

/-- The same numbers serve as bounded readings and as bounded gains. -/
theorem signal_gain (ha : ∀ u, (fun _ : ι => u) ∈ A) (b : VectorPolys ι) :
    (∃ c : ℝ, ∀ t : ℝ, |t| ≤ 1 → ∀ x : ι → ℝ,
      (x ⬝ᵥ readAt t b)^2 ≤ c^2 * form (curve A) t x) ↔
      ∃ c, Below (diagonal b * curve A * (diagonal b)ᵀ) (curve A) c :=
  (signal ha b).symm.trans (gain ha b)

end
end HilbertMetric.PolynomialFrame
