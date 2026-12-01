import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactFixedProjectionFormula
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactAverageSupportCount
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothParabolicInduction

/-! After projecting the coefficients to subgroup coinvariants,
the compact subgroup average grows by the inverse relative
quotient index. This is the subdivision rule for the cell integral. -/

noncomputable section

namespace Representation

variable {G V E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    {P : Subgroup G} (ρ : Representation ℂ P V) (π : V →ₗ[ℂ] E)

private abbrev indRep := smoothInduction P.subtype ρ
private abbrev indSpace := (coind P.subtype ρ).smoothVectors

private def projectedEval (x : G) : indSpace ρ →ₗ[ℂ] E where
  toFun u := π (u.val.val x)
  map_add' u v := map_add π (u.val.val x) (v.val.val x)
  map_smul' a u := map_smul π a (u.val.val x)

def projectedCompactAverage (K : Subgroup G) (hK : IsCompact (K : Set G))
    (u : indSpace ρ) (x : G) : E :=
  projectedEval ρ π x (compactFixedProjection (indRep ρ) (smooth_smoothInduction P.subtype ρ) K hK u)

theorem projectedCompactAverage_eq_sum (K : Subgroup G) (hK : IsCompact (K : Set G))
    (U : Subgroup K) [Fintype (K ⧸ U)]
    (u : indSpace ρ) (hu : ∀ k ∈ U, indRep ρ k.val u = u) (x : G) :
    projectedCompactAverage ρ π K hK u x =
      (Fintype.card (K ⧸ U) : ℂ)⁻¹ • ∑ k : K ⧸ U, π (u.val.val (x * k.out.val)) := by
  unfold projectedCompactAverage
  rw [compactFixedProjection_eq_cosetAverage _ _ _ _ _ _ hu, map_smul, cosetSum,
    LinearMap.sum_apply, map_sum]
  rfl

theorem projectedCompactAverage_eq_zero_of_forall (K : Subgroup G) (hK : IsCompact (K : Set G))
    (u : indSpace ρ) (x : G) (h : ∀ k ∈ K, π (u.val.val (x * k)) = 0) :
    projectedCompactAverage ρ π K hK u x = 0 := by
  let τ : Representation ℂ K (indSpace ρ) := (indRep ρ).comp K.subtype
  let U := τ.vectorStabilizer u
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hU : IsOpen (U : Set K) := (smooth_smoothInduction P.subtype ρ u).preimage continuous_subtype_val
  letI : Finite (K ⧸ U) := U.quotient_finite_of_isOpen hU
  letI := Fintype.ofFinite (K ⧸ U)
  rw [projectedCompactAverage_eq_sum ρ π K hK U u (fun k hk => hk)]
  have hz (q : K ⧸ U) : π (u.val.val (x * q.out.val)) = 0 := h _ q.out.2
  simp only [hz, Finset.sum_const_zero, smul_zero]

theorem projectedCompactAverage_larger (A K H : Subgroup G) (hAP : A ≤ P) (hKH : K ≤ H)
    (hK : IsCompact (K : Set G)) (hH : IsCompact (H : Set G)) (hidx : K.relIndex H ≠ 0)
    (hπ : ∀ a (ha : a ∈ A) v, π (ρ ⟨a, hAP ha⟩ v) = π v)
    (u : indSpace ρ)
    (hsupp : ∀ y ∈ H, projectedCompactAverage ρ π K hK u y ≠ 0 →
      ∃ a ∈ A, ∃ k ∈ K, y = a * k) :
    projectedCompactAverage ρ π H hH u 1 =
      ((K.relIndex H : ℂ)⁻¹ * ((K ⊓ A).relIndex (H ⊓ A) : ℂ)) •
        projectedCompactAverage ρ π K hK u 1 := by
  let τ : Representation ℂ G (indSpace ρ) := indRep ρ
  let u₀ : indSpace ρ := compactFixedProjection τ (smooth_smoothInduction P.subtype ρ) K hK u
  let f : G → E := projectedCompactAverage ρ π K hK u
  have hA (a : G) (ha : a ∈ A) (x : G) : f (a * x) = f x := by
    change π (u₀.val.val (a * x)) = π (u₀.val.val x)
    exact (congrArg π (smoothInduction_equivariance P.subtype ρ u₀ (⟨a, hAP ha⟩ : P) x)).trans
      (hπ a ha _)
  have hf (g : G) : f g = projectedEval ρ π 1 (τ g u₀) := by
    change π (u₀.val.val g) = π (u₀.val.val (1 * g))
    rw [one_mul]
  exact compactFixedProjection_evaluation_larger τ (smooth_smoothInduction P.subtype ρ)
    A K H hKH hK hH hidx u (projectedEval ρ π 1) f hf hA hsupp

theorem projectedCompactAverage_support (A K H : Subgroup G) (hKH : K ≤ H) (hK : IsCompact (K : Set G))
    (u : indSpace ρ)
    (hsupp : ∀ y ∈ H, π (u.val.val y) ≠ 0 → ∃ a ∈ A, ∃ k ∈ K, y = a * k)
    (y : G) (hy : y ∈ H) (hnz : projectedCompactAverage ρ π K hK u y ≠ 0) :
    ∃ a ∈ A, ∃ k ∈ K, y = a * k := by
  by_contra h
  apply hnz
  apply projectedCompactAverage_eq_zero_of_forall
  intro k hk
  by_contra hne
  obtain ⟨a, ha, l, hl, he⟩ := hsupp _ (H.mul_mem hy (hKH hk)) hne
  exact h ⟨a, ha, l * k⁻¹, K.mul_mem hl (K.inv_mem hk), by rw [← mul_assoc, ← he, mul_inv_cancel_right]⟩


end Representation

#print axioms Representation.projectedCompactAverage_larger
