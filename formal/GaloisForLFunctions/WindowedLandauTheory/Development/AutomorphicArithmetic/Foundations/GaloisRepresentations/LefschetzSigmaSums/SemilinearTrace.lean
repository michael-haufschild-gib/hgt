import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Finsupp.Defs

/-! Semilinear conjugation takes the trace through the field
automorphism. Transport a basis by the semilinear equivalence
and apply the same automorphism to each diagonal coefficient. -/

noncomputable section

open Module

namespace UpperTheory.Gal.LocalSmoothExtension

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (σ : k ≃+* k)

local instance (τ : k ≃+* k) : RingHomInvPair τ.toRingHom τ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv τ

private def scalarEquiv : k ≃ₛₗ[σ.toRingHom] k :=
  { σ.toAddEquiv with map_smul' := fun r x => σ.map_mul r x }

private def semilinearBasis {I : Type*} (e : V ≃ₛₗ[σ.toRingHom] W) (b : Basis I k V) : Basis I k W :=
  Basis.ofRepr ((e.symm.trans b.repr).trans (Finsupp.mapRange.linearEquiv (scalarEquiv σ)))

private theorem semilinearBasis_repr {I : Type*} (e : V ≃ₛₗ[σ.toRingHom] W) (b : Basis I k V)
    (x : W) (i : I) :
    (semilinearBasis σ e b).repr x i = σ (b.repr (e.symm x) i) := by
  change (Finsupp.mapRange (fun c : k => σ c) (map_zero σ) (b.repr (e.symm x))) i = _
  exact Finsupp.mapRange_apply

private theorem semilinearBasis_apply {I : Type*} [DecidableEq I]
    (e : V ≃ₛₗ[σ.toRingHom] W) (b : Basis I k V) (i : I) :
    semilinearBasis σ e b i = e (b i) := by
  apply (semilinearBasis σ e b).repr.injective
  ext j
  rw [Basis.repr_self, semilinearBasis_repr, LinearEquiv.symm_apply_apply, Basis.repr_self]
  by_cases h : i = j <;> simp [h]

theorem trace_semilinear (e : V ≃ₛₗ[σ.toRingHom] W) (T : Module.End k V) (S : Module.End k W)
    (h : ∀ x, e (T x) = S (e x)) :
    LinearMap.trace k W S = σ (LinearMap.trace k V T) := by
  classical
  by_cases hf : ∃ I : Finset V, Nonempty (Basis I k V)
  · obtain ⟨I, ⟨b⟩⟩ := hf
    rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.trace_eq_matrix_trace k (semilinearBasis σ e b)]
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [LinearMap.toMatrix_apply, semilinearBasis_apply, ← h, semilinearBasis_repr,
      LinearEquiv.symm_apply_apply]
  · have hf' : ¬ ∃ I : Finset W, Nonempty (Basis I k W) := by
      rintro ⟨I, ⟨b⟩⟩
      exact hf ⟨_, ⟨(semilinearBasis σ.symm e.symm b).reindexFinsetRange⟩⟩
    simp only [LinearMap.trace, dif_neg hf, dif_neg hf', LinearMap.zero_apply, map_zero]

end UpperTheory.Gal.LocalSmoothExtension

#print axioms UpperTheory.Gal.LocalSmoothExtension.trace_semilinear
