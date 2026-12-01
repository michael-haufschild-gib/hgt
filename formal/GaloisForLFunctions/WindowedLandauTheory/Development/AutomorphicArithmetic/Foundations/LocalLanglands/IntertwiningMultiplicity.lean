import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The multiplicity measured by intertwiners is additive under
direct sums. Schur's lemma computes it between irreducibles. -/

noncomputable section

open Module
open scoped Classical

namespace Representation

variable {G U V W : Type*} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (τ : Representation ℂ G U) {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

theorem finrank_intertwiningMap_equiv_target (e : ρ.Equiv σ) :
    finrank ℂ (τ.IntertwiningMap ρ) = finrank ℂ (τ.IntertwiningMap σ) := by
  let E : τ.IntertwiningMap ρ ≃ₗ[ℂ] τ.IntertwiningMap σ :=
    { toFun := fun f => e.toIntertwiningMap.comp f
      invFun := fun f => e.symm.toIntertwiningMap.comp f
      left_inv := fun f => by ext1; ext v; simp
      right_inv := fun f => by ext1; ext v; simp
      map_add' := fun f g => IntertwiningMap.add_comp _ _ _ _ f g
      map_smul' := fun c f => by ext1; ext v; simp }
  exact E.finrank_eq

theorem finrank_intertwiningMap_prod [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    finrank ℂ (τ.IntertwiningMap (ρ.prod σ)) =
      finrank ℂ (τ.IntertwiningMap ρ) + finrank ℂ (τ.IntertwiningMap σ) := by
  let E : τ.IntertwiningMap (ρ.prod σ) ≃ₗ[ℂ] (τ.IntertwiningMap ρ × τ.IntertwiningMap σ) :=
    { toFun := fun f => ⟨(IntertwiningMap.fst ℂ ρ σ).comp f, (IntertwiningMap.snd ℂ ρ σ).comp f⟩
      invFun := fun f => f.1.prod f.2
      left_inv := fun f => IntertwiningMap.ext (LinearMap.ext fun v => Prod.ext rfl rfl)
      right_inv := fun f => Prod.ext (IntertwiningMap.fst_prod _ _) (IntertwiningMap.snd_prod _ _)
      map_add' := fun f g => Prod.ext (IntertwiningMap.add_comp _ _ _ _ f g) (IntertwiningMap.add_comp _ _ _ _ f g)
      map_smul' := fun c f => Prod.ext (by ext1; ext v; rfl) (by ext1; ext v; rfl) }
  rw [E.finrank_eq, Module.finrank_prod]

theorem finrank_intertwiningMap_of_subsingleton [Subsingleton V] :
    finrank ℂ (τ.IntertwiningMap ρ) = 0 := by
  letI : Subsingleton (τ.IntertwiningMap ρ) := ⟨fun f g =>
    IntertwiningMap.ext (LinearMap.ext fun x => Subsingleton.elim _ _)⟩
  exact Module.finrank_zero_of_subsingleton

theorem finrank_intertwiningMap_irreducible [FiniteDimensional ℂ U] [τ.IsIrreducible] [ρ.IsIrreducible] :
    finrank ℂ (τ.IntertwiningMap ρ) = if Nonempty (τ.Equiv ρ) then 1 else 0 := by
  classical
  by_cases h : Nonempty (τ.Equiv ρ)
  · obtain ⟨e⟩ := h
    rw [if_pos ⟨e⟩, ← finrank_intertwiningMap_equiv_target τ e, IsIrreducible.finrank_intertwiningMap_self]
  · letI : IsEmpty (τ.Equiv ρ) := ⟨fun e => h ⟨e⟩⟩
    rw [if_neg h]
    exact Module.finrank_zero_of_subsingleton

end Representation

#print axioms Representation.finrank_intertwiningMap_prod
#print axioms Representation.finrank_intertwiningMap_irreducible
