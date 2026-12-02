import Mathlib.RepresentationTheory.Irreducible

/-! A representation has an irreducible cosocle when a surjection
onto an irreducible representation has kernel equal to every maximal
proper subrepresentation. The quotient then determines its isomorphism class. -/

noncomputable section

namespace Representation

open scoped MonoidAlgebra

variable {k G V W U : Type*} [Field k] [Monoid G]

section Definition

variable [AddCommMonoid V] [Module k V] [AddCommGroup W] [Module k W]

def IsCosocle (σ : Representation k G W) (π : Representation k G V) : Prop :=
  σ.IsIrreducible ∧ ∃ f : π.IntertwiningMap σ, Function.Surjective f ∧
    ∀ S : Subrepresentation π, IsCoatom S → S = f.ker

end Definition

variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  {π : Representation k G V} {σ : Representation k G W} {τ : Representation k G U}

theorem isCosocle_self (hπ : π.IsIrreducible) : IsCosocle π π := by
  letI := hπ
  exact ⟨hπ, .id π, fun v => ⟨v, rfl⟩, fun S hS =>
    ((eq_bot_or_eq_top S).resolve_right hS.ne_top).trans (SetLike.ext fun _ => Iff.rfl)⟩

theorem IntertwiningMap.isCoatom_ker (f : π.IntertwiningMap σ) (hσ : σ.IsIrreducible)
    (hf : Function.Surjective f) : IsCoatom f.ker := by
  letI := hσ
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := π)
  let g := IntertwiningMap.equivLinearMapAsModule π σ f
  have he : e f.ker = LinearMap.ker g := by
    ext v
    rfl
  apply (e.isCoatom_iff _).mp
  rw [he]
  exact LinearMap.isCoatom_ker_of_surjective (f := g) hf

/-- Equal kernels identify the targets of surjective intertwiners. -/
theorem IntertwiningMap.nonempty_equiv_of_ker_eq
    (f : π.IntertwiningMap σ) (hf : Function.Surjective f)
    (g : π.IntertwiningMap τ) (hg : Function.Surjective g) (h : f.ker = g.ker) :
    Nonempty (σ.Equiv τ) := by
  let ef := f.toLinearMap.quotKerEquivOfSurjective hf
  let eg := g.toLinearMap.quotKerEquivOfSurjective hg
  let eq := Submodule.quotEquivOfEq (LinearMap.ker f.toLinearMap) (LinearMap.ker g.toLinearMap)
    (congrArg Subrepresentation.toSubmodule h)
  let e := ef.symm.trans (eq.trans eg)
  have he (v : V) : e (f v) = g v := by
    have hv : ef.symm (f v) = Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq] <;> rfl
    exact (congrArg (eq.trans eg) hv).trans rfl
  refine ⟨.mk e fun a => LinearMap.ext fun w => ?_⟩
  obtain ⟨v, rfl⟩ := hf w
  show e (σ a (f v)) = τ a (e (f v))
  rw [← f.isIntertwining, he, he, g.isIntertwining]

theorem IsCosocle.equiv_of_surjective (h : IsCosocle σ π) (hτ : τ.IsIrreducible)
    (g : π.IntertwiningMap τ) (hg : Function.Surjective g) : Nonempty (τ.Equiv σ) := by
  obtain ⟨-, f, hf, hker⟩ := h
  exact g.nonempty_equiv_of_ker_eq hg f hf (hker _ (g.isCoatom_ker hτ hg))

theorem IsCosocle.unique (h : IsCosocle σ π) (h' : IsCosocle τ π) : Nonempty (τ.Equiv σ) := by
  obtain ⟨hτ, g, hg, -⟩ := h'
  exact h.equiv_of_surjective hτ g hg

end Representation

#print axioms Representation.isCosocle_self
#print axioms Representation.IsCosocle.unique
