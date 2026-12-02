import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.IrreducibleCosocle

/-! Equivalences identify the maximal proper subrepresentations
and transport the irreducible cosocle. -/

noncomputable section

namespace Representation

open scoped MonoidAlgebra

variable {k G V W : Type*} [Field k] [Monoid G]

section Subrepresentations

variable [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  {π : Representation k G V} {σ : Representation k G W}

def Equiv.subrepresentationCongr (e : π.Equiv σ) : Subrepresentation π ≃o Subrepresentation σ :=
  let f := IntertwiningMap.equivLinearMapAsModule π σ e.toIntertwiningMap
  let E := Submodule.orderIsoMapComapOfBijective f e.toLinearEquiv.bijective
  (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := π)).trans
    (E.trans (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := σ)).symm)

theorem Equiv.mem_subrepresentationCongr (e : π.Equiv σ) (S : Subrepresentation π) (w : W) :
    w ∈ e.subrepresentationCongr S ↔ e.symm w ∈ S := by
  change (∃ v : V, v ∈ S ∧ e v = w) ↔ e.symm w ∈ S
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa only [e.symm_apply_apply] using hv
  · intro hw
    exact ⟨e.symm w, hw, e.apply_symm_apply w⟩

end Subrepresentations

variable {V' W' : Type*} [AddCommMonoid V] [Module k V] [AddCommMonoid V'] [Module k V']
  [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
  {π : Representation k G V} {π' : Representation k G V'}
  {σ : Representation k G W} {σ' : Representation k G W'}

theorem IsCosocle.of_equiv (h : IsCosocle σ π) (a : σ.Equiv σ') (b : π.Equiv π') :
    IsCosocle σ' π' := by
  obtain ⟨hσ, f, hf, hker⟩ := h
  refine ⟨(OrderIso.isSimpleOrder_iff a.subrepresentationCongr).mp hσ,
    a.toIntertwiningMap.comp (f.comp b.symm.toIntertwiningMap),
    a.toLinearEquiv.surjective.comp (hf.comp b.symm.toLinearEquiv.surjective), ?_⟩
  intro T hT
  obtain ⟨S, rfl⟩ := b.subrepresentationCongr.surjective T
  rw [hker S ((b.subrepresentationCongr.isCoatom_iff S).mp hT)]
  apply SetLike.ext
  intro w
  rw [b.mem_subrepresentationCongr]
  change f (b.symm w) = 0 ↔ a (f (b.symm w)) = 0
  exact (map_eq_zero_iff _ a.toLinearEquiv.injective).symm

end Representation

#print axioms Representation.IsCosocle.of_equiv
