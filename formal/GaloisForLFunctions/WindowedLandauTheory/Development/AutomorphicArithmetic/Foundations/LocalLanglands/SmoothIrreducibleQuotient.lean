import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothSubrepresentation
import Mathlib.RingTheory.Finiteness.Basic

/-! Finite generation over the group algebra supplies a maximal
proper subrepresentation. The quotient is irreducible and
inherits smoothness. -/

noncomputable section

open MonoidAlgebra

namespace Representation

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

private def quotientAction (N : Subrepresentation ρ) : Representation ℂ G (V ⧸ N.toSubmodule) :=
  ρ.quotient N.toSubmodule (fun g _ hv => N.apply_mem_toSubmodule g hv)

private theorem quotientAction_apply (N : Subrepresentation ρ) (g : G) (v : V) :
    quotientAction ρ N g (N.toSubmodule.mkQ v) = N.toSubmodule.mkQ (ρ g v) := rfl

private theorem quotientAction_irreducible (N : Subrepresentation ρ) (hN : IsCoatom N) :
    (quotientAction ρ N).IsIrreducible := by
  let q := N.toSubmodule.mkQ
  let r := quotientAction ρ N
  have hNtop : N.toSubmodule ≠ ⊤ :=
    fun h => hN.ne_top (Subrepresentation.toSubmodule_injective (h.trans rfl))
  haveI : Nontrivial (V ⧸ N.toSubmodule) := Submodule.Quotient.nontrivial_iff.mpr hNtop
  haveI : Nontrivial (Subrepresentation r) :=
    ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  refine ⟨fun X => ?_⟩
  let Y : Subrepresentation ρ :=
    ⟨X.toSubmodule.comap q, fun g {v} hv => by
      change q (ρ g v) ∈ X.toSubmodule
      exact (quotientAction_apply ρ N g v) ▸ X.apply_mem_toSubmodule g hv⟩
  have hNY : N ≤ Y := by
    intro v hv
    change q v ∈ X.toSubmodule
    rw [show q v = 0 from (Submodule.Quotient.mk_eq_zero N.toSubmodule).2 hv]
    exact Submodule.zero_mem _
  by_cases hY : Y = ⊤
  · right
    apply Subrepresentation.toSubmodule_injective
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨v, rfl⟩ := N.toSubmodule.mkQ_surjective x
    have hv : v ∈ Y.toSubmodule := hY.symm ▸ Submodule.mem_top
    exact hv
  · left
    have hYN : Y ≤ N := (isCoatom_iff_ge_of_le.mp hN).2 Y hY hNY
    apply Subrepresentation.toSubmodule_injective
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨v, rfl⟩ := N.toSubmodule.mkQ_surjective x
    exact (Submodule.mem_bot ℂ).mpr ((Submodule.Quotient.mk_eq_zero N.toSubmodule).2 (hYN hx))

theorem exists_smooth_irreducible_quotient [Nontrivial V] [Module.Finite ℂ[G] ρ.asModule]
    (hρ : ∀ v : V, IsOpen {g : G | ρ g v = v}) :
    ∃ (N : Subrepresentation ρ)
      (σ : Representation ℂ G (V ⧸ N.toSubmodule))
      (q : ρ.IntertwiningMap σ), Function.Surjective q ∧ σ.IsIrreducible ∧
        ∀ w, IsOpen {g : G | σ g w = w} := by
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  letI : Nontrivial ρ.asModule := ‹Nontrivial V›
  have hbot : (⊥ : Submodule ℂ[G] ρ.asModule) ≠ ⊤ := bot_ne_top
  obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule ℂ[G] ρ.asModule)).resolve_left hbot
  let N := e.symm M
  have hN : IsCoatom N := (e.symm.isCoatom_iff M).mpr hM
  let σ := quotientAction ρ N
  let q : ρ.IntertwiningMap σ := ⟨N.toSubmodule.mkQ, fun _ => LinearMap.ext fun _ => rfl⟩
  refine ⟨N, σ, q, N.toSubmodule.mkQ_surjective, quotientAction_irreducible ρ N hN, ?_⟩
  intro w
  obtain ⟨v, rfl⟩ := N.toSubmodule.mkQ_surjective w
  refine σ.isOpen_vectorStabilizer_of_open_subgroup (H := ρ.vectorStabilizer v) (hρ v) fun g hg => ?_
  rw [quotientAction_apply, (ρ.mem_vectorStabilizer v g).mp hg]

end Representation

#print axioms Representation.exists_smooth_irreducible_quotient
