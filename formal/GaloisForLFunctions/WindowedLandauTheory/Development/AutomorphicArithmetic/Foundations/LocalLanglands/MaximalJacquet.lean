import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.JacquetCoinvariants
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockLabelRefinement
import Mathlib.Data.Nat.Find

/-! A nonzero Jacquet module can be chosen with as many blocks as possible.
Every proper refinement of its block decomposition then has zero Jacquet module. -/

noncomputable section

open Matrix Representation GaloisForLFunctions.HTGeometry

namespace GlobalTheory.GLp

variable {k : Type} [Field k] {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) k) V)

private theorem nontrivial_jacquet_const [Nontrivial V] :
    Nontrivial (JacquetModule (fun _ : Fin n => 0) ρ) := by
  let N := blockUnipotentRadical k (fun _ : Fin n => 0)
  let σ := ρ.comp N.subtype
  have hu (u : N) : u.val = 1 := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact sub_eq_zero.mp (mem_blockUnipotentRadical.mp u.2 i j le_rfl)
  have hker : Coinvariants.ker σ ≤ ⊥ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨u, x⟩, rfl⟩
    change ρ u.val x - x ∈ (⊥ : Submodule ℂ V)
    rw [hu u, map_one, Module.End.one_apply, sub_self]
    exact Submodule.zero_mem _
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨⟨Coinvariants.mk σ v, 0, fun hz => hv ?_⟩⟩
  exact (Submodule.mem_bot ℂ).mp (hker ((Coinvariants.mk_eq_zero σ).mp hz))

theorem exists_maximalJacquetLabels [Nontrivial V] :
    ∃ b : Fin n → ℕ, Nontrivial (JacquetModule b ρ) ∧
      ∀ c : Fin n → ℕ, (∃ i j, b i = b j ∧ c i ≠ c j) →
        Subsingleton (JacquetModule (refineBlockLabels b c) ρ) := by
  classical
  let P (r : ℕ) : Prop := ∃ b : Fin n → ℕ, Nat.card (Set.range b) = r ∧
    Nontrivial (JacquetModule b ρ)
  have hb (b : Fin n → ℕ) : Nat.card (Set.range b) ≤ n :=
    (reporterRange_card_le_domain b).trans (Fintype.card_fin n).le
  have h0 : P (Nat.card (Set.range (fun _ : Fin n => (0 : ℕ)))) :=
    ⟨_, rfl, nontrivial_jacquet_const ρ⟩
  obtain ⟨b, hcard, hnt⟩ := Nat.findGreatest_spec (P := P) (hb _) h0
  refine ⟨b, hnt, fun c hsplit => ?_⟩
  rw [← not_nontrivial_iff_subsingleton]
  intro hnt'
  have hlt := card_range_lt_refineBlockLabels hsplit
  rw [hcard] at hlt
  exact Nat.findGreatest_is_greatest (P := P) hlt (hb _) ⟨_, rfl, hnt'⟩

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_maximalJacquetLabels
