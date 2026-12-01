import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockParabolicSplitting
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockLeviAdmissibility

/-! A representation of a parabolic with trivial radical action has
the same stable subspaces as its restriction to the diagonal Levi. -/

noncomputable section

open Matrix Representation

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {n m : ℕ} {d : Fin m → ℕ} (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n)

local notation "β" => parabolicLabel d e
local notation "L" => BlockLeviGroup (K := K) e
local notation "P" => blockParabolic K β

def blockLeviInclusion : L →* P :=
  Subgroup.inclusion fun g hg => by
    obtain ⟨u, rfl⟩ := hg
    exact (blockDiagonalParabolicOver e u).2

theorem continuous_blockLeviInclusion : Continuous (blockLeviInclusion (K := K) e) :=
  continuous_subtype_val.subtype_mk _

variable {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (blockParabolic K (parabolicLabel d e)) V)

theorem exists_levi_eq_parabolic_action
    (hσ : ∀ p : P, p.val ∈ blockUnipotentRadical K β → σ p = 1) (p : P) :
    ∃ l : L, σ (blockLeviInclusion e l) = σ p := by
  let q := blockDiagonalPart e p
  let u := q⁻¹ * p
  let l : L := ⟨q.val, ⟨coordinateLeviOver d e p, rfl⟩⟩
  have hq : blockLeviInclusion e l = q := Subtype.ext rfl
  have hu : u.val ∈ blockUnipotentRadical K β := blockDiagonalPart_inv_mul_mem_radical e p
  have hp : q * u = p := mul_inv_cancel_left q p
  refine ⟨l, ?_⟩
  rw [hq, ← hp, map_mul, hσ u hu, mul_one]

theorem irreducible_blockLevi_restriction [σ.IsIrreducible]
    (hσ : ∀ p : P, p.val ∈ blockUnipotentRadical K β → σ p = 1) :
    Representation.IsIrreducible (σ.comp (blockLeviInclusion e)) := by
  let f : Subrepresentation (σ.comp (blockLeviInclusion e)) ≃o Subrepresentation σ :=
    { toFun := fun W => ⟨W.toSubmodule, fun p v hv => by
        obtain ⟨l, h⟩ := exists_levi_eq_parabolic_action e σ hσ p
        rw [← h]
        exact W.apply_mem_toSubmodule l hv⟩
      invFun := fun W => ⟨W.toSubmodule, fun l _ hv => W.apply_mem_toSubmodule (blockLeviInclusion e l) hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact f.isSimpleOrder

theorem finite_invariants_of_levi_restriction [σ.IsIrreducible]
    (hσ : ∀ p : P, p.val ∈ blockUnipotentRadical K β → σ p = 1)
    (hL : IsSmoothLeviCuspidal (K := K) e
      (σ.comp (blockLeviInclusion e)))
    (H : Subgroup P) (hH : IsOpen (H : Set P)) :
    FiniteDimensional ℂ (invariants (σ.comp H.subtype)) := by
  let H' := H.comap (blockLeviInclusion e)
  letI := irreducible_blockLevi_restriction e σ hσ
  letI : FiniteDimensional ℂ (invariants ((σ.comp (blockLeviInclusion e)).comp H'.subtype)) :=
    finite_invariants_of_smoothLeviCuspidal e _ hL H' (hH.preimage (continuous_blockLeviInclusion e))
  exact Submodule.finiteDimensional_of_le
    (show invariants (σ.comp H.subtype) ≤
      invariants ((σ.comp (blockLeviInclusion e)).comp H'.subtype) from
      fun _ hv g => hv ⟨blockLeviInclusion e g.val, g.2⟩)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.irreducible_blockLevi_restriction
#print axioms GlobalTheory.GLp.finite_invariants_of_levi_restriction
