import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.JacquetRefinementCoinvariants
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.ParabolicLeviRestriction

/-! A smooth quotient of a finest nonzero Jacquet module is cuspidal
on the Levi. Its parabolic radical acts trivially. -/

noncomputable section

open Matrix Representation

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {n m : ℕ} {d : Fin m → ℕ} (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n)

local notation "β" => parabolicLabel d e
local notation "L" => BlockLeviGroup (K := K) e
local notation "P" => blockParabolic K β

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (GL (Fin n) K) V) (σ : Representation ℂ (blockParabolic K (parabolicLabel d e)) W)
  (q : IntertwiningMap (jacquetAction (parabolicLabel d e) ρ) σ) (hq : Function.Surjective q)

include hq in
theorem jacquetQuotient_radical_trivial (p : P) (hp : p.val ∈ blockUnipotentRadical K β) :
    σ p = 1 := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := hq w
  have he : q (jacquetAction β ρ p v) = σ p (q v) :=
    LinearMap.congr_fun (q.isIntertwining' p) v
  rw [jacquetAction_eq_one_of_mem_radical β ρ p hp, Module.End.one_apply] at he
  exact he.symm

include hq in
theorem smoothLeviCuspidal_of_jacquet_quotient
    (hσ : ∀ w : W, IsOpen {p : P | σ p w = w})
    (hzero : ∀ c : Fin n → ℕ, (∃ i j, β i = β j ∧ c i ≠ c j) →
      Subsingleton (JacquetModule (refineBlockLabels β c) ρ)) :
    IsSmoothLeviCuspidal (K := K) e
      (σ.comp (blockLeviInclusion e)) := by
  refine ⟨fun w => (hσ w).preimage (continuous_blockLeviInclusion e), fun c hc => ?_⟩
  let J := refinedLeviRadical (k := K) e c
  let N := blockLeviRadical (K := K) e c
  let σJ := σ.comp J.subtype
  let σN := (σ.comp (blockLeviInclusion e)).comp N.subtype
  let πJ := (jacquetAction β ρ).comp J.subtype
  letI : Subsingleton (Coinvariants πJ) :=
    subsingleton_coinvariants_of_jacquet_refinement e ρ c (hzero c hc)
  let f : IntertwiningMap πJ σJ := ⟨q.toLinearMap, fun g => q.isIntertwining' g.val⟩
  let F := Coinvariants.map πJ σJ f
  have hf : Function.Surjective F := by
    intro y
    obtain ⟨w, rfl⟩ := Coinvariants.mk_surjective σJ y
    obtain ⟨v, rfl⟩ := hq w
    exact ⟨Coinvariants.mk πJ v, Coinvariants.map_mk f v⟩
  letI : Subsingleton (Coinvariants σJ) := hf.subsingleton
  have htop : Coinvariants.ker σJ = ⊤ := by
    refine eq_top_iff.mpr fun w _ => ?_
    exact (Coinvariants.mk_eq_zero σJ).mp (Subsingleton.elim _ 0)
  have hle : Coinvariants.ker σJ ≤ Coinvariants.ker σN := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨g, w⟩, rfl⟩
    let l : L := ⟨g.val.val, g.2.1⟩
    exact Coinvariants.sub_mem_ker (ρ := σN) (⟨l, g.2.2⟩ : N) w
  exact eq_top_iff.mpr (htop ▸ hle)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.smoothLeviCuspidal_of_jacquet_quotient
