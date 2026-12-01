import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.JacquetCoinvariants
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalParabolicIwasawa
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.IrreducibleOrbitSpan
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactSubgroupCosets
import Mathlib.RingTheory.Finiteness.Basic

/-! The Jacquet quotient of a cyclic smooth representation is
finitely generated over its parabolic group algebra. -/

noncomputable section

open Matrix Representation
open scoped MonoidAlgebra

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (b : Fin n → ℕ) (ρ : Representation ℂ (GL (Fin n) K) V)

theorem finite_jacquetAction_of_cyclic {v : V}
    (hv : IsOpen {g : GL (Fin n) K | ρ g v = v})
    (hspan : Submodule.span ℂ (Set.range fun g => ρ g v) = ⊤) :
    Module.Finite ℂ[blockParabolic K b] (jacquetAction b ρ).asModule := by
  classical
  let I := localIntegralGL (n := Fin n) K
  obtain ⟨R, -, hR⟩ := Subgroup.exists_finset_cosetRepresentatives I (ρ.vectorStabilizer v)
    (isCompact_localIntegralGL K) hv
  let σ := jacquetAction b ρ
  let q := jacquetMap b ρ
  let f := σ.asModuleEquiv.symm.toLinearMap.comp q.toLinearMap
  let S : Finset σ.asModule :=
    R.image fun x => f (ρ x v)
  let W := Submodule.span ℂ[blockParabolic K b] (S : Set σ.asModule)
  refine ⟨⟨S, eq_top_iff.mpr ?_⟩⟩
  have hW : ∀ g : GL (Fin n) K, f (ρ g v) ∈ W := by
    intro g
    obtain ⟨p, k, rfl⟩ := exists_localParabolic_mul_integral K b g
    obtain ⟨r, hr, hfix⟩ := hR k.val k.2
    have ha : ρ (r⁻¹ * k.val) v = v := hfix
    have he : ρ k.val v = ρ r v := by
      rw [show k.val = r * (r⁻¹ * k.val) by rw [mul_inv_cancel_left],
        map_mul, Module.End.mul_apply, ha]
    have hx : f (ρ r v) ∈ W := Submodule.subset_span (Finset.mem_image_of_mem _ hr)
    change f (ρ (p.val * k.val) v) ∈ W
    rw [map_mul, Module.End.mul_apply, he]
    change σ.asModuleEquiv.symm (q (ρ p.val (ρ r v))) ∈ W
    rw [show q (ρ p.val (ρ r v)) = σ p (q (ρ r v)) from
      q.isIntertwining' p |> fun h => LinearMap.congr_fun h (ρ r v),
      asModuleEquiv_symm_map_rho]
    exact W.smul_mem _ hx
  have hpre : Submodule.span ℂ (Set.range fun g => ρ g v) ≤
      (W.restrictScalars ℂ).comap f :=
    Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact hW g)
  intro z _
  obtain ⟨u, hu⟩ := jacquetMap_surjective b ρ (σ.asModuleEquiv z)
  have hf : f u = z := by
    change σ.asModuleEquiv.symm (q u) = z
    rw [hu, σ.asModuleEquiv.symm_apply_apply]
  rw [← hf]
  exact hpre (hspan.symm ▸ Submodule.mem_top)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.finite_jacquetAction_of_cyclic
