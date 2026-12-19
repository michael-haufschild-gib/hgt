import GaloisForLFunctions.HilbertMetric.Kernels.InterpolationResidual
import GaloisForLFunctions.CurvesOverFiniteFields.EulerCharacteristic

/-!
# The dimension invisible on the chosen observations

Inside the interval of common jets, the discrepancy quotient of a
covered family is precisely the discrepancy quotient of the original
linear family. Thus the interval preserves all relative codimensions.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace Contact

open GaloisForLFunctions.CurvesOverFiniteFields

variable {ρ : Test ι κ} {L : Family κ}

def upper (ρ : Test ι κ) (N : ℕ) := cover ρ N ⊤

def scaled (ι : Type*) (N : ℕ) : VectorPolys ι →ₗ[ℝ] VectorPolys ι where
  toFun x := (X:ℝ[X])^N • x
  map_add' _ _ := smul_add _ _ _
  map_smul' c x := smul_comm _ c x

def report (ρ : Test ι κ) (N : ℕ) (L : Family κ) :=
  (cover ρ N L).mkQ.comp (scaled ι N)

theorem report_range (ρ : Test ι κ) (N : ℕ) (L : Family κ) :
    LinearMap.range (report ρ N L) = (upper ρ N).map (cover ρ N L).mkQ := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,includes_change (ρ := ρ) (x := x) (L := ⊤) trivial N,rfl⟩
  · rintro ⟨_,⟨p,x,_,rfl⟩,rfl⟩
    refine ⟨x,?_⟩
    have hh : (cover ρ N L).mkQ (common p) = 0 := by
      rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
      exact includes_base _ _ _ _
    rw [map_add,hh,zero_add]
    rfl

def quotient (hz : ρ 1 = 0) (ho : Function.Surjective ρ) (N : ℕ) (L : Family κ) :
    subQuot (cover ρ N L) (upper ρ N) ≃ₗ[ℝ] (VectorPolys κ ⧸ L) := by
  have hh (x : VectorPolys ι) :
      ρ.restrictScalars ℝ x ∈ L ↔ x ∈ LinearMap.ker (report ρ N L) := by
    rw [LinearMap.restrictScalars_apply,LinearMap.mem_ker,report,LinearMap.comp_apply,
      ← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact (change_iff hz N L x).symm
  let e := comparison (ρ.restrictScalars ℝ) _ _ ho hh
  exact (mapMkQEquiv _ _).trans ((LinearEquiv.ofEq _ _ (report_range ρ N L).symm).trans
    ((report ρ N L).quotKerEquivRange.symm.trans e))

theorem codimension [Fintype ι] (hz : ρ 1 = 0) (ho : Function.Surjective ρ)
    (h : Depth N L) : loss (cover ρ N L) = loss (upper ρ N) + loss L := by
  letI := (depth ρ h).finite
  have e := finrank_quotient_eq_add (show cover ρ N L ≤ upper ρ N from mono _ _ le_top)
  rw [(quotient hz ho N L).finrank_eq] at e
  exact e

theorem bottom_size (κ : Type*) [Fintype κ] (N : ℕ) :
    loss (bottom κ N) = Fintype.card κ * N := by
  have he : jets N (bottom κ N) = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mp hx
  have hs := (low_depth κ N).size
  rw [he,finrank_bot,add_zero] at hs
  exact hs

theorem width [Fintype ι] [Fintype κ] (hz : ρ 1 = 0) (ho : Function.Surjective ρ) (N : ℕ) :
    loss (cover ρ N (bottom κ N)) = loss (upper ρ N) + Fintype.card κ * N := by
  rw [codimension hz ho (low_depth _ _),bottom_size]

end Contact

end
end HilbertMetric.PolynomialFrame
