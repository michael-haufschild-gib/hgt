import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbsoluteFixingSubgroupTopology
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicFixingCharacters

/-! If the larger field lies in the cyclotomic tower, its
cyclotomic kernel equals the base kernel under restriction of scalars. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open UpperTheory.V.Two

namespace UpperTheory.V.Kum

variable (F E Ω : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Field Ω] [Algebra F E] [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω]
    [IsAlgClosure F Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]

theorem cycZ_galEmb (g : G E Ω) : cycZ F Ω l (galEmb F E Ω g) = cycZ E Ω l g := rfl

def cyclotomicKernelFieldEquiv (h : (cycZ F Ω l).ker ≤ galOf F E Ω) :
    (cycZ E Ω l).ker ≃ₜ* (cycZ F Ω l).ker := by
  let P := galOf F E Ω
  let CE := galOfContinuousMulEquiv F E Ω
  let H := (cycZ F Ω l).ker
  let U := (cycZ E Ω l).ker
  let incl (u : H) : P := ⟨u.val, h u.property⟩
  have ht (g : G E Ω) : (CE g).val = galEmb F E Ω g := rfl
  let toFun (u : U) : H := ⟨galEmb F E Ω u.val, by exact u.property⟩
  let invFun (u : H) : U :=
    ⟨CE.symm (incl u), by
      change cycZ E Ω l (CE.symm (incl u)) = 1
      rw [← cycZ_galEmb F E Ω l, ← ht, CE.apply_symm_apply]
      exact u.property⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun u => Subtype.ext ?_
      right_inv := fun u => Subtype.ext ?_
      map_mul' := fun u v => Subtype.ext (map_mul (galEmb F E Ω) u.val v.val)
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · change CE.symm _ = u.val
    rw [CE.symm_apply_eq]
    apply Subtype.ext
    rfl
  · change galEmb F E Ω (CE.symm (incl u)) = u.val
    rw [← ht, CE.apply_symm_apply]
  · apply Continuous.subtype_mk
    exact (isEmbedding_restrictScalars_absGalois F E Ω).continuous.comp continuous_subtype_val
  · apply Continuous.subtype_mk
    exact CE.symm.continuous.comp (continuous_subtype_val.subtype_mk _)

@[simp] theorem cyclotomicKernelFieldEquiv_val (h : (cycZ F Ω l).ker ≤ galOf F E Ω)
    (u : (cycZ E Ω l).ker) :
    (cyclotomicKernelFieldEquiv F E Ω l h u).val = galEmb F E Ω u.val := rfl

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.cyclotomicKernelFieldEquiv_val
