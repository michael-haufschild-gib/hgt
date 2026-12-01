import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeHodgeTrace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Extension of the coefficient field preserves the splitting trace
formula by tensor linearity and preserves injectivity by flatness. -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace UpperTheory.Gal.G3.Th

universe u

variable {B : Scheme.{0}} {R : Type} [Field R] (T : Th.{u} B R)
  (L : Type) [Field L] [Algebra R L]

def ext : Th.{u} B L where
  H p := ModuleCat.of L (L ⊗[R] T.H p)
  pull f h := (T.pull f h).baseChange L
  pull_id p h x := by
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul a y => rw [LinearMap.baseChange_tmul, T.pull_id p h y]
    | add x y hx hy => rw [map_add, hx, hy]
  pull_comp g f hg hf h x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a y => simp only [LinearMap.baseChange_tmul, T.pull_comp g f hg hf h y]
    | add x y hx hy => simp only [map_add, hx, hy]

theorem isTr_ext {Z Y : Scheme.{0}} {p : Z ⟶ B} {q : Y ⟶ B} {s : Y ⟶ Z}
    {tr : T.H q →ₗ[R] T.H p} (htr : T.IsTr p q s tr) :
    (T.ext L).IsTr p q s (tr.baseChange L) := by
  intro W r c hc J _ σ hσ hs x
  change (T.pull c hc).baseChange L (tr.baseChange L x) =
    ∑ j, (T.pull (σ j) (hσ j)).baseChange L x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finset.sum_const_zero]
  | tmul a y =>
    simp only [LinearMap.baseChange_tmul]
    rw [htr W r c hc J σ hσ hs y, TensorProduct.tmul_sum]
  | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]

theorem good_ext (hT : T.Good) : (T.ext L).Good where
  inj := by
    intro Z W p r c hc G _ _ a h
    change Function.Injective ((T.pull c hc).baseChange L)
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (hT.inj p r c hc G a h)
  tr := by
    intro Z Y p q s _ _ hs
    obtain ⟨tr, htr⟩ := hT.tr p q s hs
    exact ⟨tr.baseChange L, T.isTr_ext L htr⟩

end UpperTheory.Gal.G3.Th

#print axioms UpperTheory.Gal.G3.Th.good_ext
