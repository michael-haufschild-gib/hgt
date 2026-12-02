import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! # Leading coefficients at omitted values of a varying algebraic gap -/

open Polynomial Set
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
noncomputable section
variable {F : Type*} [Field F]

/-- Two equations share field roots at infinitely many gap values. If the
second equation specializes to a nonzero constant at a proposed gap, the
first must lose its leading field coefficient there. -/
theorem leadingCoeff_zero_of_common_roots (G B : F[X][X]) {v c : F}
    (hc : c≠0) (hB : B.map (evalRingHom v)=C c)
    (h : {x : F | ∃ t : F, G.eval₂ (evalRingHom x) t=0 ∧ B.eval₂ (evalRingHom x) t=0}.Infinite) :
    G.leadingCoeff.eval v=0 := by
  let m := G.natDegree
  let n := B.natDegree+1
  let R := G.resultant B m n
  obtain ⟨p,q,_,_,hid⟩ := exists_mul_add_mul_eq_C_resultant G B (le_refl m)
    (Nat.le_succ B.natDegree) (Or.inr (Nat.succ_ne_zero _))
  have hz : R=0 := by
    apply R.eq_zero_of_infinite_isRoot
    apply h.mono
    rintro x ⟨t,hg,hb⟩
    let φ := eval₂RingHom (evalRingHom x) t
    have he := congrArg φ hid
    have hg' : φ G=0 := hg
    have hb' : φ B=0 := hb
    rw [map_add,map_mul,map_mul,hg',hb',zero_mul,zero_mul,add_zero] at he
    exact (Polynomial.eval₂_C ..).symm.trans he.symm
  have he := resultant_map_map G B m n (evalRingHom v)
  rw [hB,resultant_C_right,coeff_map,show G.coeff m=G.leadingCoeff from coeff_natDegree,
    show G.resultant B m n=0 from hz,map_zero] at he
  by_contra hn
  exact (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hc)) he

#print axioms leadingCoeff_zero_of_common_roots
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
