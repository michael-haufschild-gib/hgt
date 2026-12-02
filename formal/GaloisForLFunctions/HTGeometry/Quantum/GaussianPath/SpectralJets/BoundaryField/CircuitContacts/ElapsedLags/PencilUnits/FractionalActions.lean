import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.CommonRoots
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # A finite exceptional set for fractional spectral actions -/

open Polynomial Set
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
noncomputable section
variable {F : Type*} [Field F]

/-- Clear the denominator of the monic action equation after substituting
`u=b*x/(κ-d*x)`. The outer variable is the field parameter. -/
private def cleared (Q : F[X][X]) (b κ d : F) : F[X][X] :=
  ∑ j ∈ Finset.range (Q.natDegree+1), (Q.coeff j).map C *
    C ((C b*X)^j*(C κ-C d*X)^(Q.natDegree-j))

private theorem read_cleared (Q : F[X][X]) (b κ d x t : F) :
    (cleared Q b κ d).eval₂ (evalRingHom x) t =
    ∑ j ∈ Finset.range (Q.natDegree+1), (Q.coeff j).eval t*((b*x)^j*(κ-d*x)^(Q.natDegree-j)) := by
  have hc : (evalRingHom x).comp (C : F→+*F[X])=RingHom.id F := by ext; simp
  simp only [cleared,eval₂_finsetSum,eval₂_mul,eval₂_map,hc,eval₂_C,coe_evalRingHom,
    eval_mul,eval_C,eval_X,eval_sub,eval_pow]
  rfl

private theorem constant_specialization [Infinite F] (Q : F[X][X]) (hQ : Q.Monic) (b κ d v : F)
    (hv : κ-d*v=0) :
    (cleared Q b κ d).map (evalRingHom v)=C ((b*v)^Q.natDegree) := by
  apply Polynomial.funext
  intro t
  rw [eval_map,read_cleared,eval_C,hv,Finset.sum_eq_single Q.natDegree]
  · simp [hQ.coeff_natDegree]
  · intro j hj hne
    have hlt := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hne
    rw [zero_pow (Nat.sub_pos_of_lt hlt).ne',mul_zero,mul_zero]
  · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

private theorem cleared_root (Q : F[X][X]) (b κ d x u t : F)
    (hu : Q.eval₂ (evalRingHom t) u=0) (hx : b*x=(κ-d*x)*u) :
    (cleared Q b κ d).eval₂ (evalRingHom x) t=0 := by
  rw [read_cleared,hx]
  have hsum := congrArg (fun z : F => z*(κ-d*x)^Q.natDegree) hu
  rw [eval₂_eq_sum_range,Finset.sum_mul,zero_mul] at hsum
  refine Eq.trans (Finset.sum_congr rfl ?_) hsum
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  calc
    _ = (Q.coeff j).eval t*u^j*((κ-d*x)^j*(κ-d*x)^(Q.natDegree-j)) := by rw [mul_pow]; ring
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le hj']; rfl

/-- A monic equation for the action suffices. Every varying gap branch with
constant shifted action omits a pole only at a zero of the leading field
coefficient of the gap equation, independently of the action equation. -/
theorem exceptional_pole [Infinite F] (G Q : F[X][X]) (hQ : Q.Monic) {b κ d v : F}
    (hbv : b*v≠0) (hv : κ-d*v=0)
    (h : {x : F | ∃ t u : F, G.eval₂ (evalRingHom x) t=0 ∧
      Q.eval₂ (evalRingHom t) u=0 ∧ b*x=(κ-d*x)*u}.Infinite) :
    G.leadingCoeff.eval v=0 := by
  apply leadingCoeff_zero_of_common_roots G (cleared Q b κ d) (pow_ne_zero _ hbv)
    (constant_specialization Q hQ b κ d v hv)
  apply h.mono
  rintro x ⟨t,u,hg,hu,hx⟩
  exact ⟨t,hg,cleared_root Q b κ d x u t hu hx⟩

#print axioms exceptional_pole
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
