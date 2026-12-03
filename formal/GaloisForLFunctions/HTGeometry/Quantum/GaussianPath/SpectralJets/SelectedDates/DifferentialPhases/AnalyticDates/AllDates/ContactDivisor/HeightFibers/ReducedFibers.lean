import GaloisForLFunctions.HTGeometry.DifferentialLurothScalarExtensionSquarefree
import GaloisForLFunctions.HTGeometry.PolynomialBezoutDenominator
import Mathlib.Algebra.Polynomial.Bivariate

/-! # Reduced phase fibers of an irreducible height equation -/

open Polynomial Set
namespace GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
noncomputable section

/-- Clearing the Bézout identity with the derivative gives one nonzero
polynomial in height and the other phases. Its nonzero values exclude
repeated factors of positive degree in the chosen phase. -/
private theorem pivot_denominator {K J : Type*} [Field K] [CharZero K]
    (P : Polynomial (Polynomial (MvPolynomial J K))) (hp : Irreducible P) :
    ∃ r : Polynomial (MvPolynomial J K), r≠0 ∧
      ∀ e : MvPolynomial J K, r.eval e≠0 → ∀ q : Polynomial (MvPolynomial J K),
        q^2 ∣ P.map (evalRingHom e) → q.natDegree=0 := by
  classical
  let R := Polynomial (MvPolynomial J K)
  have bez : ∃ U V : Polynomial R, ∃ r : R, r≠0 ∧ U*P+V*P.derivative=Polynomial.C r := by
    by_cases h : P.natDegree=0
    · have he := eq_C_of_natDegree_eq_zero h
      refine ⟨1,0,P.coeff 0,fun hz => hp.ne_zero (he.trans (by rw [hz,map_zero])),?_⟩
      simpa only [one_mul,zero_mul,add_zero] using he
    · let L := FractionRing R
      let inc := algebraMap R L
      have hirr : Irreducible (P.map inc) :=
        (hp.isPrimitive h).irreducible_iff_irreducible_map_fraction_map.mp hp
      have hc : IsCoprime (P.map inc) (P.derivative.map inc) := by
        rw [←derivative_map]
        exact hirr.separable
      exact exists_bezout_of_isCoprime_map hc
  obtain ⟨U,V,r,hr,h⟩ := bez
  refine ⟨r,hr,?_⟩
  intro e he q hq
  let ev := evalRingHom e
  have hb := congrArg (Polynomial.map ev) h
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,←derivative_map] at hb
  obtain ⟨w,hw⟩ := hq
  have hd : q ∣ (P.map ev).derivative := by
    rw [hw,pow_two,derivative_mul,derivative_mul]
    exact ⟨q.derivative*w+q.derivative*w+q*w.derivative,by ring⟩
  have hh := dvd_C_of_dvd_of_dvd hb ((dvd_pow_self q (by decide : 2≠0)).trans ⟨w,hw⟩) hd
  exact Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd hh (C_ne_zero.mpr he)).trans_eq (natDegree_C _))

private theorem map_swap_eval {A : Type*} [CommRing A] (e : A) (W : A[X][X]) :
    (Bivariate.swap W).map (evalRingHom e)=W.eval (Polynomial.C e) := by
  have hid : (evalRingHom e).comp (Polynomial.C : A →+* A[X])=RingHom.id A :=
    RingHom.ext fun a => eval_C
  induction W using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add,Polynomial.map_add,eval_add,ha,hb]
  | monomial n a =>
    simp only [Bivariate.swap_monomial,Polynomial.map_mul,Polynomial.map_map,hid,Polynomial.map_id,
      Polynomial.map_C,Polynomial.map_pow,eval_monomial,map_pow,
      show (evalRingHom e) Polynomial.X=e from eval_X]

private theorem finite_pivot_heights {J K : Type*} [Field K] [CharZero K]
    (Q : Polynomial (MvPolynomial J K)) (hQ : Irreducible Q) (i : J) :
    ∃ B : Set K, B.Finite ∧ ∀ y∉B, ∀ p : MvPolynomial J K,
      p*p ∣ Q.eval (MvPolynomial.C y) → MvPolynomial.degreeOf i p=0 := by
  classical
  let A := MvPolynomial {j : J // j≠i} K
  let f := mvPolynomialPolynomialEquivAt (K:=K) i
  let chart := (Polynomial.mapEquiv f.toRingEquiv).trans (Bivariate.swap (R:=A)).toRingEquiv
  obtain ⟨r,hr,hreg⟩ := pivot_denominator (chart Q) (hQ.map chart)
  let bad := (MvPolynomial.C : K → A) ⁻¹' {u | r.IsRoot u}
  refine ⟨bad,(finite_setOf_isRoot hr).preimage (MvPolynomial.C_injective _ _).injOn,?_⟩
  intro y he p hp
  let e : A := MvPolynomial.C y
  have he' : r.eval e≠0 := he
  have hswap : (chart Q).map (evalRingHom e)=f (Q.eval (MvPolynomial.C y)) := by
    change (Bivariate.swap (Q.map f.toRingHom)).map (evalRingHom e)=f.toRingHom _
    rw [←Polynomial.eval₂_at_apply,←Polynomial.eval_map,
      show f.toRingHom (MvPolynomial.C y)=Polynomial.C e from f.commutes y]
    exact map_swap_eval e _
  obtain ⟨w,hw⟩ := hp
  have hd : (f p)^2 ∣ (chart Q).map (evalRingHom e) := by
    refine ⟨f w,?_⟩
    rw [hswap,hw,map_mul,map_mul,pow_two]
  exact (mvPolynomial_degreeOf_eq_natDegree_asPolynomialAt i p).trans (hreg e he' (f p) hd)

/-- Only finitely many scalar heights give a non-squarefree section
of an irreducible equation in finitely many phase coordinates and height. -/
theorem finite_nonreduced_heights {J K : Type*} [Fintype J] [Field K] [CharZero K]
    (Q : Polynomial (MvPolynomial J K)) (hQ : Irreducible Q) :
    {y : K | ¬ Squarefree (Q.eval (MvPolynomial.C y))}.Finite := by
  classical
  choose B hB hreg using finite_pivot_heights Q hQ
  let zero := (MvPolynomial.C : K → MvPolynomial J K) ⁻¹' {x | Q.IsRoot x}
  have hz : zero.Finite := (finite_setOf_isRoot hQ.ne_zero).preimage (MvPolynomial.C_injective _ _).injOn
  apply (hz.union (Set.finite_iUnion hB)).subset
  intro y hy
  by_contra hout
  have hne : Q.eval (MvPolynomial.C y)≠0 := fun he => hout (Or.inl he)
  obtain ⟨p,hp,hd⟩ : ∃ p, Irreducible p ∧ p*p ∣ Q.eval (MvPolynomial.C y) := by
    by_contra! h
    exact hy ((squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hne).mpr h)
  obtain ⟨i,hi⟩ := mvPolynomial_vars_nonempty_of_ne_zero_of_not_isUnit hp.ne_zero hp.not_isUnit
  exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi)
    (hreg i y (fun h => hout (Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩))) p hd)

#print axioms finite_nonreduced_heights
end
end GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
