import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContinuationRank
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Div

/-!
# Finite detection with one operation

A state space of dimension at most n detects a marked vector outside a
T-invariant subspace U exactly when some monic polynomial of degree at
most n leaves it outside U plus the image of p(T). For a local parameter,
all polynomials invertible at zero are surjective modulo U. In this case
a single power Tⁿ suffices, giving the first failed order of approximation.
-/

namespace HTGeometry.ConstraintRelativity.Continuation
open Module Polynomial
noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- One available continuation. -/
def single (T : End k V) (_ : Unit) := T

theorem pow_mem {T : End k V} {U : Submodule k V} (hu : Stable (single T) U)
    (i : ℕ) {x : V} (hx : x ∈ U) : (T^i) x ∈ U := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [pow_succ',End.mul_apply]
    exact hu () _ ih

private theorem quotient_annihilator (T : End k V) (N : Submodule k V)
    (hs : Stable (single T) N) [FiniteDimensional k (V ⧸ N)] :
    ∃ p : k[X], p.Monic ∧ p.natDegree = finrank k (V ⧸ N) ∧
      LinearMap.range (aeval T p) ≤ N := by
  let S : End k (V ⧸ N) := N.mapQ N T (fun _ hx => hs () _ hx)
  have hp (i : ℕ) (x : V) : N.mkQ ((T^i) x) = (S^i) (N.mkQ x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,← ih]
      rfl
  have he (p : k[X]) (x : V) : N.mkQ (aeval T p x) = aeval S p (N.mkQ x) := by
    induction p using Polynomial.induction_on' with
    | add p q h g => rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,h,g]
    | monomial n a =>
      rw [aeval_monomial,aeval_monomial,End.mul_apply,End.mul_apply,
        algebraMap_end_apply,algebraMap_end_apply,map_smul,hp]
  refine ⟨_,S.charpoly_monic,S.charpoly_natDegree,?_⟩
  rintro _ ⟨x,rfl⟩
  have h := he S.charpoly x
  rwa [S.aeval_self_charpoly,LinearMap.zero_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at h

/-- The first n iterates already determine every later one for a
readout annihilating the range of a monic degree n polynomial. -/
private theorem last_vanishes (T : End k V) {p : k[X]} (hp : p.Monic)
    (f : V →ₗ[k] k) (hf : LinearMap.range (aeval T p) ≤ LinearMap.ker f)
    (x : V) (hx : ∀ i < p.natDegree, f ((T^i) x) = 0) : f ((T^p.natDegree) x) = 0 := by
  have e := LinearMap.mem_ker.mp (hf (LinearMap.mem_range_self (aeval T p) x))
  have he := p.as_sum_range_C_mul_X_pow
  rw [Finset.sum_range_succ,hp.coeff_natDegree,map_one,one_mul] at he
  rw [he] at e
  rw [map_add,LinearMap.add_apply,map_add,map_pow,aeval_X,map_sum,LinearMap.sum_apply,map_sum] at e
  have hz : ∀ i ∈ Finset.range p.natDegree, f (aeval T (C (p.coeff i)*X^i) x) = 0 := by
    intro i hi
    rw [aeval_mul,aeval_C,map_pow,aeval_X,End.mul_apply,algebraMap_end_apply,
      map_smul,hx _ (Finset.mem_range.mp hi),smul_zero]
  rwa [Finset.sum_eq_zero hz,zero_add] at e

/-- The monic polynomial can be chosen after the vector to separate
has been specified. No finiteness is required of V. -/
theorem single_iff_polynomial (T : End k V) (U : Submodule k V) (hu : Stable (single T) U)
    (b : V) (n : ℕ) :
    retains (single T) U b n ↔ ∃ p : k[X], p.Monic ∧ p.natDegree ≤ n ∧
      b ∉ U ⊔ LinearMap.range (aeval T p) := by
  constructor
  · rintro ⟨N,hn,hs,hb,hfin,hr⟩
    obtain ⟨p,hp,he,hq⟩ := quotient_annihilator T N hs
    exact ⟨p,hp,he.le.trans hr,fun e => hb ((sup_le hn hq) e)⟩
  · rintro ⟨p,hp,hn,hb⟩
    let E := U ⊔ LinearMap.range (aeval T p)
    have he : E.mkQ b ≠ 0 := by
      rw [Submodule.mkQ_apply,Ne,Submodule.Quotient.mk_eq_zero]
      exact hb
    obtain ⟨g,hg⟩ := not_forall.mp (mt (forall_dual_apply_eq_zero_iff k (E.mkQ b)).mp he)
    let f := g.comp E.mkQ
    have hf : E ≤ LinearMap.ker f := by
      intro x hx
      rw [LinearMap.mem_ker,show f = g.comp E.mkQ from rfl,LinearMap.comp_apply,
        Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero E).mpr hx,map_zero]
    let F : V →ₗ[k] (Fin p.natDegree → k) :=
      { toFun := fun x i => f ((T^i.val) x)
        map_add' := by intros; funext i; simp
        map_smul' := by intros; funext i; simp }
    have vanish (x : V) (hx : x ∈ LinearMap.ker F) :
        ∀ i ≤ p.natDegree, f ((T^i) x) = 0 := by
      have h (i) (hi : i < p.natDegree) : f ((T^i) x) = 0 :=
        congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩
      intro i hi
      rcases hi.eq_or_lt with rfl|hlt
      · exact last_vanishes T hp f (le_sup_right.trans hf) x h
      · exact h i hlt
    refine ⟨_,?_,?_,?_,F.quotKerEquivRange.symm.finiteDimensional,?_⟩
    · intro x hx
      rw [LinearMap.mem_ker]
      funext i
      exact LinearMap.mem_ker.mp (hf (Submodule.mem_sup_left (pow_mem hu _ hx)))
    · intro _ x hx
      rw [LinearMap.mem_ker]
      funext i
      change f ((T^i.val) (T x)) = 0
      rw [← End.mul_apply,← pow_succ]
      exact vanish x hx _ i.isLt
    · intro h
      have e := vanish b h 0 (Nat.zero_le _)
      rw [pow_zero,End.one_apply] at e
      exact hg e
    · rw [F.quotKerEquivRange.finrank_eq]
      apply (Submodule.finrank_le _).trans
      rwa [finrank_pi,Fintype.card_fin]

/-- Polynomials not vanishing at the origin act surjectively modulo U. -/
def LocalAtZero (T : End k V) (U : Submodule k V) : Prop :=
  ∀ p : k[X], p.eval 0 ≠ 0 → ∀ x : V, ∃ y, x - aeval T p y ∈ U

/-- In the local case, retained discrepancies are exactly the ones
that cannot be repaired by a perturbation of order n. -/
theorem single_iff_power (T : End k V) (U : Submodule k V) (hu : Stable (single T) U)
    (hl : LocalAtZero T U) (b : V) (n : ℕ) :
    retains (single T) U b n ↔ b ∉ U ⊔ LinearMap.range (T^n) := by
  rw [single_iff_polynomial T U hu]
  constructor
  · rintro ⟨p,hp,hn,hb⟩
    obtain ⟨q,he,hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp.ne_zero 0
    rw [map_zero,sub_zero] at he hq
    rw [X_dvd_iff,coeff_zero_eq_eval_zero] at hq
    let m := rootMultiplicity 0 p
    have hm : m ≤ n := by
      have h := natDegree_le_of_dvd (show (X:k[X])^m ∣ p from ⟨q,he⟩) hp.ne_zero
      rw [natDegree_X_pow] at h
      exact h.trans hn
    suffices hs : U ⊔ LinearMap.range (T^n) ≤ U ⊔ LinearMap.range (aeval T p) from
      fun he => hb (hs he)
    refine sup_le le_sup_left ?_
    rintro _ ⟨x,rfl⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨y,hy⟩ := hl q hq ((T^l) x)
    apply Submodule.mem_sup.mpr
    refine ⟨_,pow_mem hu m hy,_,LinearMap.mem_range_self (aeval T p) y,?_⟩
    rw [map_sub,pow_add,End.mul_apply,he,aeval_mul,map_pow,aeval_X,End.mul_apply]
    exact sub_add_cancel _ _
  · intro h
    exact ⟨X^n,monic_X_pow _,(natDegree_X_pow _).le,by rwa [map_pow,aeval_X]⟩

end
end HTGeometry.ConstraintRelativity.Continuation
