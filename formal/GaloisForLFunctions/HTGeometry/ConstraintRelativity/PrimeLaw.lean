import GaloisForLFunctions.HTGeometry.ConstraintRelativity.FibreOverAField
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum

/-!
# Integer laws with successive contacts p and p²

With the three pairs prescribed, there are exactly p unital integer
orders. A nonzero parameter requires the second divided difference to
be its multiple of the first modulo p. Only the zero parameter allows
an independent transfer to the last two branches.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {p : ℕ} {D : Subalgebra ℤ (Fin 3 → ℤ)}

theorem maximal_prime (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible

theorem sep_prime (hp : p.Prime) : Separated (p : ℤ) p :=
  separated_domain (mul_ne_zero (Nat.prime_iff_prime_int.mp hp).ne_zero
    (Nat.prime_iff_prime_int.mp hp).ne_zero)

def atPrime (hp : p.Prime) : ZMod p ≃ Fibre (p : ℤ) p :=
  (Int.quotientSpanNatEquivZMod p).toEquiv.symm.trans
    (nestedEquiv (maximal_prime hp) (sep_prime hp) (dvd_refl _))

theorem prime_card (hp : p.Prime) : Nat.card (Fibre (p : ℤ) p) = p :=
  (Nat.card_congr (atPrime hp)).symm.trans (Nat.card_zmod _)

theorem atPrime_test (hp : p.Prime) (q : ZMod p) (x u v : ℤ) :
    triple (p : ℤ) p x u v ∈ (atPrime hp q).val ↔
      q = 0 ∨ (v : ZMod p) = q * (u : ZMod p) := by
  let e := Int.quotientSpanNatEquivZMod p
  have hm (x : ℤ) : e (reduce (p : ℤ) x) = (x : ZMod p) := by
    have hx : reduce (p : ℤ) x = (x : residue (p : ℤ)) := by
      simpa only [Int.cast_id] using map_intCast (reduce (p : ℤ)) x
    rw [hx,map_intCast]
  change triple _ _ _ _ _ ∈ (nestedEquiv (maximal_prime hp) (sep_prime hp)
    (dvd_refl _) (e.symm q)).val ↔ _
  rw [nested_triple]
  have h (s t : residue (p : ℤ)) : s=t ↔ e s=e t := e.injective.eq_iff.symm
  rw [h (e.symm q) 0,h (reduce _ v),map_zero,map_mul,e.apply_symm_apply,hm,hm]

theorem atPrime_transfer (hp : p.Prime) (q : ZMod p) :
    triple (p : ℤ) p 0 1 0 ∈ (atPrime hp q).val ↔ q = 0 := by
  rw [atPrime_test,Int.cast_zero,Int.cast_one,mul_one,eq_comm (a := (0 : ZMod p)),or_self]

end
end HTGeometry.ConstraintRelativity.ThreeBranches
