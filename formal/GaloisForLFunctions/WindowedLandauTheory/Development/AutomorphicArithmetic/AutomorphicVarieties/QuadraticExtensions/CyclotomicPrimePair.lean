import Mathlib.Data.Nat.Prime.Defs

/-! The pair of auxiliary primes used in the dyadic cyclotomic base. -/

namespace UpperTheory.V.Two

def PrimePair (m q d : ℕ) : Prop :=
  q.Prime ∧ q % 8 = 3 ∧ d.Prime ∧ d % 16 = 7 ∧ (q * d).Coprime m

end UpperTheory.V.Two
