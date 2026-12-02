import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly.Comparison

/-! # Multiplicativity of the measured survival probability -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly

open Finset ModeCapacities

private theorem order_cases {x y a : ℝ} {c : Prop} (cop : c → x=y) (line : a=1 → x=y)
    (below : ¬c → a<1 → x<y) (above : ¬c → 1<a → y<x) :
    (x=y ↔ a=1 ∨ c) ∧ (x<y ↔ a<1 ∧ ¬c) ∧ (y<x ↔ 1<a ∧ ¬c) := by
  by_cases hc : c
  · simp [hc,cop hc]
  rcases lt_trichotomy a 1 with h|h|h
  · have lt := below hc h
    simp [hc,h,h.ne,not_lt_of_ge h.le,lt,lt.ne,not_lt_of_ge lt.le]
  · simp [hc,h,line h]
  · have lt := above hc h
    simp [hc,h,h.ne',not_lt_of_ge h.le,lt,lt.ne',not_lt_of_ge lt.le]

theorem inverse_pos (a : ℝ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) :
    0 < inverseStay a u v n.val := by
  rw [inverse_product _ _ _ n n.val.primeFactors Subset.rfl]
  apply prod_pos
  intro p hp
  let q : Nat.Primes := ⟨p,Nat.prime_of_mem_primeFactors hp⟩
  exact row_pos a (div_pos (hu q) (hv q)) _

private theorem inverse_comparison (a : ℝ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (m n : ℕ+) :
    let I := inverseStay a u v
    let both := I (m*n).val
    let apart := I m.val * I n.val
    (both=apart ↔ a=1 ∨ m.val.Coprime n.val) ∧
      (both<apart ↔ a<1 ∧ ¬m.val.Coprime n.val) ∧ (apart<both ↔ 1<a ∧ ¬m.val.Coprime n.val) := by
  let S := m.val.primeFactors ∪ n.val.primeFactors
  let x (p : ℕ) := u p/v p
  let left (p : ℕ) := row a (x p) (m.val.factorization p) * row a (x p) (n.val.factorization p)
  let right (p : ℕ) := row a (x p) (m.val.factorization p+n.val.factorization p)
  have factors : (m*n).val.primeFactors=S := Nat.primeFactors_mul m.ne_zero n.ne_zero
  have positiveOdds (p : ℕ) (hp : p∈S) : 0 < x p := by
    let q : Nat.Primes := ⟨p,Nat.prime_of_mem_primeFactors (factors.symm ▸ hp)⟩
    exact div_pos (hu q) (hv q)
  have product : inverseStay a u v (m*n).val = ∏ p ∈ S, right p := by
    rw [inverse_product a u v (m*n) S factors.le]
    apply prod_congr rfl
    intro p _
    simp only [right,x,PNat.mul_coe,Nat.factorization_mul m.ne_zero n.ne_zero,Finsupp.add_apply]
  have separateProduct : inverseStay a u v m.val * inverseStay a u v n.val = ∏ p ∈ S, left p := by
    rw [inverse_product a u v m S subset_union_left,inverse_product a u v n S subset_union_right,←prod_mul_distrib]
  have shared (notCop : ¬m.val.Coprime n.val) :
      ∃ p ∈ S, 0 < m.val.factorization p ∧ 0 < n.val.factorization p := by
    obtain ⟨p,hp,hm,hn⟩ := Nat.Prime.not_coprime_iff_dvd.mp notCop
    exact ⟨p,mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp,hm,m.ne_zero⟩),
      (hp.dvd_iff_one_le_factorization m.ne_zero).mp hm,(hp.dvd_iff_one_le_factorization n.ne_zero).mp hn⟩
  have smaller (h : a≤1) (p : ℕ) (hp : p∈S) : right p ≤ left p := row_sub h (positiveOdds p hp) _ _
  have larger (h : 1≤a) (p : ℕ) (hp : p∈S) : left p ≤ right p := row_super h (positiveOdds p hp) _ _
  dsimp only
  apply order_cases
  · intro cop
    exact (_root_.RHTower.Sieve.localEuler_isMultiplicative _).2 cop
  · intro eqn
    rw [product,separateProduct]
    exact prod_congr rfl fun p hp => le_antisymm (smaller eqn.le p hp) (larger eqn.ge p hp)
  · intro nc h
    rw [product,separateProduct]
    apply prod_lt_prod (fun p hp => row_pos a (positiveOdds p hp) _) (smaller h.le)
    obtain ⟨p,hp,hm,hn⟩ := shared nc
    exact ⟨p,hp,row_sub_strict h (positiveOdds p hp) hm hn⟩
  · intro nc h
    rw [product,separateProduct]
    apply prod_lt_prod (fun p hp => mul_pos (row_pos a (positiveOdds p hp) _) (row_pos a (positiveOdds p hp) _))
      (larger h.le)
    obtain ⟨p,hp,hm,hn⟩ := shared nc
    exact ⟨p,hp,row_super_strict h (positiveOdds p hp) hm hn⟩

/-- Sharing a prime is the only obstruction to independent survival off the critical line.
The direction of dependence is the same for every shared prime and all positive capacities. -/
theorem assembly (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (m n : ℕ+) :
    let both := stay s u v (m*n)
    let apart := stay s u v m * stay s u v n
    (both=apart ↔ s.re=1/2 ∨ m.val.Coprime n.val) ∧
      (both<apart ↔ 1/2<s.re ∧ ¬m.val.Coprime n.val) ∧
      (apart<both ↔ s.re<1/2 ∧ ¬m.val.Coprime n.val) := by
  let a := 2*s.re
  let I := inverseStay a u v
  let X := I (m*n).val
  let Y := I m.val * I n.val
  have hX : 0<X := inverse_pos a hu hv _
  have hY : 0<Y := mul_pos (inverse_pos a hu hv _) (inverse_pos a hu hv _)
  have apart : stay s u v m * stay s u v n = 1/Y := by
    rw [stay_reciprocal s hu hv,stay_reciprocal s hu hv,div_mul_div_comm,one_mul]
  dsimp only
  rw [apart,stay_reciprocal s hu hv]
  change (1/X=1/Y ↔ _) ∧ (1/X<1/Y ↔ _) ∧ (1/Y<1/X ↔ _)
  have O : (X=Y ↔ a=1 ∨ m.val.Coprime n.val) ∧
      (X<Y ↔ a<1 ∧ ¬m.val.Coprime n.val) ∧ (Y<X ↔ 1<a ∧ ¬m.val.Coprime n.val) :=
    inverse_comparison a hu hv m n
  have eqn : (1/X=1/Y ↔ X=Y) := by simp only [one_div,inv_inj]
  have lt {b c : ℝ} (hb : 0<b) (hc : 0<c) : 1/b<1/c ↔ c<b := by
    simpa only [one_mul] using (div_lt_div_iff₀ hb hc (a:=1) (c:=1))
  rw [eqn,lt hX hY,lt hY hX,O.1,O.2.2,O.2.1]
  have center : a=1 ↔ s.re=1/2 := by dsimp [a]; constructor <;> intro h <;> linarith only [h]
  have above : 1<a ↔ 1/2<s.re := by dsimp [a]; constructor <;> intro h <;> linarith only [h]
  have below : a<1 ↔ s.re<1/2 := by dsimp [a]; constructor <;> intro h <;> linarith only [h]
  simp only [center,above,below,iff_self,and_self]

#print axioms assembly

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly
