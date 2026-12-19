import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.Grid

/-!
# A label occurring once in a moment coefficient

A positive coefficient is a total histogram with at least one
balanced split at equal energy. If one label occurs once, its energy
is an integer affine combination of the other energies. The histogram
bounds every coefficient of this combination and hence its radius
about any chosen reference level.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.Basis

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} {E F : X → ℝ}

/-- The total number of occurrences, and their total level. -/
def size (f : X → ℕ) := ∑ i, f i

def read (E : X → ℝ) (f : X → ℕ) := ∑ i, (f i:ℝ)*E i

def copies (x : X) (n : ℕ) := fun i => if i = x then n else 0

omit [DecidableEq X] in
theorem size_add (p q : X → ℕ) : size (p+q) = size p + size q := by
  simp only [size,Pi.add_apply,sum_add_distrib]

omit [DecidableEq X] in
theorem read_add (E : X → ℝ) (p q : X → ℕ) : read E (p+q) = read E p + read E q := by
  simp only [read,Pi.add_apply,Nat.cast_add,add_mul,sum_add_distrib]

theorem size_copies (x : X) (n : ℕ) : size (copies x n) = n := by simp [size,copies]

theorem read_copies (E : X → ℝ) (x : X) (n : ℕ) : read E (copies x n) = n*E x := by
  simp [read,copies,ite_mul]

/-- Equality of the polynomials transfers the existence of a split
of the very same histogram, though possibly with different signs. -/
private theorem split_exists (e : polynomial (levels E) m = polynomial (levels F) m)
    {u : Pair X} (v : ∑ i, (u.1+u.2) i = 2*m) (a : Accept (levels E) (delta u)) :
    ∃ w ∈ splits (u.1+u.2), Accept (levels F) (delta w) := by
  have c := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (u.1+u.2))) e
  rw [coefficient,coefficient,if_pos v,if_pos v] at c
  have pos : 0 < sheet (levels E) m (u.1+u.2) := by
    refine sum_pos' (fun w _ => ?_) ⟨u,mem_splits.mpr rfl,?_⟩
    · apply mul_nonneg (factor_pos _ _).le
      unfold indicator
      split
      · exact zero_le_one
      exact le_rfl
    rw [indicator,if_pos a,mul_one]
    exact factor_pos _ _
  rw [c] at pos
  by_contra n
  refine pos.ne' (sum_eq_zero fun w h => ?_)
  rw [indicator,if_neg (fun p => n ⟨w,h,p⟩),mul_zero]

/-- The target x has coefficient one when the equation is solved
for its energy. All other coefficients stay within the recorded counts. -/
theorem affine_hit (e : polynomial (levels E) m = polynomial (levels F) m)
    {x : X} (p q : X → ℕ) (h : size p+1 = m) (k : size q = m)
    (a : E x + read E p = read E q) (z : (p+q) x = 0) :
    ∃ u : X → ℤ, ∑ i, u i = 1 ∧ F x = ∑ i, (u i:ℝ)*F i ∧
      ∀ i, (u i).natAbs ≤ (p+q) i := by
  let v : Pair X := (copies x 1+p,q)
  have l : size v.1 = m := by
    change size (copies x 1+p) = m
    rw [size_add,size_copies,add_comm,h]
  have b : Accept (levels E) (delta v) := by
    constructor
    · simp only [delta,sum_sub_distrib,← Nat.cast_sum]
      change (size v.1:ℤ) - size v.2 = 0
      rw [l,show size v.2 = m from k,sub_self]
    rw [level_sum]
    simp only [delta,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib]
    change read E (copies x 1+p) - read E q = 0
    rw [read_add,read_copies,Nat.cast_one,one_mul,a,sub_self]
  obtain ⟨w,t,r⟩ := split_exists e (total (mem_pairs.mpr ⟨l,k⟩)) b
  have nx : (v.1+v.2) x = 1 := by
    simp only [v,copies,Pi.add_apply,ite_true,add_assoc]
    simpa only [Pi.add_apply] using congrArg (1+·) z
  have s : delta w x = 1 ∨ delta w x = -1 := by
    rw [← mem_splits.mp t,Pi.add_apply] at nx
    unfold delta
    omega
  let u := fun i => (if i = x then (1:ℤ) else 0) - delta w x * delta w i
  have ux : u x = 0 := by rcases s with f|f <;> simp [u,f]
  refine ⟨u,?_,?_,fun i => ?_⟩
  · simp only [u,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,r.1,
      mul_zero,sub_zero]
  · have d : ∑ i, (delta w i:ℝ) * F i = 0 := r.2
    simp only [u,Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,d,
      mul_zero,sub_zero]
    simp [ite_mul]
  by_cases f : i = x
  · simp [f,ux]
  have g := delta_le t i
  simp only [v,copies,Pi.add_apply,if_neg f,zero_add] at g
  rcases s with h|h <;> simpa [u,f,h] using g

/-- Absolute value of an integral real number, in natural units. -/
theorem cast_magnitude (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

/-- If the other levels are integers, so is the target. The same
coefficient bounds its distance from any reference c. -/
theorem interval_hit (e : polynomial (levels E) m = polynomial (levels F) m)
    {x : X} (p q : X → ℕ) (h : size p+1 = m) (k : size q = m)
    (a : E x + read E p = read E q) (z : (p+q) x = 0)
    (d : ∀ i, (p+q) i ≠ 0 → ∃ n : ℤ, F i = n) :
    (∃ n : ℤ, F x = n) ∧
      ∀ c : ℝ, |F x-c| ≤ read (fun i => |F i-c|) (p+q) := by
  obtain ⟨u,hg,f,b⟩ := affine_hit e p q h k a z
  constructor
  · have t (i) : ∃ n : ℤ, (u i:ℝ)*F i = n := by
      by_cases l : (p+q) i = 0
      · have q0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ((b i).trans_eq l))
        exact ⟨0,by simp [q0]⟩
      obtain ⟨n,r⟩ := d i l
      exact ⟨u i*n,by rw [r,Int.cast_mul]⟩
    choose n r using t
    exact ⟨∑ i, n i,by rw [f,Int.cast_sum]; exact sum_congr rfl fun i _ => r i⟩
  intro c
  have l : F x-c = ∑ i, (u i:ℝ)*(F i-c) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,← Int.cast_sum,hg,Int.cast_one,one_mul,f]
  rw [l]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,← cast_magnitude]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (b i)) (abs_nonneg _)

#print axioms affine_hit
#print axioms interval_hit

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.Basis
