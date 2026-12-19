import GaloisForLFunctions.HTGeometry.UniformObservations.SignChange

/-!
# Which sign conventions change the product

The observable signs are the products around rectangles. All are
positive exactly when the signs split into independent row and column
signs. One corner with negative sign gives an associative alternative
indistinguishable on any two sites, in either choice of filter tests.
-/

open Matrix
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order.Sign

universe u
variable {X Y : Type u} (S : Set (X × Y))

def around (i k : X) (j l : Y) :=
  sign S (i,j) * sign S (k,j) * sign S (k,l) * sign S (i,l)

def Flat : Prop := ∀ i k j l, around S i k j l = 1

/-- A row sign and a column sign account for all flat choices. -/
theorem flat_iff (x : X) (y : Y) :
    Flat S ↔ ∃ (r : X → ℂ) (c : Y → ℂ),
      (∀ i, r i * r i = 1) ∧ (∀ j, c j * c j = 1) ∧ ∀ i j, sign S (i,j) = r i * c j := by
  constructor
  · intro h
    refine ⟨fun i => sign S (i,y),fun j => sign S (x,y) * sign S (x,j),fun i => cancel S _,?_,?_⟩
    · intro j
      rw [mul_mul_mul_comm,cancel,cancel,one_mul]
    intro i j
    have g := h i x y j
    rw [around] at g
    have w := congrArg (· * sign S (i,j)) g
    rw [mul_assoc _ (sign S (i,j)),cancel,mul_one,one_mul,mul_assoc] at w
    exact w.symm
  · rintro ⟨r,c,u,v,e⟩ i k j l
    rw [around,e,e,e,e]
    calc
      _ = (r i * r i) * (r k * r k) * (c j * c j) * (c l * c l) := by ac_rfl
      _ = 1 := by rw [u,u,v,v,one_mul,one_mul,one_mul]

variable [Fintype X] [Fintype Y]

theorem corner (i k : X) (j l : Y) :
    twisted S (site (i,j)) (site (k,j)) (site (k,l)) = around S i k j l • site (i,l) := by
  rw [on_sites,show triple (site (i,j)) (site (k,j)) (site (k,l)) = site (i,l)
    from fill _ _ _ _,unit,smul_smul]
  rfl

theorem identical : twisted S = triple ↔ Flat S := by
  constructor
  · intro e i k j l
    have u := corner S i k j l
    rw [e,show triple (site (i,j)) (site (k,j)) (site (k,l)) = site (i,l)
      from fill _ _ _ _] at u
    exact smul_left_injective ℂ (site_ne (i,l)) (u.symm.trans (one_smul ℂ _).symm)
  · intro h
    apply (superposes S).ext standard
    rintro ⟨i,j⟩ ⟨k,l⟩ ⟨x,y⟩
    by_cases p : j = l ∧ k = x
    · obtain ⟨rfl,rfl⟩ := p
      rw [corner,h,one_smul]
      exact (fill _ _ _ _).symm
    rw [on_sites]
    have z : triple (site (i,j)) (site (k,l)) (site (x,y)) = 0 := by
      change triple (atom i j) (atom k l) (atom x y) = 0
      rw [triple_atom,if_neg p]
    rw [z,zero,smul_zero]

/-- The unit coefficient on three distinct corners changes sign.
The reversed product on these ordered inputs would give zero. -/
theorem one_corner {i k : X} {j l : Y} (u : i ≠ k) (v : j ≠ l) :
    twisted ({(i,l)} : Set (X × Y)) ≠ triple ∧
      twisted ({(i,l)} : Set (X × Y)) ≠ rev triple := by
  have neg : around {(i,l)} i k j l = -1 := by
    simp [around,sign,Ne.symm u,v]
  constructor
  · intro e
    have h := (identical _).mp e i k j l
    rw [neg] at h
    norm_num at h
  · intro e
    have q := corner {(i,l)} i k j l
    rw [neg,neg_one_smul,e] at q
    change triple (atom k l) (atom k j) (atom i j) = -site (i,l) at q
    rw [triple_atom,if_neg (fun t => v t.1.symm)] at q
    exact site_ne _ (neg_eq_zero.mp q.symm)

theorem two_not_enough {i k : X} {j l : Y} (u : i ≠ k) (v : j ≠ l) :
    ∃ T : Law X Y, Superposes T ∧ Local T ∧
      (∀ A B C D F, T (T A B C) D F = T A B (T C D F) ∧
        T (T A B C) D F = T A (T D C B) F) ∧
      (∀ a b (r s : ℂ), let A := r • site a + s • site b; response T A = cube A) ∧
      T ≠ triple ∧ T ≠ rev triple ∧ ¬ Measured T := by
  obtain ⟨a,b⟩ := one_corner u v
  let S := ({(i,l)} : Set (X × Y))
  refine ⟨twisted S,superposes S,local_filters S,associative S,invisible S,a,b,fun h => ?_⟩
  exact ((from_exclusions _).mp ⟨superposes S,local_filters S,h⟩).elim a b

#print axioms flat_iff
#print axioms identical
#print axioms one_corner
#print axioms two_not_enough

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order.Sign
