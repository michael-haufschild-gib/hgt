import GaloisForLFunctions.HTGeometry.Distinctions.OneRecord

/-!
# The integer matrix of an arbitrary observation family

Columns are allowed records at observations. Each row compares
the totals on one common answer class. The nullspace is precisely
the set of consistent reports, for arbitrary abelian coefficients.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

open Balance

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable {z : Set I → Set I → R} {x : H × C → R}

def table (C H : Set (Set I)) (z : Set I → Set I → R) (p : H × C) := z p.1.val p.2.val

def recordsOf (x : H × C → R) (A : Set I) :=
  if a : A ∈ H then expand (fun T : C => x (⟨A,a⟩,T)) else 0

omit [Fintype I] in
theorem records_supported (x : H × C → R) (a : A ∈ H) : Supported C (recordsOf x A) := by
  rw [recordsOf,dif_pos a]
  exact expand_supported _

omit [Fintype I] in
theorem read_table (x : H × C → R) : table C H (recordsOf x) = x := by
  funext p
  simp only [table,recordsOf,dif_pos p.1.property,expand_apply]

def countRow (C : Set (Set I)) (A : H) (U : Set (Set I)) (p : H × C) : ℤ :=
  if A = p.1 ∧ p.2.val ∈ U then 1 else 0

def equations (C H : Set (Set I)) (t : H × H × Set I) (p : H × C) :=
  let U := block entry (t.1.val ∩ t.2.1.val) t.2.2
  countRow C t.1 U p - countRow C t.2.1 U p

theorem total_supported (s : Supported C w) (U : Set (Set I)) :
    total w U = ∑ T : C, if T.val ∈ U then w T.val else 0 := by
  rw [← Finset.sum_subtype (p := fun T => T ∈ C) C.toFinset
    (fun _ => Set.mem_toFinset) (fun T => if T ∈ U then w T else 0)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro T _ n
  simp only [s T (fun t => n (Set.mem_toFinset.mpr t)),ite_self]

theorem test_count (s : ∀ A ∈ H, Supported C (z A)) (A : H) (U : Set (Set I)) :
    Balance.test (countRow C A U) (table C H z) = total (z A.val) U := by
  rw [total_supported (s _ A.property),Balance.test,Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem A (Finset.mem_univ _)]
  · refine Finset.sum_congr rfl fun T _ => ?_
    simp only [countRow,table,true_and]
    split
    · rw [one_smul]
    rw [zero_smul]
  intro B _ n
  apply Finset.sum_eq_zero
  intro T _
  rw [countRow,if_neg (fun h => n h.1.symm),zero_smul]

theorem overlap (s : ∀ A ∈ H, Supported C (z A)) (A B : H) (S : Set I) :
    Balance.test (equations C H (A,B,S)) (table C H z) =
      total (z A.val) (block entry (A.val ∩ B.val) S) -
      total (z B.val) (block entry (A.val ∩ B.val) S) := by
  rw [← test_count s A,← test_count s B]
  unfold Balance.test
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => sub_smul _ _ _

theorem consistent (s : ∀ A ∈ H, Supported C (z A)) :
    Compatible C H z ↔ Balanced (equations C H) (table C H z) := by
  constructor
  · rintro k ⟨A,B,S⟩
    rw [overlap s,k.2 _ A.property _ B.property,sub_self]
  intro h
  refine ⟨s,fun A a B b S => sub_eq_zero.mp ?_⟩
  exact (overlap s ⟨A,a⟩ ⟨B,b⟩ S).symm.trans (h _)

def expose (p : H × C) : Set I × Set I := (p.1.val,p.2.val)

omit [Fintype I] in
theorem table_used (s : ∀ A ∈ H, Supported C (z A)) :
    expose '' used (table C H z) = footprint H z := by
  ext p
  constructor
  · rintro ⟨q,n,rfl⟩
    exact ⟨q.1.property,n⟩
  rintro ⟨a,n⟩
  have t : p.2 ∈ C := by_contra fun v => n (s _ a _ v)
  exact ⟨(⟨_,a⟩,⟨_,t⟩),n,rfl⟩

#print axioms total_supported
#print axioms test_count
#print axioms overlap
#print axioms consistent
#print axioms table_used

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
