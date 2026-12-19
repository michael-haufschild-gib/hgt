import GaloisForLFunctions.HTGeometry.Distinctions.MarginalCoordinates

/-!
# Equality of actual observations on overlapping sets

A marginal observation remembers the total in every answer class
on the requested places. This agrees with testing just the
all-absent samples on the shattered subsets of those places.
A projection therefore computes agreement without choosing a
reference resolution of the unobserved places.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

def Agree (w v : Set I → R) (A : Set I) :=
  ∀ S, total w (block entry A S) = total v (block entry A S)

theorem total_sub (w v : Set I → R) (C : Set (Set I)) :
    total (w-v) C = total w C - total v C := by
  unfold total
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Pi.sub_apply]
  split
  · rfl
  exact (sub_self _).symm

theorem agree_iff : Agree w v A ↔ ¬ Detects entry (w-v) A :=
  ⟨fun k ⟨S,n⟩ => n (by rw [total_sub,k,sub_self]),fun k S =>
    by_contra fun u => k ⟨S,by rw [total_sub]; exact fun g => u (sub_eq_zero.mp g)⟩⟩

theorem agree_test (s : Supported C w) (t : Supported C v) :
    Agree w v A ↔ ∀ B ∈ shattered C, B ⊆ A → moment w B = moment v B := by
  rw [agree_iff,moment_test (s.sub t)]
  simp only [not_exists,not_and,ne_eq,moment_sub,not_not,sub_eq_zero]

theorem Agree.mono (k : Agree w v A) (l : B ⊆ A) : Agree w v B :=
  agree_iff.mpr fun p => agree_iff.mp k (p.mono l)

theorem Agree.refl (w : Set I → R) (A : Set I) : Agree w w A := fun _ => rfl

theorem Agree.symm (k : Agree w v A) : Agree v w A := fun S => (k S).symm

theorem Agree.trans {z : Set I → R} (k : Agree w v A) (l : Agree v z A) :
    Agree w z A := fun S => (k S).trans (l S)

theorem Agree.sample (k : Agree w v A) (l : B ⊆ A) : moment w B = moment v B :=
  k.mono l ∅

theorem agree_all : Agree w v Set.univ ↔ w = v :=
  agree_iff.trans (by rw [full_iff,not_not,sub_eq_zero])

omit [Fintype I] in
theorem all_supported (w : Set I → R) : Supported Set.univ w :=
  fun _ n => (n (Set.mem_univ _)).elim

theorem agree_complete :
    Agree w v A ↔ ∀ B ⊆ A, moment w B = moment v B :=
  ⟨fun k _ l => k.sample l,fun t =>
    (agree_test (all_supported w) (all_supported v)).mpr fun _ _ b => t _ b⟩

def pointMass (S : Set I) (r : R) (T : Set I) := if S = T then r else 0

omit [Fintype I] in
theorem point_supported (s : S ∈ C) (r : R) : Supported C (pointMass S r) :=
  fun T n => if_neg (fun e : S = T => n (e ▸ s))

theorem point_total (S : Set I) (r : R) (C : Set (Set I)) :
    total (pointMass S r) C = if S ∈ C then r else 0 := by
  unfold total pointMass
  rw [Finset.sum_eq_single S]
  · simp only [if_true]
  · intro T _ n
    simp only [if_neg (Ne.symm n),ite_self]
  exact fun n => (n (Finset.mem_univ _)).elim

theorem point_agree (r : R) (k : T ∈ block entry A S) :
    Agree (pointMass S r) (pointMass T r) A := by
  intro U
  have t : S ∈ block entry A U ↔ T ∈ block entry A U :=
    readable_block Set.Subset.rfl entry U _ _ k
  simp only [point_total,t]

#print axioms agree_iff
#print axioms agree_test
#print axioms Agree.mono
#print axioms Agree.sample
#print axioms agree_all
#print axioms agree_complete
#print axioms point_total
#print axioms point_agree

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
