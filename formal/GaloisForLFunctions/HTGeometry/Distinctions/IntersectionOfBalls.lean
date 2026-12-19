import GaloisForLFunctions.HTGeometry.Distinctions.ExtremesOfABall

/-!
# Intersecting any number of balls

Pairwise agreement outside the union of the two certified
radii is necessary and sufficient. The join of all lower
endpoints supplies a solution, even in the absence of atoms.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers.Simultaneous

variable {B : Type*} [CompleteBooleanAlgebra B] {u v w t : Loss B} {x y r s d : B}

theorem endpoints :
    least u r ≤ greatest v s ↔ excess u v ≤ u.must r ⊔ v.must s := by
  rw [le_greatest,directed,directed]
  refine forall_congr' fun x => ?_
  rw [least_report,sup_le_iff,and_iff_right (le_sup_of_le_left (v.above _)),
    ← with_alternative,sup_left_comm]

theorem across :
    least u r ≤ greatest v s ∧ least v s ≤ greatest u r ↔
      distance u v ≤ u.must r ⊔ v.must s := by
  rw [endpoints,endpoints,sup_comm (v.must s),distance,sup_le_iff]

theorem center (u : Loss B) (r : B) : distance u u ≤ r :=
  (zero.mpr rfl).le.trans bot_le

theorem recenter (h : distance u v ≤ r) :
    distance u w ≤ r ↔ distance v w ≤ r :=
  ⟨fun k => (triangle v u w).trans (sup_le ((symmetric _ _).le.trans h) k),
    fun k => (triangle u v w).trans (sup_le h k)⟩

theorem common_bound (a : distance u w ≤ r) (b : distance v w ≤ s) :
    distance u v ≤ u.must r ⊔ v.must s :=
  across.mp ⟨(ball.mp a).1.trans (ball.mp b).2,(ball.mp b).1.trans (ball.mp a).2⟩

variable {I : Type*} {f : I → Loss B} {g : I → B}

theorem intersection :
    (∃ w, ∀ i, distance (f i) w ≤ g i) ↔
      ∀ i j, distance (f i) (f j) ≤ (f i).must (g i) ⊔ (f j).must (g j) := by
  refine ⟨fun ⟨_,h⟩ i j => common_bound (h i) (h j),fun d => ?_⟩
  obtain ⟨w,⟨h,_⟩,_⟩ := Answers.complete_join (Set.range fun i => least (f i) (g i))
  refine ⟨w,fun i => ball.mpr ⟨h.1 (Set.mem_range_self i), h.2 ?_⟩⟩
  rintro _ ⟨j,rfl⟩
  exact (across.mpr (d j i)).1

theorem pairwise :
    (∃ w, ∀ i, distance (f i) w ≤ g i) ↔
      ∀ i j, ∃ w, distance (f i) w ≤ g i ∧ distance (f j) w ≤ g j := by
  refine ⟨fun ⟨w,h⟩ i j => ⟨w,h i,h j⟩,fun k => intersection.mpr fun i j => ?_⟩
  obtain ⟨_,a,b⟩ := k i j
  exact common_bound a b

theorem intersection_ball (h : ∀ i, distance (f i) w ≤ g i) :
    (∀ i, distance (f i) u ≤ g i) ↔ distance w u ≤ ⨅ i, g i := by
  rw [le_iInf_iff]
  exact forall_congr' fun i => recenter (h i)

theorem two :
    (∃ w, distance u w ≤ r ∧ distance v w ≤ s) ↔
      distance u v ≤ u.must r ⊔ v.must s := by
  refine ⟨fun ⟨_,a,b⟩ => common_bound a b, fun k => ?_⟩
  obtain ⟨w,⟨h,_⟩,_⟩ := Answers.complete_join {least u r,least v s}
  obtain ⟨p,q⟩ := across.mpr k
  have a := ball.mp (center u r)
  have b := ball.mp (center v s)
  refine ⟨w,ball.mpr ⟨h.1 (by simp), h.2 ?_⟩,ball.mpr ⟨h.1 (by simp), h.2 ?_⟩⟩
  · rintro _ (rfl|l)
    · exact a.1.trans a.2
    exact (Set.mem_singleton_iff.mp l).le.trans q
  rintro _ (rfl|l)
  · exact p
  exact (Set.mem_singleton_iff.mp l).le.trans (b.1.trans b.2)

#print axioms endpoints
#print axioms across
#print axioms recenter
#print axioms common_bound
#print axioms intersection
#print axioms pairwise
#print axioms intersection_ball
#print axioms two

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
