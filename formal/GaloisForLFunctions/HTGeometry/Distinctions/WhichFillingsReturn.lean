import GaloisForLFunctions.HTGeometry.Distinctions.AllMembersOfABall

/-!
# All solutions in the original statement language

Only the observation on the free region can vary. For each
old input, the union of its compulsory and variable answers
must be expressible. The least and greatest solutions have
separate existence tests.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

variable {B : Type*} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

def Fits (a : Loss (DedekindCut B)) (R : DedekindCut B)
    (p : Below (forget (a.must R))) :=
  ∀ x : B, Realized ((a.may (principal x) ⊓ (a.must R)ᶜ) ⊔ p.val.may (principal x))

theorem fits {p : Below (forget (a.must R))} :
    Fits a R p ↔ Returns (fill a R p) := by
  unfold Fits Returns
  simp only [fill_report]

theorem possible : (solutions a R).Nonempty ↔ ∃ p, Fits a R p := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨p,e⟩ := fill_onto (show distance a (lift u) ≤ R from h)
    exact ⟨p,fits.mpr (e.symm ▸ returns_lift u)⟩
  rintro ⟨p,k⟩
  obtain ⟨u,h,_⟩ := descends.mp (fits.mp k)
  refine ⟨u,?_⟩
  change distance a (lift u) ≤ R
  rw [← restricts_iff.mp h]
  exact filled _ _ _

theorem first_solution :
    (∃ u, IsLeast (solutions a R) u) ↔ Returns (least a R) := by
  constructor
  · rintro ⟨u,h⟩
    rw [← lowest (minimal_solution.mpr h)]
    exact returns_lift u
  intro k
  obtain ⟨u,m,_⟩ := descends.mp k
  have e := restricts_iff.mp m
  refine ⟨u, (show distance a (lift u) ≤ R by rw [← e]; exact least_inside _ _),
    fun v l => lift_order.mp ?_⟩
  rw [← e]
  exact (inside_iff.mp l).1

theorem last_solution :
    (∃ u, IsGreatest (solutions a R) u) ↔
      (solutions a R).Nonempty ∧ Realized (a.must R) := by
  rw [← top_condition]
  constructor
  · rintro ⟨u,h⟩
    rw [← highest (maximal_solution.mpr h)]
    exact returns_lift u
  intro k
  obtain ⟨u,m,_⟩ := descends.mp k
  have e := restricts_iff.mp m
  refine ⟨u, (show distance a (lift u) ≤ R by rw [← e]; exact greatest_inside _ _),
    fun v l => lift_order.mp ?_⟩
  rw [← e]
  exact (inside_iff.mp l).2

variable {I : Type*} {f : I → Loss (DedekindCut B)} {g : I → DedekindCut B}

theorem original_intersection :
    (∃ u, ∀ i, u ∈ solutions (f i) (g i)) ↔
    (∀ i j, distance (f i) (f j) ≤ (f i).must (g i) ⊔ (f j).must (g j)) ∧
    ∀ a, (∀ i, distance (f i) a ≤ g i) → ∃ p, Fits a (⨅ i, g i) p := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨intersection.mp ⟨lift u,h⟩,fun a k => possible.mp
      ⟨u,(intersection_ball k).mp h⟩⟩
  rintro ⟨m,n⟩
  obtain ⟨a,k⟩ := intersection.mpr m
  obtain ⟨u,h⟩ := possible.mpr (n a k)
  exact ⟨u,(intersection_ball k).mpr h⟩

#print axioms fits
#print axioms possible
#print axioms first_solution
#print axioms last_solution
#print axioms original_intersection

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
