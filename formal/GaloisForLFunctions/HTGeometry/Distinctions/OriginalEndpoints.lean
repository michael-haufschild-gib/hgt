import GaloisForLFunctions.HTGeometry.Distinctions.MovingInABall

/-!
# When the two completed endpoints are original

The top endpoint descends only if the effective region
it erases was already expressible. Given one original
solution this is sufficient for both endpoints to descend.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

variable {B : Type*} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

def solutions (a : Loss (DedekindCut B)) (R : DedekindCut B) : Set (Loss B) :=
  {u | distance a (lift u) ≤ R}

theorem inside_iff :
    u ∈ solutions a R ↔ least a R ≤ lift u ∧ lift u ≤ greatest a R :=
  ball (u := a) (v := lift u) (r := R)

theorem returns_lift (u : Loss B) : Returns (lift u) := fun _ => ⟨_,restricts u _⟩

theorem original_ends (k : Realized ((lift u).must R)) :
    Returns (least (lift u) R) ∧ Returns (greatest (lift u) R) := by
  have l : Returns (least (lift u) R) := by
    intro x
    rw [least_report]
    exact original_sup ⟨_,rfl⟩ (original_inf (returns_lift _ x) k.neg)
  refine ⟨l,?_⟩
  intro x
  rw [greatest_report]
  apply original_sup (l x)
  obtain ⟨y,m⟩ := k
  rw [m,← lift_forget]
  exact returns_lift _ x

theorem top_region (k : Returns (greatest a R)) : Realized (a.must R) := by
  by_cases t : a.must R = ⊥
  · exact ⟨⊥,t.trans prime_zero.symm⟩
  obtain ⟨x,n,l⟩ := contains t
  have e := k x
  have q := full_fiber (mt zero_iff.mp n) l
  rw [greatest_report,(least_exact _ _ _ l).eq,q,sup_eq_right.mpr l] at e
  exact e

theorem top_condition :
    Returns (greatest a R) ↔ (solutions a R).Nonempty ∧ Realized (a.must R) := by
  constructor
  · intro h
    obtain ⟨u,m,_⟩ := descends.mp h
    exact ⟨⟨u,(show distance a (lift u) ≤ R by
      rw [← restricts_iff.mp m]; exact greatest_inside _ _)⟩,top_region h⟩
  rintro ⟨⟨u,k⟩,l⟩
  have h : distance a (lift u) ≤ R := k
  rw [common_greatest h]
  exact (original_ends ((inner h) ▸ l)).2

theorem both_ends (k : Returns (greatest a R)) : Returns (least a R) := by
  obtain ⟨⟨u,h⟩,l⟩ := top_condition.mp k
  change distance a (lift u) ≤ R at h
  rw [common_least h]
  exact (original_ends ((inner h) ▸ l)).1

theorem real_radius (k : Realized (a.must R)) :
    (solutions a R).Nonempty ↔ Returns (least a R) := by
  refine ⟨fun h => both_ends (top_condition.mpr ⟨h,k⟩),fun l => ?_⟩
  obtain ⟨u,t,_⟩ := descends.mp l
  refine ⟨u,?_⟩
  change distance a (lift u) ≤ R
  rw [← restricts_iff.mp t]
  exact least_inside _ _

#print axioms inside_iff
#print axioms original_ends
#print axioms top_region
#print axioms top_condition
#print axioms both_ends
#print axioms real_radius

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
