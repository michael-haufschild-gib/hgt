import GaloisForLFunctions.HTGeometry.Distinctions.ReflectionOfSteps

/-!
# A rule for composition read directly from recovery

Equal or jointly recovering inputs leave the second input
fixed. Otherwise the answer is the unique member completing
the two to a recovering triple with no recovering pair.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Elementary

open Loss Records

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C] {x y z : B}

variable {p q r s : Point B} {u v w : Step B} {S T : Set (Step B)}

theorem distinct_meet (n : u ≠ v) (k : ¬Adequate {u,v}) :
    ∃ p q r : Point B, ∃ (a : p ≠ q) (b : p ≠ r), q ≠ r ∧ u = merge a ∧ v = merge b := by
  have t : ∃ p ∈ endpoints u, p ∈ endpoints v := by_contra fun h =>
    k (pair_adequate.mpr (Set.disjoint_left.mpr fun p a b => h ⟨p,a,b⟩))
  obtain ⟨p,a,b⟩ := t
  obtain ⟨q,m,i⟩ := opposite (a := positions B u) (p := p) a
  obtain ⟨r,l,j⟩ := opposite (a := positions B v) (p := p) b
  change endpoints u = _ at i
  change endpoints v = _ at j
  refine ⟨p,q,r,m.symm,l.symm,fun e => n (determined ?_),
    determined (i.trans (merge_ends m.symm).symm),determined (j.trans (merge_ends l.symm).symm)⟩
  rw [i,j,e]

theorem reflects_corner (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) :
    reflect (merge a) (merge b) = merge c := by
  have t : action (merge a) r = r := stationary_point.mpr (corner b.symm c.symm a)
  apply determined
  rw [reflect,transported,merge_ends,Set.image_pair,action_left,t,merge_ends]

theorem share_end (t : p ∈ endpoints u) (l : p ∈ endpoints v) : ¬Adequate {u,v} :=
  fun h => Set.disjoint_left.mp (pair_adequate.mp h) t l

theorem must_meet (a : p ≠ q) (h : ¬Adequate {merge a,v}) :
    p ∈ endpoints v ∨ q ∈ endpoints v := by
  by_contra k
  apply h
  apply pair_adequate.mpr
  rw [merge_ends]
  apply Set.disjoint_left.mpr
  rintro x (rfl|rfl) t
  · exact k (.inl t)
  exact k (.inr t)

theorem closes (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) :
    w = merge c ↔ Adequate {merge a,merge b,w} ∧ ¬Adequate {merge a,w} ∧
      ¬Adequate {merge b,w} := by
  constructor
  · rintro rfl
    refine ⟨triangle_ok a b c,share_end (p := q) ?_ ?_,share_end (p := r) ?_ ?_⟩
    · rw [merge_ends]; exact .inr rfl
    · rw [merge_ends]; exact .inl rfl
    · rw [merge_ends]; exact .inr rfl
    rw [merge_ends]; exact .inr rfl
  rintro ⟨h,k,l⟩
  obtain ⟨u,t,m⟩ := h.covers p
  rcases t with rfl|rfl|rfl
  · rw [merge_ends] at m; exact (m (.inl rfl)).elim
  · rw [merge_ends] at m; exact (m (.inl rfl)).elim
  exact from_ends c ((must_meet a k).resolve_left m) ((must_meet b l).resolve_left m)

def Result (u v w : Step B) :=
  if u = v ∨ Adequate {u,v} then w = v
  else Adequate {u,v,w} ∧ ¬Adequate {u,w} ∧ ¬Adequate {v,w}

theorem result_iff : Result u v w ↔ w = reflect u v := by
  rw [Result]
  split
  next h => rw [fixed_iff.mpr h]
  next h =>
    obtain ⟨p,q,r,a,b,c,rfl,rfl⟩ :=
      distinct_meet (fun t => h (.inl t)) (fun t => h (.inr t))
    rw [reflects_corner a b c,closes a b c]

theorem unique_result (u v : Step B) : ∃! w : Step B, Result u v w :=
  ⟨_,result_iff.mpr rfl,fun _ => result_iff.mp⟩

theorem result_action :
    Result u v w ↔ ∀ x : B, w.val.turn x = u.val.turn (v.val.turn (u.val.turn x)) := by
  rw [result_iff]
  exact ⟨fun e x => by rw [e,conjugate],fun h =>
    Subtype.ext (turn_injective (funext fun x => (h x).trans (conjugate u v x).symm))⟩

#print axioms distinct_meet
#print axioms reflects_corner
#print axioms closes
#print axioms result_iff
#print axioms unique_result
#print axioms result_action

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
