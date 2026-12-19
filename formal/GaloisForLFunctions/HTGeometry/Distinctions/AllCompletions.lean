import GaloisForLFunctions.HTGeometry.Distinctions.SharedPopulation

/-!
# Every completion of a consistent marginal record

Under free prescription the parameters for simultaneous completion
are exactly the unseen shattered sets. For arbitrary record families
the same measurements give an injection, and one extra compatibility
test on the parameters is required.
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

variable {z : Set I → Set I → R}

def unseen (C H : Set (Set I)) := shattered C \ observed H

def prescribeRest (C H : Set (Set I)) (z : Set I → Set I → R)
    (r : unseen C H → R) (D : Set I) :=
  if p : D ∈ unseen C H then r ⟨D,p⟩ else value H z D

def readingsOf (j : {w // Joint C H z w}) (d : unseen C H) :=
  moment j.val d.val

theorem joint_moments (k : Compatible C H z) (j : {w // Joint C H z w})
    (d : D ∈ shattered C) :
    moment j.val D = prescribeRest C H z (readingsOf j) D := by
  unfold prescribeRest
  split
  · rfl
  next n =>
    exact (joint_iff k j.property.1).mp j.property _ d
      (by_contra fun t => n ⟨d,t⟩)

theorem readings_injective (k : Compatible C H z) :
    Function.Injective (readingsOf (C := C) (H := H) (z := z)) := by
  intro i j e
  apply Subtype.ext
  refine moment_ext i.property.1 j.property.1 fun D d => ?_
  rw [joint_moments k i d,joint_moments k j d,e]

theorem fits (k : Compatible C H z) (t : Supported C w)
    (r : unseen C H → R) (g : ∀ D ∈ shattered C, moment w D = prescribeRest C H z r D) :
    Joint C H z w := by
  refine (joint_iff k t).mpr fun D d o => ?_
  rw [g _ d,prescribeRest,dif_neg (show D ∉ unseen C H from fun a => a.2 o)]

def completions (h : Independent C) (k : Compatible C H z) :
    {w // Joint C H z w} ≃ (unseen C H → R) :=
  Equiv.ofBijective readingsOf ⟨readings_injective k,by
    intro r
    have t := reconstructs h (prescribeRest C H z r)
    refine ⟨⟨_,fits k t.1 _ t.2⟩,funext fun D => ?_⟩
    change moment (reconstruct h _) _ = _
    rw [t.2 _ D.property.1,prescribeRest,dif_pos D.property]⟩

theorem unique_joint [Nontrivial R] (h : Independent C) (k : Compatible C H z) :
    (∃! w, Joint C H z w) ↔ shattered C ⊆ observed H := by
  let e := completions h k
  constructor
  · rintro ⟨w,_,g⟩ D d
    by_contra n
    obtain ⟨r,t⟩ := exists_ne (0 : R)
    have eq (x y : {w // Joint C H z w}) : x = y :=
      Subtype.ext ((g _ x.property).trans (g _ y.property).symm)
    have p : (fun _ : unseen C H => r) = fun _ => (0 : R) := e.symm.injective (eq _ _)
    exact t (congrFun p ⟨D,d,n⟩)
  intro s
  let x := e.symm 0
  refine ⟨_,x.property,fun y j => congrArg Subtype.val (e.injective ?_ : (⟨y,j⟩ : {w // Joint C H z w}) = x)⟩
  exact funext fun D => (D.property.2 (s D.property.1)).elim

/-- Arbitrary data reduce to constraints on an unconstrained population
on the full cube, with previously unmeasured coordinates free. -/
theorem joint_parameters (k : Compatible C H z) :
    (∃ w, Joint C H z w) ↔ ∃ g : Set I → R,
      (∀ D ∈ shattered C, D ∈ observed H → g D = value H z D) ∧
      Supported C (reconstruct all_independent g) := by
  constructor
  · rintro ⟨w,j⟩
    refine ⟨moment w,(joint_iff k j.1).mp j,?_⟩
    rw [reconstructed _ (all_supported w)]
    exact j.1
  rintro ⟨g,t,u⟩
  exact ⟨_,(joint_iff k u).mpr fun D d p =>
    ((reconstructs all_independent g).2 D (all_shattered D)).trans (t D d p)⟩

#print axioms joint_moments
#print axioms readings_injective
#print axioms fits
#print axioms completions
#print axioms unique_joint
#print axioms joint_parameters

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
