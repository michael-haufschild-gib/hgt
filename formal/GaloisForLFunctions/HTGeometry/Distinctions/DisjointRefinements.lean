import GaloisForLFunctions.HTGeometry.Distinctions.FiniteAndCompleteGluing

/-!
# Refining a family by disjoint movements

If an item is fixed by every chosen submovement and displaced
by one of the original motions, its uncertainty gives a new
nonzero movement disjoint from all previous choices.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Incidence

variable {g : Equiv.Perm (Item B)} {l : B ≃o B} {t : Item B ≃ family B}

variable {f₁ f₂ : B ≃o B} {t' : Item B ≃ family B}

namespace Unions

variable {f : B → B}

def piece (u : Loss B) (x : B) :=
  ((whole u).restrict (u.keeps_doubt x)).induced

theorem piece_le (u : Loss B) (x : B) : piece u x ≤ u :=
  ((whole u).restrict (u.keeps_doubt x)).le

theorem piece_doubt (u : Loss B) (x y : B) :
    (piece u x).doubt y = u.doubt y ⊓ u.doubt x :=
  congrFun ((whole u).restrict (u.keeps_doubt x)).realized y

theorem piece_reports (u : Loss B) (x : B) : (piece u x).may x = u.may x := by
  rw [range,piece_doubt,inf_idem,← range]

theorem piece_nonzero (n : ¬u.Keeps x) : piece u x ≠ ⊥ := by
  intro e
  exact n ((piece_reports u x).symm.trans ((exact_iff.mp e x).eq))

theorem Cross.lower (k : Cross u v) (a : w ≤ v) : Cross u w :=
  fun x y d => (inf_le_inf_left _ (order.mp a _)).trans (k x y d)

theorem separate_piece (a : u.Binary) (b : v.Binary) (k : Cross u v)
    (t : v.Keeps x) : (piece u x).Apart v := by
  have l := k.permutes.least.mp (show k.permutes.joint ≤ k.permutes.joint from le_rfl)
  have g : v.doubt x = ⊥ := by rw [doubt,t.eq,t.neg.eq,inf_compl_eq_bot]
  have s := (k.binary a b).sectionOf l.2
  apply Apart.symm
  intro y z
  apply disjoint_iff_inf_le.mpr
  have m : (piece u x).doubt z ≤ k.permutes.joint.doubt x :=
    (piece_doubt u x z).le.trans (inf_le_right.trans (doubt_mono l.1 x))
  exact (inf_le_inf_left _ m).trans ((s.2.2 y x).trans g.le)

def Refines (T S : Set (Loss B)) :=
  T.Pairwise Apart ∧ ∀ v ∈ T, ∃ u ∈ S, v ≤ u

theorem Refines.below (p : Refines T S) : upperBounds S ⊆ upperBounds T := by
  intro w k v t
  obtain ⟨u,m,l⟩ := p.2 v t
  exact l.trans (k m)

theorem Refines.insert (p : Refines T S) (m : Coherent S) (k : u ∈ S)
    (t : ∀ v ∈ T, v.Keeps x) : Refines (insert (piece u x) T) S := by
  refine ⟨Set.pairwise_insert.mpr ⟨p.1,?_⟩,?_⟩
  · intro v h _
    obtain ⟨w,b,g⟩ := p.2 _ h
    have d := separate_piece (m.binary k) ((m.binary b).down g)
      (Cross.lower (m u k w b) g) (t _ h)
    exact ⟨d,d.symm⟩
  rintro v (rfl|g)
  · exact ⟨u,k,piece_le u x⟩
  exact p.2 _ g

#print axioms piece_reports
#print axioms piece_nonzero
#print axioms separate_piece
#print axioms Refines.below
#print axioms Refines.insert

end Unions

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
