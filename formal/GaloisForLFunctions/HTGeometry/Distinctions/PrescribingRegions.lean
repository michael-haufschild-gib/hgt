import GaloisForLFunctions.HTGeometry.Distinctions.PairwisePrescriptions

/-!
# Observations specified on separate regions

Prescribing a loss on a region it retains is a ball
constraint. Disjoint regions always give consistent data,
as do identical centres.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

universe v

variable {B : Type v} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

variable {I : Type v} {p q : I → B} {d : B} {U V : Set B}

def On (u v : Loss B) (r : B) :=
  ∀ x, u.may x ⊓ r = v.may x ⊓ r

theorem on_of_ball (k : distance (lift u) (lift v) ≤ principal rᶜ) : On u v r := by
  intro x
  have e := agree.mp k (principal x)
  rw [principal_not,compl_compl,restricts u x,restricts v x,← prime_inf,← prime_inf,
    principal_equal] at e
  exact e

theorem separated (p : u.Keeps x) (q : v.Keeps y) (t : u = v ∨ Disjoint x y) :
    distance (lift u) (lift v) ≤
      (lift u).must (principal xᶜ) ⊔ (lift v).must (principal yᶜ) := by
  rcases t with rfl|t
  · exact center _ _
  rw [(restricts u).lower,(restricts v).lower,p.neg.lower,q.neg.lower,← prime_sup,
    ← compl_inf,t.eq_bot,compl_bot,prime_top]
  exact le_top

theorem PrincipalHelly.patch (h : PrincipalHelly B) (f : I → Loss B) (p : I → B)
    (k : ∀ i, (f i).Keeps (p i))
    (l : ∀ i j, f i = f j ∨ Disjoint (p i) (p j)) :
    ∃ u : Loss B, ∀ i, On (f i) u (p i) := by
  let g (i : I) := (p i)ᶜ
  have t : Consistent f (principal ∘ g) := fun i j => separated (k i) (k j) (l i j)
  obtain ⟨u,m⟩ := h I f g (t.paired (fun _ => ⟨_,rfl⟩))
  exact ⟨u,fun i => on_of_ball (m i)⟩

#print axioms on_of_ball
#print axioms separated
#print axioms PrincipalHelly.patch

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
