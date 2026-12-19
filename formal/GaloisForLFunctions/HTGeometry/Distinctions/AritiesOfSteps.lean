import GaloisForLFunctions.HTGeometry.Distinctions.TriangleRecovery

/-!
# A family with no recovering pair

If no two members recover, all pairs of steps meet. Fix one
step. If the family recovers, there are steps missing each
of its ends. They must meet at a third point. Every member
then belongs to this very triangle.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Elementary

open Loss Records

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C] {x y z : B}

variable {p q r s : Point B} {u v w : Step B} {S T : Set (Step B)}

def HasPair (S : Set (Step B)) :=
  ∃ u ∈ S, ∃ v ∈ S, Disjoint (endpoints u) (endpoints v)

def IsTriangle (S : Set (Step B)) :=
  ∃ p q r : Point B, ∃ (a : p ≠ q) (b : p ≠ r) (c : q ≠ r), S = triangle a b c

theorem share (h : ¬HasPair S) (a : u ∈ S) (b : v ∈ S) :
    ∃ p ∈ endpoints u, p ∈ endpoints v := by
  by_contra t
  exact h ⟨u,a,v,b,Set.disjoint_left.mpr fun p l m => t ⟨p,l,m⟩⟩

theorem hits (h : ¬HasPair S) (n : p ≠ q) (a : merge n ∈ S) (b : v ∈ S) :
    p ∈ endpoints v ∨ q ∈ endpoints v := by
  obtain ⟨r,t,m⟩ := share h a b
  rw [merge_ends] at t
  rcases t with rfl|rfl
  · exact .inl m
  exact .inr m

theorem triangle_full (h : ¬HasPair S) (a : p ≠ q) (b : p ≠ r) (c : q ≠ r)
    (f : merge a ∈ S) (g : merge b ∈ S) (k : merge c ∈ S) : S = triangle a b c := by
  apply Set.Subset.antisymm
  · intro u t
    by_cases y : p ∈ endpoints u
    · rcases hits h c k t with z|z
      · exact .inl (from_ends a y z)
      exact .inr (.inl (from_ends b y z))
    exact .inr (.inr (from_ends c ((hits h a f t).resolve_left y)
      ((hits h b g t).resolve_left y)))
  rintro _ (rfl|rfl|rfl)
  · exact f
  · exact g
  exact k

theorem forced_triangle (t : S.Nonempty) (k : Adequate S) (h : ¬HasPair S) :
    IsTriangle S := by
  obtain ⟨u,f⟩ := t
  obtain ⟨p,q,a,rfl⟩ := presentation u
  obtain ⟨v,g,j⟩ := k.covers q
  obtain ⟨w,l,m⟩ := k.covers p
  obtain ⟨r,x,y⟩ := share h g l
  have b : p ≠ r := fun e => m (e.symm ▸ y)
  have c : q ≠ r := fun e => j (e.symm ▸ x)
  have i := from_ends b ((hits h a f g).resolve_right j) x
  have o := from_ends c ((hits h a f l).resolve_left m) y
  exact ⟨p,q,r,a,b,c,triangle_full h a b c f (i ▸ g) (o ▸ l)⟩

theorem IsTriangle.basis (h : IsTriangle S) : Basis S := by
  obtain ⟨_,_,_,a,b,c,rfl⟩ := h
  exact triangle_basis a b c

theorem HasPair.adequate (h : HasPair S) : Adequate S := by
  obtain ⟨u,k,v,l,a⟩ := h
  apply (pair_adequate.mpr a).mono
  rintro _ (rfl|rfl)
  · exact k
  exact l

theorem classification (t : S.Nonempty) :
    Adequate S ↔ HasPair S ∨ IsTriangle S :=
  ⟨fun k => (em (HasPair S)).imp_right (forced_triangle t k),
    fun h => h.elim HasPair.adequate (fun a => a.basis.1)⟩

theorem minimal_families (t : S.Nonempty) :
    Basis S ↔ (∃ u v : Step B, S = {u,v} ∧ Disjoint (endpoints u) (endpoints v)) ∨
      IsTriangle S := by
  constructor
  · intro k
    rcases (classification t).mp k.1 with ⟨u,a,v,b,d⟩|h
    · have y : ({u,v} : Set (Step B)) ⊆ S := by
        rintro _ (rfl|rfl)
        · exact a
        exact b
      exact .inl ⟨u,v,Set.Subset.antisymm (k.2 _ y (pair_adequate.mpr d)) y,d⟩
    exact .inr h
  rintro (⟨_,_,rfl,d⟩|h)
  · exact pair_basis.mpr d
  exact h.basis

theorem one_question (t : S.Nonempty) (k : ∀ u ∈ S, ¬u.val.Keeps x) :
    Adequate S ↔ HasPair S := by
  refine ⟨fun h => ?_,HasPair.adequate⟩
  by_contra a
  obtain ⟨_,_,_,b,c,d,rfl⟩ := forced_triangle t h a
  exact no_common_question b c d x k

#print axioms share
#print axioms triangle_full
#print axioms forced_triangle
#print axioms classification
#print axioms minimal_families
#print axioms one_question

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
