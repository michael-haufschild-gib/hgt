import GaloisForLFunctions.HTGeometry.Distinctions.AGroupOfAtMostFive

/-!
# Inversion survives all tests in the exceptional groups

When the five powers cover the group every two elements
commute. Any subset or its complement has at most two
elements. On such a subset, inversion has the same inverse
image as a translation.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {S : Set X} {z : X}

namespace Views

namespace Regular

variable {G : Type*} [Group G] {a b c d : G} {φ ψ : G → G} {A : Set G}

theorem Five.abelian (h : Five a) (x y : G) : Commute x y := by
  have c : Commute x a := by
    rcases h x with t|t|t|t|t <;> rw [t]
    · exact Commute.one_left _
    · exact (Commute.refl a).inv_left
    · exact (Commute.refl a).mul_left (Commute.refl a)
    exact ((Commute.refl a).inv_left).mul_left (Commute.refl a).inv_left
  rcases h y with t|t|t|t|t <;> rw [t]
  · exact Commute.one_right _
  · exact c
  · exact c.inv_right
  · exact c.mul_right c
  exact c.inv_right.mul_right c.inv_right

theorem Five.small (h : Five a) : Finite G ∧ Nat.card G ≤ 5 := by
  have e : (Set.univ : Set G) = {1,a,a⁻¹,a * a,a⁻¹ * a⁻¹} :=
    Set.ext fun y => iff_of_true (Set.mem_univ _) (h y)
  have t : (Set.univ : Set G).Finite := by
    rw [e]
    exact ((((Set.finite_singleton _).insert _).insert _).insert _).insert _
  refine ⟨Set.finite_univ_iff.mp t,?_⟩
  rw [← Set.ncard_univ,e]
  have q : ∀ x : G, ∀ A : Set G, ∀ n : ℕ, A.ncard ≤ n → (insert x A).ncard ≤ n + 1 :=
    fun x A n k => (Set.ncard_insert_le x A).trans (Nat.add_le_add_right k _)
  exact q _ _ 4 (q _ _ 3 (q _ _ 2 (q _ _ 1 (Set.ncard_singleton _).le)))

theorem invert_pair (c : Commute a b) (z : G) :
    z⁻¹ ∈ ({a,b} : Set G) ↔ (a * b) * z ∈ ({a,b} : Set G) := by
  have l : (a * b) * b⁻¹ = a := mul_inv_cancel_right _ _
  have r : (a * b) * a⁻¹ = b := by rw [c.eq,mul_inv_cancel_right]
  change (z⁻¹ = a ∨ z⁻¹ = b) ↔ _ = a ∨ _ = b
  rw [inv_eq_iff_eq_inv,inv_eq_iff_eq_inv]
  exact ⟨fun t => t.elim (fun k => .inr (by rw [k,r])) (fun k => .inl (by rw [k,l])),
    fun t => t.elim (fun k => .inr (mul_left_cancel (k.trans l.symm)))
      (fun k => .inl (mul_left_cancel (k.trans r.symm)))⟩

theorem inversion_small [Finite G] (h : ∀ a b : G, Commute a b) (k : A.ncard ≤ 2) :
    ∃ g, ∀ z, z⁻¹ ∈ A ↔ g * z ∈ A := by
  by_cases t : A.ncard = 2
  · obtain ⟨a,b,_,rfl⟩ := Set.ncard_eq_two.mp t
    exact ⟨_,invert_pair (h a b)⟩
  by_cases n : A.ncard = 1
  · obtain ⟨a,rfl⟩ := Set.ncard_eq_one.mp n
    exact ⟨a * a,fun z => by simpa only [Set.pair_eq_singleton] using invert_pair (h a a) z⟩
  have e := (Set.ncard_eq_zero (s := A)).mp (by omega)
  rw [e]
  exact ⟨1,fun _ => Iff.rfl⟩

theorem inversion [Finite G] (h : ∀ a b : G, Commute a b) (l : Nat.card G ≤ 5) :
    Uniform (Inv.inv : G → G) := by
  apply translates.mpr
  intro A
  by_cases q : A.ncard ≤ 2
  · exact inversion_small h q
  have m := Set.ncard_add_ncard_compl A
  obtain ⟨g,k⟩ := inversion_small (A := Aᶜ) h (by omega)
  exact ⟨g,fun z => not_iff_not.mp (k z)⟩

theorem Five.bad (h : Five a) (n : a⁻¹ ≠ a) : ¬ Complete (translations G) := by
  haveI := h.small.1
  intro k
  have p := trivial_normalization.mpr (k (inversion h.abelian h.small.2))
  have t := congrFun p a
  rw [normalize,inv_one,inv_one,one_mul] at t
  exact n t

theorem regular_criterion (G : Type*) [Group G] :
    Complete (translations G) ↔ ¬ ∃ a : G, a⁻¹ ≠ a ∧ Five a := by
  refine ⟨fun k ⟨_,n,q⟩ => q.bad n k,fun t φ m => trivial_normalization.mp ?_⟩
  have h := Uniform.normalize (show Uniform φ from m)
  funext a
  rcases h.pair (at_one φ) a with e|e
  · exact e
  by_contra n
  have d : a⁻¹ ≠ a := fun l => n (e.trans l)
  exact t ⟨a,d,h.five (at_one φ) e d⟩

#print axioms Five.abelian
#print axioms Five.small
#print axioms invert_pair
#print axioms inversion_small
#print axioms inversion
#print axioms Five.bad
#print axioms regular_criterion

end Regular

end Views

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
