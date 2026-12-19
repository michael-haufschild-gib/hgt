import GaloisForLFunctions.HTGeometry.Distinctions.NamedSetsOfAtoms

/-!
# Gluing can name every transferable subset

Pair each selected external atom with a different atom of
the named region. These exchanges are disjoint. Their least
extension recovers exactly the selected atoms as the excess
of its upper answer.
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

namespace Atoms

open Elementary

variable {P Q : Set (Point B)} {i j : Point B}

def edge (h : P ⊆ (points x)ᶜ) (e : P ↪ points x) (p : P) : Step B :=
  merge (show p.val ≠ (e p).val from fun r => h p.property (r.symm ▸ (e p).property))

theorem edge_ends (h : P ⊆ (points x)ᶜ) (e : P ↪ points x) (p : P) :
    endpoints (edge h e p) = {p.val,(e p).val} := merge_ends _

def matchingSteps (h : P ⊆ (points x)ᶜ) (e : P ↪ points x) :=
  Set.range fun p : P => (edge h e p).val

theorem apart_edges (h : P ⊆ (points x)ᶜ) (e : P ↪ points x) :
    (matchingSteps h e).Pairwise Apart := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ n
  have d : p ≠ q := fun t => n (congrArg (fun r => (edge h e r).val) t)
  rw [← pair_test,edge_ends,edge_ends,Set.disjoint_left]
  rintro z (rfl|rfl) (t|t)
  · exact d (Subtype.ext t)
  · exact h p.property (t.symm ▸ (e q).property)
  · exact h q.property (t ▸ (e p).property)
  exact d (e.injective (Subtype.ext t))

theorem edge_binary (h : P ⊆ (points x)ᶜ) (e : P ↪ points x) :
    ∀ u ∈ matchingSteps h e, u.Binary := by
  rintro _ ⟨p,rfl⟩
  exact elementary_binary (edge h e p).property

theorem edge_hit (h : P ⊆ (points x)ᶜ) (e : P ↪ points x) (p : P) :
    p.val.val ≤ (edge h e p).val.may x := by
  have k := (edge h e p).val.keeps_may x
  exact ((pair_keeps p.val.property (e p).val.property).mp k).mpr
    (contains.mp (e p).property |>.trans ((edge h e p).val.above _))

theorem outside_fixed (h : P ⊆ (points x)ᶜ) (e : P ↪ points x)
    (a : i ∉ P) (b : i ∉ points x) (p : P) : (edge h e p).val.Keeps i.val := by
  by_contra n
  have k : i ∈ endpoints (edge h e p) := n
  rw [edge_ends] at k
  rcases k with rfl|rfl
  · exact a p.property
  exact b (e p).property

theorem glued_set (h : P ⊆ (points x)ᶜ) (e : P ↪ points x)
    (k : MinimalUpper (matchingSteps h e) w) : points (w.may x ⊓ xᶜ) = P := by
  ext i
  rw [meet,neg,Set.mem_inter_iff,Set.mem_compl_iff]
  constructor
  · rintro ⟨l,t⟩
    by_contra n
    have b : x ≤ i.valᶜ := not_not.mp (mt (atom_membership i.property).mpr t)
    have z : w.may x ≤ i.valᶜ := (k.hull _ _).mpr ⟨b,by
      rintro _ ⟨p,rfl⟩
      exact (outside_fixed h e n t p).neg.le.mpr b⟩
    exact i.property.1 (le_bot_iff.mp ((le_inf le_rfl ((contains.mp l).trans z)).trans inf_compl_eq_bot.le))
  intro t
  let p : P := ⟨i,t⟩
  exact ⟨(edge_hit h e p).trans (k.hull.upper (Set.mem_range_self p) x),h t⟩

theorem transferable (k : Joins B) : Transferable B := by
  intro x P h e
  obtain ⟨w,r⟩ := k _ (disjoint_coherence (apart_edges h e) (edge_binary h e))
  exact ⟨_,glued_set h e r⟩

#print axioms apart_edges
#print axioms edge_hit
#print axioms outside_fixed
#print axioms glued_set
#print axioms transferable

end Atoms

end Unions

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
