import GaloisForLFunctions.HTGeometry.Distinctions.Assemblies
import GaloisForLFunctions.HTGeometry.Distinctions.PrimitiveExchange
import Mathlib.Data.Finite.Perm

/-!
# Minimum cost of an explanation

The two ends map any cover onto each side of the changed support.
Equality of the cost with both lower bounds forces a simultaneous
assembly whenever the support is finite. This identifies coexistence
from optimization without a test on subfamilies.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y : Type*} {f : X → Y} {s : Set X} {A : Set (Move f)}

namespace First

variable (h : First f) (o : X)

include h in
theorem split_move (a : Move f) :
    ∃ x y, f x = f o ∧ f y ≠ f o ∧ a.val = {x,y} := by
  obtain ⟨x,y,n,t⟩ := a.exists_endpoints
  rcases h.covers n o with p|p
  · exact ⟨x,y,p.symm,fun q => n (p.symm.trans q.symm),t⟩
  exact ⟨y,x,p.symm,fun q => n (q.trans p),t.trans (Set.pair_comm _ _)⟩

variable (e : extent A = s)

def ends (h : First f) (o : X) (e : extent A = s) (a : A) : Left f s o × Right f s o :=
  let x := (h.split_move o a.val).choose
  let y := (h.split_move o a.val).choose_spec.choose
  let g : f x = f o ∧ f y ≠ f o ∧ a.val.val = {x,y} :=
    (h.split_move o a.val).choose_spec.choose_spec
  let w : ({x,y} : Set X) ⊆ s := g.2.2 ▸ (e ▸ inside a.property)
  (⟨x,w (.inl rfl),g.1⟩,⟨y,w (.inr rfl),g.2.1⟩)

theorem ends_eq (a : A) :
    a.val.val = {(h.ends o e a).1.val,(h.ends o e a).2.val} :=
  (h.split_move o a.val).choose_spec.choose_spec.2.2

theorem ends_injective : Function.Injective (h.ends o e) := by
  intro a b u
  exact Subtype.ext (Subtype.ext (by rw [h.ends_eq o e a,h.ends_eq o e b,u]))

theorem ends_onto :
    Function.Surjective (fun a : A => (h.ends o e a).1) ∧
      Function.Surjective (fun a : A => (h.ends o e a).2) := by
  have all (x : X) (p : x ∈ s) : ∃ a : A, x = (h.ends o e a).1.val ∨ x = (h.ends o e a).2.val := by
    obtain ⟨a,k,r⟩ := show x ∈ extent A by rwa [e]
    refine ⟨⟨a,k⟩,?_⟩
    rw [show a.val = _ from h.ends_eq o e ⟨a,k⟩] at r
    exact r
  constructor
  · intro x
    obtain ⟨a,r⟩ := all _ x.property.1
    refine ⟨a,Subtype.ext (Eq.symm (r.resolve_right fun g => ?_))⟩
    exact (h.ends o e a).2.property.2 ((congrArg f g.symm).trans x.property.2)
  intro x
  obtain ⟨a,r⟩ := all _ x.property.1
  refine ⟨a,Subtype.ext (Eq.symm (r.resolve_left fun g => ?_))⟩
  exact x.property.2 ((congrArg f g).trans (h.ends o e a).1.property.2)

theorem joint_by_ends :
    A ∈ joint f ↔ Function.Injective (fun a : A => (h.ends o e a).1) ∧
      Function.Injective (fun a : A => (h.ends o e a).2) := by
  constructor
  · intro g
    have u (a b : A) (x : X) (p : x ∈ a.val.val) (q : x ∈ b.val.val) : a = b :=
      Subtype.ext (Assembly.unique (s := s) ⟨A,g,e⟩ h a.property b.property p q)
    constructor
    · intro a b p
      apply u a b (h.ends o e a).1.val
      · rw [h.ends_eq o e a]; exact .inl rfl
      rw [h.ends_eq o e b]
      exact .inl (congrArg Subtype.val p)
    intro a b p
    apply u a b (h.ends o e a).2.val
    · rw [h.ends_eq o e a]; exact .inr rfl
    rw [h.ends_eq o e b]
    exact .inr (congrArg Subtype.val p)
  rintro ⟨l,r⟩
  apply joint_iff.mpr
  intro a p b q x u v _
  let i : A := ⟨a,p⟩
  let j : A := ⟨b,q⟩
  rw [show a.val = _ from h.ends_eq o e i] at u
  rw [show b.val = _ from h.ends_eq o e j] at v
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u v
  have apart (m n : A) : (h.ends o e m).1.val ≠ (h.ends o e n).2.val :=
    fun t => (h.ends o e n).2.property.2 ((congrArg f t.symm).trans (h.ends o e m).1.property.2)
  rcases u with k|k <;> rcases v with t|t
  · exact congrArg Subtype.val (l (a₁ := i) (a₂ := j) (Subtype.ext (k.symm.trans t)))
  · exact (apart i j (k.symm.trans t)).elim
  · exact (apart j i (t.symm.trans k)).elim
  exact congrArg Subtype.val (r (a₁ := i) (a₂ := j) (Subtype.ext (k.symm.trans t)))

end First

variable [Finite s]

instance leftFinite (f : X → Y) (s : Set X) [Finite s] (o : X) : Finite (Left f s o) :=
  Finite.of_injective (fun x => (⟨x.val,x.property.1⟩ : s))
    (fun _ _ p => Subtype.ext (congrArg (fun x : s => x.val) p))

instance rightFinite (f : X → Y) (s : Set X) [Finite s] (o : X) : Finite (Right f s o) :=
  Finite.of_injective (fun x => (⟨x.val,x.property.1⟩ : s))
    (fun _ _ p => Subtype.ext (congrArg (fun x : s => x.val) p))

namespace First

variable (h : First f)
include h

theorem finite_cover (e : extent A = s) : Finite A := by
  obtain ⟨o,_,_⟩ := detected.mp h.1
  exact Finite.of_injective (h.ends o e) (h.ends_injective o e)

theorem cost_bounds (o : X) (e : extent A = s) :
    Nat.card (Left f s o) ≤ Nat.card A ∧ Nat.card (Right f s o) ≤ Nat.card A := by
  haveI := h.finite_cover e
  exact ⟨Nat.card_le_card_of_surjective _ (h.ends_onto o e).1,
    Nat.card_le_card_of_surjective _ (h.ends_onto o e).2⟩

theorem joint_iff_cost (o : X) (e : extent A = s) (p : Possible f s) :
    A ∈ joint f ↔ Nat.card A ≤ Nat.card (Left f s o) := by
  haveI := h.finite_cover e
  have same := Nat.card_congr ((h.possible o).mp p).some
  rw [h.joint_by_ends o e]
  have t := h.ends_onto o e
  exact ⟨fun k => Nat.card_le_card_of_injective _ k.1,fun w =>
    ⟨(t.1.bijective_of_nat_card_le w).1,
      (t.2.bijective_of_nat_card_le (w.trans_eq same)).1⟩⟩

theorem optimal (e : extent A = s) :
    A ∈ joint f ↔ Possible f s ∧ ∀ B : Set (Move f), extent B = s → Nat.card A ≤ Nat.card B := by
  obtain ⟨o,_,_⟩ := detected.mp h.1
  constructor
  · intro t
    have p := h.assembles.mpr ⟨⟨A,t,e⟩⟩
    exact ⟨p,fun _ q => ((h.joint_iff_cost o e p).mp t).trans (h.cost_bounds o q).1⟩
  rintro ⟨p,b⟩
  obtain ⟨C⟩ := h.assembles.mp p
  exact (h.joint_iff_cost o e p).mpr ((b _ C.property.2).trans
    ((h.joint_iff_cost o C.property.2 p).mp C.property.1))

end First

#print axioms First.ends_onto
#print axioms First.joint_by_ends
#print axioms First.cost_bounds
#print axioms First.joint_iff_cost
#print axioms First.optimal

end GaloisForLFunctions.HTGeometry.Distinctions
