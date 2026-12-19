import GaloisForLFunctions.HTGeometry.Distinctions.UnaryEncoding

/-!
# Recovering a transformation from the unary table

The row tests confine each image to its row. The cylinder
tests imply that the same function is used in every row.
Finally the preimage of the diagonal reads off its graph.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {F G : Carrier X → Carrier X} {i j : Marker X} {P Q : Set (X × X)}

theorem data_fibre (a : Admissible (table M) F) (h : Anchored F) (x y : X) :
    ∃ z, F (.inl (x,y)) = .inl (x,z) := by
  have k : accepts M .data Set.univ := rfl
  obtain ⟨P,b,e⟩ := inverse_test a h k
  have c : P = Set.univ := b
  have m : F (.inl (x,y)) ∈ stamp .data Set.univ := by
    change Sum.inl (x,y) ∈ F ⁻¹' stamp .data Set.univ
    rw [e,c,data_test]
    exact Set.mem_univ _
  have p : accepts M (.row x) {q : X × X | q.1 = x} := rfl
  obtain ⟨Q,d,l⟩ := inverse_test a h p
  have t : Q = {q : X × X | q.1 = x} := d
  have n : F (.inl (x,y)) ∈ stamp (.row x) {q : X × X | q.1 = x} := by
    change Sum.inl (x,y) ∈ F ⁻¹' stamp (.row x) {q : X × X | q.1 = x}
    rw [l,t,data_test]
    rfl
  cases z : F (.inl (x,y)) with
  | inl q =>
    rw [z] at n
    have b : q.1 = x := n
    exact ⟨q.2,by rw [← b]⟩
  | inr i =>
    rw [z,stamp_test] at m n
    exact nomatch m.symm.trans n

theorem common_function (a : Admissible (table M) F) (h : Anchored F) :
    ∃ f, F = action f := by
  choose z m using data_fibre a h
  refine ⟨fun y => z y y,funext ?_⟩
  rintro (⟨x,y⟩|j)
  · let D : Set X := {z y y}
    have k : accepts M .cylinder (Prod.snd ⁻¹' D) := ⟨D,rfl⟩
    obtain ⟨_,⟨A,rfl⟩,e⟩ := inverse_test a h k
    have l (i : X) : z i y ∈ D ↔ y ∈ A := by
      have t := Set.ext_iff.mp e (.inl (i,y))
      rw [Set.mem_preimage,m] at t
      exact t
    have t : z x y = z y y := (l x).mpr ((l y).mp rfl)
    rw [m,t]
    rfl
  exact h j

theorem diagonal (k : Closed M) (a : Admissible (table M) (action f)) : f ∈ M := by
  have t : accepts M .graph (graphs id) := ⟨id,k.1,rfl⟩
  obtain ⟨_,⟨g,m,rfl⟩,d⟩ := inverse_test a (fun _ => rfl) t
  have e : f = g := funext fun x => (Set.ext_iff.mp d (.inl (f x,x))).mp rfl
  exact e.symm ▸ m

theorem realize (k : Closed M) :
    (Admissible (table M) F ∧ Anchored F) ↔ ∃! f, f ∈ M ∧ F = action f := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨f,rfl⟩ := common_function a h
    exact ⟨_,⟨diagonal k a,rfl⟩,fun _ t => action_injective t.2.symm⟩
  rintro ⟨f,⟨t,rfl⟩,_⟩
  exact ⟨action_admissible k t,fun _ => rfl⟩

#print axioms data_fibre
#print axioms common_function
#print axioms diagonal
#print axioms realize

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
