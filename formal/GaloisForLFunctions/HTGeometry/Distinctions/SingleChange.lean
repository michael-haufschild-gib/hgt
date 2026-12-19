import GaloisForLFunctions.HTGeometry.Distinctions.ForgettingOrReversing

/-!
# Complete classification of one observable change

Outside its image every point has a predicting singleton. On the
image the change must be either the identity or a fixed-point-free
involution. In the second case choose one side of each two-cycle
and extend the answer uniquely to all incoming points.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

def pivot (S : Set X) (h : S.Nonempty) : X := h.choose

def side (f : X → X) := {x | pivot {f x,f (f x)} ⟨_,Or.inl rfl⟩ = f x}

theorem side_swap (c : ∀ x, f (f (f x)) = f x) (n : ∀ x, f x ≠ x) (x : X) :
    f x ∈ side f ↔ x ∉ side f := by
  have e : ({f (f x),f (f (f x))} : Set X) = {f x,f (f x)} := by
    rw [c]; ext a; simp only [Set.mem_insert_iff,Set.mem_singleton_iff,or_comm]
  let S : Set X := {f x,f (f x)}
  have t : S.Nonempty := ⟨_,Or.inl rfl⟩
  have v : pivot {f (f x),f (f (f x))} ⟨_,Or.inl rfl⟩ = pivot S t := by
    exact congrArg (fun D : {D : Set X // D.Nonempty} => pivot D.val D.property)
      (show (⟨_,(show ({f (f x),f (f (f x))} : Set X).Nonempty from ⟨_,Or.inl rfl⟩)⟩ :
        {D : Set X // D.Nonempty}) = ⟨S,t⟩ from Subtype.ext e)
  change pivot {f (f x),f (f (f x))} ⟨_,Or.inl rfl⟩ = f (f x) ↔ ¬pivot S t = f x
  rw [v]
  have k : pivot S t ∈ S := t.choose_spec
  exact ⟨fun b a => n (f x) (b.symm.trans a),fun a => k.resolve_left a⟩

theorem off_image (n : x ∉ Set.range f) : Predicts f {x} :=
  ⟨fun _ => False,fun y => iff_of_false (fun h => n ⟨y,h⟩) id⟩

theorem same_pair (c : ∀ x, f (f (f x)) = f x)
    (h : x ∈ Set.range f) (k : y ∈ Set.range f)
    (t : ∀ P, Predicts f P → (x ∈ P ↔ y ∈ P)) : x = y ∨ f x = y := by
  let P := {z | f z = y ∨ f (f z) = y}
  have q : Predicts f P := by
    refine ⟨id,fun z => ?_⟩
    change (f (f z) = y ∨ f (f (f z)) = y) ↔ (f z = y ∨ f (f z) = y)
    rw [c,or_comm]
  have u : f (f x) = x := by obtain ⟨z,rfl⟩ := h; exact c z
  have v : f (f y) = y := by obtain ⟨z,rfl⟩ := k; exact c z
  exact ((t P q).mpr (Or.inr v)).elim Or.inr fun e => Or.inl (u.symm.trans e)

theorem one_change :
    Observable F {i} ↔ (∀ x, F i (F i x) = F i x) ∨
      ((∀ x, F i (F i (F i x)) = F i x) ∧ ∀ x, F i x ≠ x) := by
  constructor
  · intro o
    have t : F i ∈ acts F {i} := basic rfl
    by_cases e : ∃ x, F i x = x
    · obtain ⟨x,a⟩ := e
      exact Or.inl (o.fixed t a)
    exact Or.inr ⟨o.cubic t,fun x a => e ⟨_,a⟩⟩
  intro d
  apply observable_iff.mpr
  intro x y e
  have t (P) (p : Predicts (F i) P) := e P (by rintro _ rfl; exact p)
  by_cases h : x ∈ Set.range (F i)
  · by_cases k : y ∈ Set.range (F i)
    · rcases d with p|⟨c,n⟩
      · have v : F i x = x := by obtain ⟨z,rfl⟩ := h; exact p z
        exact (same_pair (fun z => (p (F i z)).trans (p z)) h k t).elim id fun g => v.symm.trans g
      rcases same_pair c h k t with a|a
      · exact a
      subst y
      have m := t (side (F i)) ⟨Not,side_swap c n⟩
      have b := side_swap c n x
      tauto
    exact (t _ (off_image k)).mpr rfl
  exact (show y = x from (t _ (off_image h)).mp rfl).symm

#print axioms side_swap
#print axioms off_image
#print axioms same_pair
#print axioms one_change

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
