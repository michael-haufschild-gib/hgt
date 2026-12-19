import GaloisForLFunctions.HTGeometry.Distinctions.SizeOfMissingSets

/-!
# Naming one side of a partial matching

A family of represented sets stable under all involutions of
the atoms names any external subset which can be injected into
a represented set. Swapping across the cut exposes the subset.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions.Atoms

open Loss Elementary

universe u
variable {B : Type u} [BooleanAlgebra B] {x y : B} {P Q : Set (Point B)}

def across (e : P ↪ points x) (i : Point B) : Point B :=
  if a : i ∈ P then (e ⟨i,a⟩).val
  else if b : ∃ p, (e p).val = i then b.choose.val else i

theorem out_in (e : P ↪ points x) (p : P) :
    across e p.val = (e p).val := by
  rw [across,dif_pos p.property]

theorem in_out (h : P ⊆ (points x)ᶜ) (e : P ↪ points x) (p : P) :
    across e (e p).val = p.val := by
  have n : (e p).val ∉ P := fun a => h a (e p).property
  have f : ∃ q, (e q).val = (e p).val := ⟨p,rfl⟩
  rw [across,dif_neg n,dif_pos f]
  exact congrArg Subtype.val (e.injective (Subtype.ext f.choose_spec))

theorem twice_across (h : P ⊆ (points x)ᶜ) (e : P ↪ points x) :
    Function.Involutive (across e) := by
  intro i
  by_cases a : i ∈ P
  · exact (congrArg (across e) (out_in e ⟨i,a⟩)).trans (in_out h e ⟨i,a⟩)
  by_cases b : ∃ p, (e p).val = i
  · obtain ⟨p,rfl⟩ := b
    rw [in_out h,out_in]
  have k : across e i = i := by rw [across,dif_neg a,dif_neg b]
  rw [k,k]

theorem external (h : P ⊆ (points x)ᶜ) (e : P ↪ points x) :
    (across e '' points x) ∩ (points x)ᶜ = P := by
  ext i
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,n⟩
    have a : j ∉ P := fun r => h r hj
    by_cases b : ∃ p, (e p).val = j
    · obtain ⟨p,rfl⟩ := b
      rw [in_out h]
      exact p.property
    rw [across,dif_neg a,dif_neg b] at n
    exact (n hj).elim
  intro m
  exact ⟨⟨_,(e ⟨i,m⟩).property,in_out h e ⟨i,m⟩⟩,h m⟩

theorem under_involutions :
    Transferable B ↔ ∀ f : Point B → Point B, Function.Involutive f →
      ∀ x, Represented (f '' points x) := by
  constructor
  · intro m f k x
    obtain ⟨κ,a⟩ := cardinal_criterion.mp m
    rw [a,← Set.image_compl_eq k.bijective,Cardinal.mk_image_eq k.injective,
      Cardinal.mk_image_eq k.injective]
    exact (a _).mp (represented x)
  intro t x P h e
  rw [← external h e]
  exact (t _ (twice_across h e) x).inter (represented x).negate

theorem under_permutations :
    Transferable B ↔ ∀ f : Equiv.Perm (Point B), ∀ x, Represented (f '' points x) := by
  constructor
  · intro m f x
    obtain ⟨κ,a⟩ := cardinal_criterion.mp m
    rw [a,← Set.image_compl_eq f.bijective,Cardinal.mk_image_eq f.injective,
      Cardinal.mk_image_eq f.injective]
    exact (a _).mp (represented x)
  exact fun k => under_involutions.mpr fun f h => k (h.toPerm f)

#print axioms twice_across
#print axioms external
#print axioms under_involutions
#print axioms under_permutations

end Statements.Readings.Incidence.Unions.Atoms

end GaloisForLFunctions.HTGeometry.Distinctions
