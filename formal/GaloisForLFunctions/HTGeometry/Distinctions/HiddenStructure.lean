import GaloisForLFunctions.HTGeometry.Distinctions.ChangeFibres

/-!
# Unlimited hidden structure beyond any fixed size of tests

On disjoint equal even blocks, keep a union of blocks precisely
when its index set belongs to a specified space of differences.
This embeds the inclusion order of all spaces of finite differences
while leaving every test smaller than one block unchanged.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I : Type*} {C P Q K L M : Set (Set I)} {S T D E : Set I}
variable {J H : Type*} {r : Setoid I}

variable {m : ℕ} {f : I × Fin m → J}

def repeatOn (f : I × Fin m → J) (D : Set I) := f '' (D ×ˢ Set.univ)

theorem repeat_zero (f : I × Fin m → J) : repeatOn f ∅ = ∅ := by
  simp [repeatOn]

theorem repeat_mem (g : Function.Injective f) (D : Set I) (i : I) (a : Fin m) :
    f (i,a) ∈ repeatOn f D ↔ i ∈ D := by
  refine ⟨?_,fun t => ⟨_,⟨t,Set.mem_univ _⟩,rfl⟩⟩
  rintro ⟨p,h,e⟩
  have t : p.1 = i := congrArg Prod.fst (g e)
  exact t ▸ h.1

theorem repeat_injective (g : Function.Injective f) (p : 0 < m) :
    Function.Injective (repeatOn f) := by
  intro D E e
  ext i
  rw [← repeat_mem g _ i ⟨0,p⟩,← repeat_mem g E i ⟨0,p⟩,e]

theorem repeat_count (g : Function.Injective f) (D : Set I) :
    (repeatOn f D).ncard = D.ncard * m := by
  rw [repeatOn,Set.ncard_image_of_injective _ g,Set.ncard_prod,Set.ncard_univ,Nat.card_fin]

theorem repeat_add (g : Function.Injective f) (D E : Set I) :
    repeatOn f (toggle D E) = toggle (repeatOn f D) (repeatOn f E) := by
  ext j
  by_cases v : j ∈ Set.range f
  · obtain ⟨⟨i,a⟩,rfl⟩ := v
    rw [mem_toggle,repeat_mem g,repeat_mem g,repeat_mem g,mem_toggle]
  have w (S : Set I) : j ∉ repeatOn f S := by
    rintro ⟨u,_,t⟩
    exact v ⟨u,t⟩
  rw [mem_toggle]
  exact iff_of_false (w _) (fun h => h (iff_of_false (w _) (w _)))

abbrev Spaces (I : Type*) :=
  {K : Set (Set I) // Linear K ∧ ∀ D ∈ K, Set.Finite D}

theorem preserve (g : Function.Injective f) (v : Even m) (N : Spaces I) :
    legal (repeatOn f '' N.val) := by
  refine ⟨⟨⟨_,N.property.1.1,repeat_zero f⟩,?_⟩,?_⟩
  · rintro _ _ ⟨D,d,rfl⟩ ⟨E,e,rfl⟩
    exact ⟨_,N.property.1.2 d e,repeat_add g D E⟩
  rintro _ ⟨D,d,rfl⟩
  refine ⟨((N.property.2 D d).prod Set.finite_univ).image f,?_⟩
  obtain ⟨r,t⟩ := v
  rw [repeat_count g,t,Nat.mul_add]
  exact ⟨_,rfl⟩

theorem minimum_repeat (g : Function.Injective f) (N : Spaces I)
    {T : Set J} (w : T ∈ repeatOn f '' N.val) (b : T ≠ ∅) : m ≤ T.ncard := by
  obtain ⟨D,d,rfl⟩ := w
  have t : D.ncard ≠ 0 := fun p => b (by rw [(Set.ncard_eq_zero (N.property.2 D d)).mp p,repeat_zero])
  rw [repeat_count g]
  exact (Nat.one_mul m).symm.le.trans (Nat.mul_le_mul_right _ (show 1 ≤ D.ncard by omega))

def embedSpaces (g : Function.Injective f) (v : Even m) (p : 4 ≤ m) (N : Spaces I) :
    Remaining J :=
  ⟨_,reduced_iff.mpr ⟨preserve g v N,fun _ t n => p.trans (minimum_repeat g N t n)⟩⟩

theorem embed_order (g : Function.Injective f) (v : Even m) (p : 4 ≤ m) (N W : Spaces I) :
    (embedSpaces g v p N).val ⊆ (embedSpaces g v p W).val ↔ N.val ⊆ W.val :=
  Set.image_subset_image_iff (repeat_injective g (by omega))

theorem embed_injective (g : Function.Injective f) (v : Even m) (p : 4 ≤ m) :
    Function.Injective (embedSpaces g v p) := by
  intro N W e
  exact Subtype.ext (Set.Subset.antisymm
    ((embed_order g v p N W).mp (by rw [e]))
    ((embed_order g v p W N).mp (by rw [e])))

#print axioms repeat_injective
#print axioms repeat_count
#print axioms repeat_add
#print axioms preserve
#print axioms minimum_repeat
#print axioms embed_order
#print axioms embed_injective

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
