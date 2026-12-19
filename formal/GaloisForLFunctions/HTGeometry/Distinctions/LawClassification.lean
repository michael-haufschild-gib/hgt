import GaloisForLFunctions.HTGeometry.Distinctions.RestrictionLaws

/-!
# Classification of all laws of anonymous observations

The kernel consists of the sets of differences an output forgets.
It must contain the empty set and be closed under disagreement.
Away from the first distinctions it must also forget every smaller
part of an accepted difference. Three source points force the latter
condition. These tests are sufficient in arbitrary cardinality.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Laws

open Records
universe u

variable {I X : Type u} {B : Set I} {F : Operation B} {K : Set (Set I)}

/-- A source on which marked inputs can see a third answer. -/
def refineAt (a : Family B X) (S : Set I) (o : S ⊆ Bᶜ) : Family B X :=
  ⟨fun i => if i ∈ S then Setoid.ker (id : X → X) else a.val i,by
    intro i t
    simp only [if_neg (show i ∉ S from fun p => o p t)]
    exact a.property i t⟩

theorem diff_refine (a : Family B X) (S : Set I) (o : S ⊆ Bᶜ) {x y : X} (n : x ≠ y) :
    diff (refineAt a S o) x y = diff a x y ∪ S := by
  ext i
  change (¬(if i ∈ S then Setoid.ker (id : X → X) else a.val i) x y) ↔
    (¬(a.val i) x y) ∨ i ∈ S
  by_cases w : i ∈ S
  · rw [if_pos w]
    exact iff_of_true n (.inr w)
  rw [if_neg w,or_iff_left w]

theorem Natural.subset (h : Natural F) {D S : Set I} (g : D ∈ kernel F)
    (l : S ⊆ D) (k : S ⊆ Bᶜ) : S ∈ kernel F := by
  let a := refineAt (fork B D D) S k
  have t : diff a left middle = D := by
    rw [diff_refine _ _ _ lm,fork_left,Set.union_eq_self_of_subset_right l]
  have w : diff a middle right = D := by
    rw [diff_refine _ _ _ mr,fork_right,Set.union_eq_self_of_subset_right l]
  have e : diff a left right = S := by
    rw [diff_refine _ _ _ lr,fork_ends,show toggle D D = ∅ from by
      ext x; simp [mem_toggle],Set.empty_union]
  have i := (h.formula a left middle).mpr (by rw [t]; exact g)
  have j := (h.formula a middle right).mpr (by rw [w]; exact g)
  exact e ▸ (h.formula a left right).mp ((F _ a).trans i j)

def Linear (K : Set (Set I)) : Prop :=
  ∅ ∈ K ∧ ∀ ⦃D E⦄, D ∈ K → E ∈ K → toggle D E ∈ K

def Valid (B : Set I) (K : Set (Set I)) : Prop :=
  Linear K ∧ ∀ ⦃D S⦄, D ∈ K → S ⊆ D → S ⊆ Bᶜ → S ∈ K

theorem Natural.valid (h : Natural F) : Valid B (kernel F) :=
  ⟨⟨h.zero,fun _ _ => Restrictions.add h.restricts⟩,fun _ _ => h.subset⟩

def threeWay (a : Family B X) (x y z : X) : Set I :=
  diff a x y ∩ diff a y z ∩ diff a x z

theorem three_outside (a : Family B X) (x y z : X) :
    threeWay a x y z ⊆ Bᶜ := by
  rintro i ⟨⟨p,q⟩,r⟩ u
  exact (a.property i u x y z).elim p (fun k => k.elim q r)

/-- The obstruction to additivity consists exactly of the inputs
that see three different answers. -/
theorem triangle_diff (a : Family B X) (x y z : X) :
    diff a x z = toggle (toggle (diff a x y) (diff a y z)) (threeWay a x y z) := by
  ext i
  simp only [threeWay,diff,mem_toggle,Set.mem_inter_iff,Set.mem_setOf_eq]
  let l := a.val i
  have p : l x y → l y z → l x z := fun f g => l.trans f g
  have q : l x y → l x z → l y z := fun f g => l.trans (l.symm f) g
  have r : l y z → l x z → l x y := fun f g => l.trans g (l.symm f)
  change (¬l x z) ↔ ¬((¬((¬l x y) ↔ ¬l y z)) ↔ ((¬l x y ∧ ¬l y z) ∧ ¬l x z))
  tauto

namespace Valid
variable (k : Valid B K)
include k in
theorem trans (a : Family B X) {x y z : X}
    (p : diff a x y ∈ K) (q : diff a y z ∈ K) : diff a x z ∈ K := by
  rw [triangle_diff a x y z]
  exact k.1.2 (k.1.2 p q) (k.2 p (fun _ i => i.1.1) (three_outside a x y z))

abbrev law (k : Valid B K) : Operation B :=
  fun _ a => ⟨fun x y => diff a x y ∈ K,fun x => by rw [diff_self]; exact k.1.1,
    fun {x y} g => by rw [diff_reverse]; exact g,fun p q => k.trans a p q⟩

theorem natural : Natural k.law := fun _ _ => Setoid.ext fun _ _ => Iff.rfl

theorem exact_kernel : kernel k.law = K := by
  ext D
  change diff (test B D) ⟨false⟩ ⟨true⟩ ∈ K ↔ D ∈ K
  rw [diff_test]

end Valid

/-- Classification without a chosen arity or target set of answers. -/
def classification (B : Set I) :
    {F : Operation B // Natural F} ≃ {K : Set (Set I) // Valid B K} where
  toFun F := ⟨kernel F.val,Natural.valid F.property⟩
  invFun K := ⟨K.property.law,K.property.natural⟩
  left_inv F := Subtype.ext (Natural.ext (Natural.valid F.property).natural F.property
    (Natural.valid F.property).exact_kernel)
  right_inv K := Subtype.ext K.property.exact_kernel

theorem natural_iff :
    Natural F ↔ Valid B (kernel F) ∧
      ∀ {X : Type u} (a : Family B X) (x y : X), (F X a) x y ↔ diff a x y ∈ kernel F := by
  refine ⟨fun g => ⟨g.valid,fun a => g.formula a⟩,?_⟩
  rintro ⟨k,w⟩
  have e : F = k.law := by funext X a; exact Setoid.ext (w a)
  rw [e]
  intro X Y e v
  exact k.natural e v

#print axioms Natural.subset
#print axioms Natural.valid
#print axioms triangle_diff
#print axioms Valid.natural
#print axioms Valid.exact_kernel
#print axioms classification
#print axioms natural_iff

end Laws

end GaloisForLFunctions.HTGeometry.Distinctions
