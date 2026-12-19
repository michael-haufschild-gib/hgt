import GaloisForLFunctions.HTGeometry.Distinctions.SitesOfACube

/-!
# Signed cubes from partitions of the sites

Sum on subsets of groups. Reversing one missed group cancels a whole
answer class in opposite pairs, regardless of fixed outside answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Binary

open Finset Gap

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
  {P Q : Set (Set V)} {A B C : Set V} {i j : V}
  {x y o : Finset V} {z : Finset V → ℤ}
  {D E : Set P} {a b : ℤ}

open Records Laws

/-- A signed cube, based at a row with a specified weight. -/
def painted (P : Set (Set V)) (o : Finset V) (a : ℤ) (x : Finset V) : ℤ :=
  if h : ∃ D : Set P, vertex o D = x then
    if Even h.choose.ncard then a else -a
  else 0

theorem Packing.value (p : Packing P) (o : Finset V) (a : ℤ) (D : Set P) :
    painted P o a (vertex o D) = if Even D.ncard then a else -a := by
  have h : ∃ E : Set P, vertex o E = vertex o D := ⟨D,rfl⟩
  rw [painted,dif_pos h,p.injective o h.choose_spec]

theorem Packing.base (p : Packing P) (o : Finset V) (a : ℤ) :
    painted P o a o = a := by
  have l := p.value o a ∅
  rw [initial,Set.ncard_empty] at l
  exact l.trans (if_pos ⟨0,rfl⟩)

theorem support (P : Set (Set V)) (o : Finset V) (n : a ≠ 0) :
    occupied (painted P o a) = Set.range (vertex o : Set P → Finset V) := by
  apply Set.ext
  intro x
  change painted P o a x ≠ 0 ↔ ∃ D : Set P, vertex o D = x
  unfold painted
  split
  next h =>
    apply iff_of_true _ h
    split <;> simp [n]
  next h => exact iff_of_false (fun b => b rfl) h

theorem Packing.size (p : Packing P) (o : Finset V) (n : a ≠ 0) :
    (occupied (painted P o a)).ncard = 2 ^ P.ncard := by
  rw [support P o n,← Set.image_univ,Set.ncard_image_of_injective _ (p.injective o),
    Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_set,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

theorem Packing.sum (p : Packing P) (o : Finset V) (f : Finset V → ℤ → ℤ)
    (zero : ∀ x, f x 0 = 0) (a : ℤ) :
    (∑ x, f x (painted P o a x)) =
      ∑ D : Set P, f (vertex o D) (if Even D.ncard then a else -a) := by
  let R := univ.image (vertex o : Set P → Finset V)
  have b (x) (_ : x ∈ univ) (n : x ∉ R) : f x (painted P o a x) = 0 := by
    have u : ¬∃ D : Set P, vertex o D = x :=
      fun ⟨D,g⟩ => n (mem_image.mpr ⟨D,mem_univ _,g⟩)
    rw [painted,dif_neg u,zero]
  rw [← sum_subset (subset_univ R) b]
  unfold R
  rw [sum_image (p.injective o).injOn]
  exact sum_congr rfl fun D _ => by rw [p.value]

/-- A set of sites on which every group is represented. -/
def Meets (B : Set V) (P : Set (Set V)) := ∀ u : P, ∃ i ∈ B, i ∈ u.val

omit [DecidableEq V] in
theorem Packing.many (p : Packing P) (h : Meets B P) : P.ncard ≤ B.ncard := by
  choose i f t using h
  rw [← Nat.card_coe_set_eq P,← Set.ncard_univ]
  exact Set.ncard_le_ncard_of_injOn i (fun u _ => f u)
    fun u _ v _ e => Subtype.ext (p.2 _ u.property _ v.property _ (t u) (e.symm ▸ t v))

private theorem miss {u : P} (h : ∀ i ∈ B, i ∉ u.val) (o x : Finset V) (D : Set P) :
    vertex o (toggle {u} D) ∈ block probe B x ↔ vertex o D ∈ block probe B x := by
  unfold block
  simp only [Set.mem_setOf_eq]
  refine forall_congr' fun i => forall_congr' fun b => ?_
  have l : moving (toggle {u} D) i ↔ moving D i := by
    have m (w : P) (g : i ∈ w.val) : w ∈ toggle {u} D ↔ w ∈ D := by
      have ne : w ≠ u := fun e => h i b (e ▸ g)
      simp [mem_toggle,ne]
    exact ⟨fun ⟨w,a,g⟩ => ⟨w,(m w g).mp a,g⟩,fun ⟨w,a,g⟩ => ⟨w,(m w g).mpr a,g⟩⟩
  change (i ∈ x ↔ i ∈ vertex o _) ↔ (i ∈ x ↔ i ∈ vertex o _)
  simp only [vertex,mem_filter,l]

theorem Packing.detect (p : Packing P) (o : Finset V) (a : ℤ) :
    Detects probe (painted P o a) B → Meets B P := by
  rintro ⟨x,n⟩ u
  by_contra g
  have h : ∀ i ∈ B, i ∉ u.val := fun i k l => g ⟨i,k,l⟩
  apply n
  rw [total,p.sum o (fun y b => if y ∈ block probe B x then b else 0) (by simp)]
  apply sum_ninvolution (toggle {u}) _ (fun D _ => changed_bit u D)
    (fun _ => mem_univ _) (toggle_twice _)
  intro D
  have e := toggle_even (Set.toFinite ({u} : Set P)) (Set.toFinite D)
  rw [Set.ncard_singleton] at e
  by_cases l : Even D.ncard <;> by_cases r : vertex o D ∈ block probe B x <;>
    simp [miss h,e,r,l,Nat.not_even_one]

theorem Packing.quiet (p : Packing P) (o : Finset V) (a : ℤ) :
    Quiet probe (painted P o a) P.ncard := fun _ _ m g => m.not_ge (p.many (p.detect _ _ g))

#print axioms Packing.value
#print axioms Packing.base
#print axioms support
#print axioms Packing.size
#print axioms Packing.sum
#print axioms Packing.many
#print axioms Packing.detect
#print axioms Packing.quiet

end Contrast.Binary

end GaloisForLFunctions.HTGeometry.Distinctions
