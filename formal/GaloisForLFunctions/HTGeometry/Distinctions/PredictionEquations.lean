import GaloisForLFunctions.HTGeometry.Distinctions.ForgettingOrReversing

/-!
# Predictable questions as a union of linear spaces

For each change, choose whether it erases the answer or transmits
it up to reversal. The two possibilities give homogeneous equations
over the two-element field. Their common forced consequences are
precisely the linear span of their rows.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

variable {L M : Set (Set X)} {U V : Set X}

def hull (M : Set (Set X)) := {D | ∀ K, Linear K → M ⊆ K → D ∈ K}

theorem hull_linear (M : Set (Set X)) : Linear (hull M) :=
  ⟨fun _ k _ => k.1,fun _ _ s t L k l => k.2 (s L k l) (t L k l)⟩

theorem into_hull : M ⊆ hull M := fun _ m _ _ l => l m

theorem hull_le (k : Linear L) (l : M ⊆ L) : hull M ⊆ L := fun _ v => v _ k l

theorem hull_finite (h : ∀ D ∈ M, Set.Finite D) (t : U ∈ hull M) : U.Finite :=
  t {D | Set.Finite D} ⟨Set.finite_empty,fun _ _ a b => toggle_finite a b⟩ (fun _ => h _)

def vanishes (P : Set X) := {D : Set X | D.Finite ∧ Even (P ∩ D).ncard}

theorem mask_sum (P : Set X) (u : U.Finite) (v : V.Finite) :
    toggle U V ∈ vanishes P ↔ (U ∈ vanishes P ↔ V ∈ vanishes P) := by
  simp only [vanishes,Set.mem_setOf_eq,toggle_finite u v,u,v,true_and,inter_toggle,
    toggle_even (u.subset Set.inter_subset_right) (v.subset Set.inter_subset_right)]

theorem vanishes_linear (P : Set X) : Linear (vanishes P) :=
  ⟨⟨Set.finite_empty,by rw [Set.inter_empty,Set.ncard_empty]; exact ⟨0,rfl⟩⟩,
    fun _ _ a b => (mask_sum _ a.1 b.1).mpr (iff_of_true a b)⟩

theorem mask_one (P : Set X) (x : X) : ({x} : Set X) ∈ vanishes P ↔ x ∉ P := by
  change (_ ∧ Even (P ∩ {x}).ncard) ↔ _
  by_cases k : x ∈ P
  · rw [Set.inter_singleton_of_mem k,Set.ncard_singleton]
    exact iff_of_false (fun t => Nat.not_even_one t.2) (fun n => n k)
  rw [Set.inter_singleton_of_notMem k,Set.ncard_empty]
  exact iff_of_true ⟨Set.finite_singleton _,0,rfl⟩ k

def contrast (x y : X) := toggle {x} {y}

theorem contrast_fin (x y : X) : (contrast x y).Finite :=
  toggle_finite (Set.finite_singleton _) (Set.finite_singleton _)

theorem mask_two (P : Set X) (x y : X) :
    contrast x y ∈ vanishes P ↔ (x ∈ P ↔ y ∈ P) := by
  rw [contrast,mask_sum _ (Set.finite_singleton _) (Set.finite_singleton _),
    mask_one,mask_one,not_iff_not]

def row (F : I → X → X) (B : Set I) (i : I) (x y : X) :=
  if i ∈ B then toggle (contrast (F i x) (F i y)) (contrast x y)
  else contrast (F i x) (F i y)

def rows (F : I → X → X) (A B : Set I) :=
  {D | ∃ i ∈ A, ∃ x y, row F B i x y = D}

theorem rows_finite (d : U ∈ rows F A B) : U.Finite := by
  obtain ⟨i,_,x,y,rfl⟩ := d
  unfold row
  split
  · exact toggle_finite (contrast_fin _ _) (contrast_fin _ _)
  exact contrast_fin _ _

theorem transmits (b : i ∈ B) :
    (∀ x y, row F B i x y ∈ vanishes P) ↔ Uniform (F i) P := by
  simp only [row,if_pos b,mask_sum _ (contrast_fin _ _) (contrast_fin _ _),mask_two,Uniform]

theorem erases (b : i ∉ B) :
    (∀ x y, row F B i x y ∈ vanishes P) ↔ Constant (F i) P := by
  simp only [row,if_neg b,mask_two,Constant]

theorem spaces : P ∈ questions F A ↔ ∃ B, rows F A B ⊆ vanishes P := by
  constructor
  · intro p
    let B := {i | Uniform (F i) P}
    refine ⟨B,?_⟩
    rintro _ ⟨i,a,x,y,rfl⟩
    by_cases b : i ∈ B
    · exact (transmits b).mpr b x y
    exact (erases b).mpr ((dichotomy.mp (p _ a)).resolve_right b) x y
  rintro ⟨B,h⟩ i a
  have u : ∀ x y, row F B i x y ∈ vanishes P := fun x y => h ⟨i,a,x,y,rfl⟩
  by_cases b : i ∈ B
  · exact dichotomy.mpr (Or.inr ((transmits b).mp u))
  exact dichotomy.mpr (Or.inl ((erases b).mp u))

#print axioms hull_linear
#print axioms hull_finite
#print axioms vanishes_linear
#print axioms mask_two
#print axioms transmits
#print axioms erases
#print axioms spaces

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
