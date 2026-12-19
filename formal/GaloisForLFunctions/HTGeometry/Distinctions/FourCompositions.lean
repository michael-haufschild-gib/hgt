import GaloisForLFunctions.HTGeometry.Distinctions.ViewsOfLaws

/-!
# The four binary laws of observable changes

The order and the single edge leave four possibilities.
In the extra operation the first constant output in priority
order wins, regardless of the reversals before it.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I X Y : Type u} {F : I → X → X} {G : I → Y → Y}
  {f g : X → X} {q : X → Y} {x : X} {v w : List I} {i j : I}
variable {A : Set I} {P : Set X} {k : X → X}

def retain (f g : X → X) := f ∘ f ∘ g ∘ f

def binaryWords (a b : Two.{u}) (edge : Bool) :=
  if edge then [a,b] else [a,a,b,a]

theorem binary_parity (a b : Two.{u}) (n : a ≠ b) (edge : Bool) :
    parity (binaryWords a b edge) = Set.univ := by
  have v (i : Two.{u}) : i = a ∨ i = b := by
    rcases two_options i with rfl|rfl <;> rcases two_options a with rfl|rfl <;>
      rcases two_options b with rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr rfl |
        exact (n rfl).elim
  apply Set.eq_univ_of_forall
  intro i
  cases edge <;> rcases v i with rfl|rfl <;>
    simp [binaryWords,parity,mem_toggle,n,n.symm]

def binaryLaw {a b : Two.{u}} (n : a ≠ b) (e : Bool) : Good Two.{u} :=
  goodWord (binary_parity a b n e)

theorem priority_binary {a b : Two.{u}} (n : a ≠ b) (e : Bool) :
    precedes (binaryLaw n e) a b := by
  rw [precedes,binaryLaw,datum_word]
  change a ∈ earlier (orderOf (binaryWords a b e)) b
  rw [← (order_spec _).2.2]
  cases e <;> exact (precedes_cons _ _ _ _).mpr ⟨n,Or.inl rfl⟩

theorem edge_binary {a b : Two.{u}} (n : a ≠ b) (e : Bool) :
    joins (graph (binaryLaw n e)) a b ↔ e = true := by
  have m := (front_iff (binaryLaw n e) a b).trans (and_iff_right (priority_binary n e))
  rw [← m,binaryLaw,datum_word]
  change a ∈ signs (binaryWords a b e) b ↔ _
  cases e <;> simp [binaryWords,signs,prior,n,parity,mem_toggle]

theorem binary_ext {T U : Good Two.{u}} (h : precedes T L R ↔ precedes U L R)
    (k : joins (graph T) L R ↔ joins (graph U) L R) : T = U := by
  have m : view T L R = view U L R := (view_iff _ _ _ _ _ _).mpr ⟨h,k⟩
  apply by_view
  intro i j n
  rcases two_options i with rfl|rfl <;> rcases two_options j with rfl|rfl
  · exact (n rfl).elim
  · exact m
  · exact view_rev different different m
  exact (n rfl).elim

theorem four (T : Good Two.{u}) :
    (∃ e, T = binaryLaw different e) ∨ (∃ e, T = binaryLaw different.symm e) := by
  let e := decide (joins (graph T) L R)
  have k : joins (graph T) L R ↔ e = true := by simp [e]
  by_cases t : precedes T L R
  · exact Or.inl ⟨e,binary_ext (iff_of_true t (priority_binary _ _)) (k.trans (edge_binary _ _).symm)⟩
  refine Or.inr ⟨e,binary_ext (iff_of_false t ?_) (k.trans ?_)⟩
  · exact precedes_asymm (priority_binary different.symm e)
  exact (edge_binary different.symm e).symm.trans joins_symm

theorem binary_formula (T : Good Two.{u}) :
    (∀ (X : Type u) (F : Two.{u} → X → X) h, T.val X F h = F L ∘ F R) ∨
    (∀ (X : Type u) (F : Two.{u} → X → X) h, T.val X F h = F R ∘ F L) ∨
    (∀ (X : Type u) (F : Two.{u} → X → X) h, T.val X F h = retain (F L) (F R)) ∨
    (∀ (X : Type u) (F : Two.{u} → X → X) h, T.val X F h = retain (F R) (F L)) := by
  rcases four T with ⟨e,rfl⟩|⟨e,rfl⟩
  · cases e
    · exact Or.inr (Or.inr (Or.inl fun _ _ _ => rfl))
    exact Or.inl fun _ _ _ => rfl
  cases e
  · exact Or.inr (Or.inr (Or.inr fun _ _ _ => rfl))
  exact Or.inr (Or.inl fun _ _ _ => rfl)

#print axioms binary_parity
#print axioms priority_binary
#print axioms edge_binary
#print axioms binary_ext
#print axioms four
#print axioms binary_formula

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
