import GaloisForLFunctions.HTGeometry.Distinctions.IsolatedAnswers

/-!
# Recognizing principal ideals without any logical symbols

A largest observation isolating a carries two useful sets.
Its isolated labels give the lower cone of a or everything.
Its class through a nonzero part of the complement gives the
opposite lower cone on adjoining zero. The latter class can
be selected using only equality of answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Answers

variable {X Y : Type*} {A : Set (Setoid B)} {R T : Setoid B} {S : Set (Loss B)}

def Marker {X : Type*} (A : Set (Setoid X)) (R : Setoid X) (z : X) :=
  ¬Zero A z ∧ ∀ w, Isolated R w → Below A w z → Zero A w

def Cone {X : Type*} (A : Set (Setoid X)) (D : Set X) :=
  ∃ a R, Largest A a R ∧
    (D = {x | Isolated R x} ∨ ∃ z, Marker A R z ∧ D = {x | Zero A x ∨ R x z})

theorem marker_inside (h : Ample B) (k : regional S)
    (t : Marker (answers '' S) (answers (forget xᶜ)) z) : z ≠ ⊥ ∧ z ≤ xᶜ := by
  refine ⟨mt (zero_test h k).mpr t.1,le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_)⟩
  have l : Isolated (answers (forget xᶜ)) (z ⊓ x) :=
    weak inf_le_right _ ⟨_,k xᶜ,rfl⟩ (isolated_bound.mpr le_rfl)
  exact (zero_test h k).mp (t.2 _ l (weak inf_le_left))

theorem marker_exists (h : Ample B) (k : regional S) (n : x ≠ ⊥) (m : Wide xᶜ) :
    ∃ z, Marker (answers '' S) (answers (forget xᶜ)) z := by
  obtain ⟨z,c,a,b,d,e⟩ := Profiles.divisible.mp m
  have l := le_sup_left.trans e.le
  have i := le_sup_right.trans e.le
  have g : Disjoint x z := le_compl_iff_disjoint_left.mp l
  have w : Wide zᶜ := (Profiles.divisible.mpr
    ⟨x,c,n,b,le_compl_iff_disjoint_left.mp i,rfl⟩).up (sup_le g.le_compl_right d.le_compl_left)
  refine ⟨z,mt (zero_test h k).mp a,fun y t v => (zero_test h k).mpr ?_⟩
  have b := (isolated_forget m).mp t
  rw [compl_compl] at b
  exact bot_unique ((le_inf b ((below_test k w).mp v)).trans g.le_bot)

theorem marked_cone (h : Ample B) (k : regional S)
    (t : Marker (answers '' S) (answers (forget xᶜ)) z) :
    {y | Zero (answers '' S) y ∨ answers (forget xᶜ) y z} = {y | y ≤ xᶜ} := by
  obtain ⟨n,l⟩ := marker_inside h k t
  ext y
  simp only [Set.mem_setOf_eq,zero_test h k,inside_fiber n l]
  constructor
  · rintro (rfl|⟨_,b⟩)
    · exact bot_le
    exact b
  exact fun b => (eq_or_ne y ⊥).imp_right (fun m => ⟨m,b⟩)

theorem plain_cone (x : B) :
    ∃ r : B, {y | Isolated (answers (forget xᶜ)) y} = {y | y ≤ r} := by
  by_cases a : Wide xᶜ
  · exact ⟨x,Set.ext fun y => by simp only [Set.mem_setOf_eq,isolated_forget a,compl_compl]⟩
  refine ⟨⊤,Set.ext fun y => ?_⟩
  rw [forget_zero.mpr a]
  exact iff_of_true (isolated_bound.mpr bot_le) le_top

theorem cone_iff (h : Ample B) (k : regional S) {D : Set B} :
    Cone (answers '' S) D ↔ ∃ r, D = {y | y ≤ r} := by
  constructor
  · rintro ⟨x,R,l,t⟩
    obtain rfl := (largest_test k).mp l
    rcases t with rfl|⟨z,m,rfl⟩
    · exact plain_cone x
    exact ⟨_,marked_cone h k m⟩
  rintro ⟨r,rfl⟩
  by_cases a : Wide rᶜ
  · exact ⟨r,_,maximum_test k _,.inl (Set.ext fun y => by
      simp only [Set.mem_setOf_eq,isolated_forget a,compl_compl])⟩
  by_cases n : rᶜ = ⊥
  · have e := compl_eq_bot.mp n
    refine ⟨r,_,maximum_test k _,.inl (Set.ext fun y => ?_)⟩
    rw [forget_zero.mpr a]
    exact iff_of_true (le_top.trans e.ge) (isolated_bound.mpr bot_le)
  have b : IsAtom rᶜ := by_contra fun g => a ⟨n,g⟩
  obtain ⟨z,l⟩ := marker_exists h k n (h.other b)
  refine ⟨_,_,maximum_test k rᶜ,.inr ⟨z,l,?_⟩⟩
  rw [marked_cone h k l,compl_compl]

def Entails {X : Type*} (A : Set (Setoid X)) (x y : X) :=
  ∀ D, Cone A D → y ∈ D → x ∈ D

theorem implication (h : Ample B) (k : regional S) :
    Entails (answers '' S) x y ↔ x ≤ y := by
  refine ⟨fun t => t _ ((cone_iff h k).mpr ⟨y,rfl⟩) le_rfl,fun l D b => ?_⟩
  obtain ⟨r,rfl⟩ := (cone_iff h k).mp b
  exact fun n => l.trans n

#print axioms marker_inside
#print axioms marker_exists
#print axioms marked_cone
#print axioms plain_cone
#print axioms cone_iff
#print axioms implication

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
