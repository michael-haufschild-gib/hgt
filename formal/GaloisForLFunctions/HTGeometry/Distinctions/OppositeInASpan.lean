import GaloisForLFunctions.HTGeometry.Distinctions.SpansOfAnswers

/-!
# A test for comparison without the order

At each internal label in a span ask for another label
whose two spans towards the endpoints meet the original
two only at those endpoints. For a closed interval this
is exactly relative complementation. Incomparable ends
fail the test at their join.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Blocks

open Answers

variable {X Y : Type*} {H K : Set (Set B)} {D E : Set B} {a p q : B}

def Opposite {X : Type*} (H : Set (Set X)) (x y z w : X) :=
  w ∈ Span H x y ∧ w ≠ x ∧ w ≠ y ∧
  (∀ a, a ∈ Span H x z → a ∈ Span H x w → a = x) ∧
  (∀ a, a ∈ Span H y z → a ∈ Span H y w → a = y)

def Linked {X : Type*} (H : Set (Set X)) (x y : X) :=
  x ≠ y ∧ (∃ D ∈ H, x ∈ D ∧ y ∈ D) ∧
    ∀ z ∈ Span H x y, z ≠ x → z ≠ y → ∃ w, Opposite H x y z w

theorem Linked.symm {H : Set (Set X)} {x y : X} (l : Linked H x y) : Linked H y x := by
  obtain ⟨n,⟨D,m,a,b⟩,t⟩ := l
  refine ⟨n.symm,⟨_,m,b,a⟩,fun z h q p => ?_⟩
  rw [exchange] at h
  obtain ⟨w,c,i,j,u,v⟩ := t _ h p q
  exact ⟨w,by rw [exchange]; exact c,j,i,v,u⟩

theorem opposite_iff (k : Between H) (p : Wide x) (l : x < z) (r : z < y) :
    Opposite H x y z a ↔ z ⊓ a = x ∧ z ⊔ a = y := by
  have q := p.up l.le
  constructor
  · rintro ⟨m,e,f,c,d⟩
    obtain ⟨i,j⟩ := (k.span p (l.trans r)).mp m
    have h := lt_of_le_of_ne i e.symm
    have t := lt_of_le_of_ne j f
    have b := le_inf l.le i
    have s := sup_le r.le j
    exact ⟨c _ ((k.span p l).mpr ⟨b,inf_le_left⟩) ((k.span p h).mpr ⟨b,inf_le_right⟩),
      d _ (by rw [exchange]; exact (k.span q r).mpr ⟨le_sup_left,s⟩)
        (by rw [exchange]; exact (k.span (p.up i) t).mpr ⟨le_sup_right,s⟩)⟩
  rintro ⟨c,d⟩
  have h : x < a := lt_of_le_of_ne (c.ge.trans inf_le_right) fun t =>
    r.not_ge (d.ge.trans (sup_le le_rfl (t.ge.trans l.le)))
  have t : a < y := lt_of_le_of_ne (le_sup_right.trans d.le) fun e =>
    l.not_ge ((le_inf le_rfl (r.le.trans e.ge)).trans c.le)
  refine ⟨(k.span p (l.trans r)).mpr ⟨h.le,t.le⟩,h.ne',t.ne,?_,?_⟩
  · intro s i j
    obtain ⟨u,v⟩ := (k.span p l).mp i
    exact le_antisymm ((le_inf v ((k.span p h).mp j).2).trans c.le) u
  intro s i j
  rw [exchange] at i j
  obtain ⟨u,v⟩ := (k.span q r).mp i
  exact le_antisymm v (d.ge.trans (sup_le u ((k.span (p.up h.le) t).mp j).1))

theorem opposite_unique (k : Between H) (p : Wide x) (l : x < z) (r : z < y) :
    ∃! a, Opposite H x y z a := by
  have c : z ⊓ (x ⊔ y ⊓ zᶜ) = x := by
    rw [inf_sup_left,inf_eq_right.mpr l.le,← inf_assoc,inf_right_comm,inf_compl_eq_bot,
      bot_inf_eq,sup_bot_eq]
  have d : z ⊔ (x ⊔ y ⊓ zᶜ) = y := by
    rw [← sup_assoc,sup_eq_left.mpr l.le,sup_inf_left,sup_compl_eq_top,inf_top_eq,
      sup_eq_right.mpr r.le]
  refine ⟨_,(opposite_iff k p l r).mpr ⟨c,d⟩,fun b t => ?_⟩
  obtain ⟨i,j⟩ := (opposite_iff k p l r).mp t
  rw [inf_comm] at c i
  rw [sup_comm] at d j
  have u := i.trans c.symm
  have v := j.trans d.symm
  exact le_antisymm (le_of_inf_le_sup_le u.le v.le) (le_of_inf_le_sup_le u.ge v.ge)

theorem linked_of_lt (k : Between H) (p : Wide x) (l : x < y) : Linked H x y := by
  have a := bot_lt_iff_ne_bot.mpr p.1
  refine ⟨l.ne,⟨_,k.1 (interval a l.le (a.trans l) le_rfl l.ne),
    ⟨a,l.le⟩,⟨a.trans l,le_rfl⟩⟩,?_⟩
  intro z t i j
  obtain ⟨d,e⟩ := (k.span p l).mp t
  exact (opposite_unique k p (lt_of_le_of_ne d i.symm) (lt_of_le_of_ne e j)).exists

#print axioms Linked.symm
#print axioms opposite_iff
#print axioms opposite_unique
#print axioms linked_of_lt

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
