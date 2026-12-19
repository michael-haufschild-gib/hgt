import GaloisForLFunctions.HTGeometry.Distinctions.ObservationLaws
import GaloisForLFunctions.HTGeometry.Distinctions.CutTests
import Mathlib.Order.Atoms

/-!
# The bottom and top of the order of observations

The order is by coarsening. Its atoms are the least losses of
identity. Its coatoms are exactly the first visible distinctions.
The underlying set can have arbitrary cardinality.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

variable {X Y : Type*} {s t : Setoid X}

/-- All answers identified. -/
theorem silent_iff_top : s = ⊤ ↔ ∀ x y, s x y := by
  refine ⟨by rintro rfl x y; exact trivial,fun h => ?_⟩
  exact Setoid.ext fun x y => iff_of_true (h x y) trivial

theorem visible : s ≠ ⊤ ↔ ∃ x y, ¬s x y := by
  simp only [Ne,silent_iff_top,not_forall]

theorem exact_iff_bot : s = ⊥ ↔ ∀ x y, s x y → x = y := by
  refine ⟨by rintro rfl x y e; exact e,fun h => ?_⟩
  exact le_antisymm (Setoid.le_def.mpr fun {_ _} k => h _ _ k) bot_le

theorem loss : s ≠ ⊥ ↔ ∃ x y, x ≠ y ∧ s x y := by
  constructor
  · intro n
    by_contra k
    exact n (exact_iff_bot.mpr fun x y i => by_contra fun d => k ⟨x,y,d,i⟩)
  rintro ⟨x,y,n,h⟩ g
  exact n (exact_iff_bot.mp g _ _ h)

abbrev questionOf (S : Set X) := Setoid.ker (question S)

theorem asks (S : Set X) (x y : X) :
    questionOf S x y ↔ (x ∈ S ↔ y ∈ S) := eq_iff_iff

theorem narrow_question (S : Set X) : Narrow (questionOf S) := by
  intro x y z
  rw [asks,asks,asks]
  tauto

theorem recognizes (s : Setoid X) (x : X) : s ≤ questionOf {y | s x y} :=
  Setoid.le_def.mpr fun {_ _} h => (asks _ _ _).mpr
    ⟨fun i => s.trans i h,fun j => s.trans j (s.symm h)⟩

theorem separates {x y : X} (n : ¬s x y) :
    ¬questionOf {z | s x z} x y := fun h => n ((asks _ _ _).mp h |>.mp (s.refl _))

theorem proper_above (h : Narrow s) (i : s ≤ t) (k : t ≠ ⊤) : t = s := by
  obtain ⟨a,b,z⟩ := visible.mp k
  have n : ¬ s a b := fun e => z (i e)
  have two (x) : s x a ∨ s x b := by
    have l := h x a b
    exact l.imp_right fun p => p.resolve_left n
  apply le_antisymm _ i
  apply Setoid.le_def.mpr
  intro x y m
  rcases two x with u|u <;> rcases two y with v|v
  · exact s.trans u (s.symm v)
  · exact (z (t.trans (t.symm (i u)) (t.trans m (i v)))).elim
  · exact (z (t.trans (t.symm (i v)) (t.trans (t.symm m) (i u)))).elim
  exact s.trans u (s.symm v)

theorem coatom_iff : IsCoatom s ↔ s ≠ ⊤ ∧ Narrow s := by
  constructor
  · intro h
    obtain ⟨x,y,k⟩ := visible.mp h.1
    have i := recognizes s x
    have n : questionOf {z | s x z} ≠ ⊤ := visible.mpr ⟨x,y,separates k⟩
    have w : s = questionOf {z | s x z} :=
      by_contra fun b => n (h.2 _ (lt_of_le_of_ne i b))
    exact ⟨h.1,w.symm ▸ narrow_question _⟩
  rintro ⟨n,h⟩
  exact ⟨n,fun _ l => by_contra fun m => l.ne (proper_above h l.le m).symm⟩

theorem coatom_ker (f : X → Y) : IsCoatom (Setoid.ker f) ↔ First f := by
  have k : Setoid.ker f = ⊤ ↔ Silent f := silent_iff_top.trans silent_iff.symm
  rw [coatom_iff,narrow_ker,Ne,k]
  exact ⟨fun h => h.2.resolve_left h.1,fun g => ⟨g.1,.inr g⟩⟩

theorem top_or_coatom : s = ⊤ ∨ IsCoatom s ↔ Narrow s := by
  rw [coatom_iff]
  by_cases n : s = ⊤
  · subst s; exact iff_of_true (.inl rfl) (fun _ _ _ => .inl trivial)
  exact ⟨fun k => (k.resolve_left n).2,fun h => .inr ⟨n,h⟩⟩

theorem narrow_iff : Narrow s ↔ ∃ S, questionOf S = s := by
  refine ⟨fun h => ?_,?_⟩
  · by_cases k : s = ⊤
    · refine ⟨∅,?_⟩
      rw [k]
      exact silent_iff_top.mpr fun _ _ => rfl
    obtain ⟨x,y,n⟩ := visible.mp k
    exact ⟨_,proper_above h (recognizes s x) (visible.mpr ⟨x,y,separates n⟩)⟩
  rintro ⟨S,rfl⟩
  exact narrow_question S

abbrev collapse (a : Slot X) : Setoid X :=
  ⟨fun x y => x = y ∨ x ∈ a.val ∧ y ∈ a.val,fun _ => .inl rfl,
    fun h => h.elim (fun e => .inl e.symm) (fun k => .inr k.symm),
    by
      rintro x y z (rfl|g) (rfl|v)
      · exact .inl rfl
      · exact .inr v
      · exact .inr g
      exact .inr ⟨g.1,v.2⟩⟩

theorem collapse_le {x y : X} (n : x ≠ y) : collapse (duo n) ≤ s ↔ s x y := by
  constructor
  · intro h; exact h (.inr ⟨.inl rfl,.inr rfl⟩)
  intro h
  apply Setoid.le_def.mpr
  rintro z w (rfl|⟨i,j⟩)
  · exact s.refl _
  change z ∈ ({x,y} : Set X) at i
  change w ∈ ({x,y} : Set X) at j
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at i j
  rcases i with rfl|rfl <;> rcases j with rfl|rfl
  · exact s.refl _
  · exact h
  · exact s.symm h
  exact s.refl _

theorem collapse_ne (a : Slot X) : collapse a ≠ ⊥ := by
  apply slot_induction _ a
  intro x y n
  exact loss.mpr ⟨x,y,n,(collapse_le n).mp le_rfl⟩

theorem atom_collapse (a : Slot X) : IsAtom (collapse a) := by
  refine ⟨collapse_ne a,fun r h => ?_⟩
  by_contra m
  obtain ⟨x,y,n,k⟩ := loss.mp m
  have l := (h.le k).resolve_left n
  have w : duo n = a := Subtype.ext (two_in (a := a) n l.1 l.2).symm
  exact h.not_ge (w ▸ (collapse_le n).mpr k)

theorem atom_iff : IsAtom s ↔ ∃ a : Slot X, collapse a = s := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨x,y,n,k⟩ := loss.mp h.1
    refine ⟨duo n,by_contra fun m => ?_⟩
    exact collapse_ne _ (h.2 _ (lt_of_le_of_ne ((collapse_le n).mpr k) m))
  rintro ⟨a,rfl⟩
  exact atom_collapse _

theorem collapse_injective : Function.Injective (collapse (X := X)) := by
  intro a b h
  obtain ⟨x,y,n,e⟩ := Set.ncard_eq_two.mp a.property
  have k : collapse (duo n) ≤ collapse b := by rw [show duo n = a from Subtype.ext e.symm,h]
  have w := ((collapse_le n).mp k).resolve_left n
  exact Subtype.ext (e.trans (two_in (a := b) n w.1 w.2).symm)

def losses (X : Type*) : Slot X ≃ {r : Setoid X // IsAtom r} :=
  Equiv.ofBijective (fun a => ⟨collapse a,atom_collapse a⟩)
    ⟨fun _ _ k => collapse_injective (congrArg Subtype.val k),by
      intro r
      obtain ⟨a,h⟩ := atom_iff.mp r.property
      exact ⟨a,Subtype.ext h⟩⟩

#print axioms coatom_iff
#print axioms coatom_ker
#print axioms narrow_iff
#print axioms collapse_le
#print axioms atom_iff
#print axioms collapse_injective
#print axioms losses

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
