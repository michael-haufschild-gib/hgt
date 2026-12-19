import GaloisForLFunctions.HTGeometry.Distinctions.EvidencePartitions
import GaloisForLFunctions.HTGeometry.Distinctions.OrderMaps

/-!
# Families realizing prescribed blocks

Every nonempty subset occurs as an answer class if and only if
every star admits all traces. The ability to isolate a single
reported position restricts any free record to a star.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Blocks

variable {E X : Type*} {D : Set (Setoid X)} {s t : Setoid X} {A B : Set X} {x y : X}

def cell (s : Setoid X) (x : X) : Set X := {y | s x y}

theorem self (s : Setoid X) (x : X) : x ∈ cell s x := s.refl _

theorem cell_eq (k : s x y) : cell s x = cell s y := Set.ext fun _ =>
  ⟨fun l => s.trans (s.symm k) l,fun l => s.trans k l⟩

theorem meet (u : x ∈ cell s y) {z : X} (v : x ∈ cell s z) : cell s y = cell s z :=
  cell_eq (s.trans u (s.symm v))

theorem test_yes (i : x ∈ A) : cell (questionOf A) x = A :=
  Set.ext fun _ => (asks _ _ _).trans ⟨fun k => k.mp i,fun j => iff_of_true i j⟩

theorem test_no (i : x ∉ A) : cell (questionOf A) x = Aᶜ :=
  Set.ext fun _ => (asks _ _ _).trans ⟨fun k t => i (k.mpr t),fun j => iff_of_false i j⟩

theorem cell_full : cell s x = Set.univ ↔ s = ⊤ := by
  refine ⟨fun k => silent_iff_top.mpr fun a b => ?_,by rintro rfl; rfl⟩
  exact s.trans (s.symm (show a ∈ cell s x by rw [k]; trivial))
    (show b ∈ cell s x by rw [k]; trivial)

theorem narrow_cell (h : Narrow s) (x : X) : s = questionOf (cell s x) := by
  apply Setoid.ext
  intro y z
  rw [asks]
  exact Maps.narrow_triangle h x y z

theorem singleton_class (x : X) : cell (questionOf {x}) x = {x} := test_yes rfl

theorem cell_of_others (k : cell s y = ({x} : Set X)ᶜ) : s = questionOf {x} := by
  have i (z : X) : s y z ↔ z ≠ x := Set.ext_iff.mp k z
  have f (z : X) : s x z ↔ z = x := by
    refine ⟨fun m => by_contra fun n => ?_,by rintro rfl; exact s.refl _⟩
    exact (i x).mp (s.trans ((i z).mpr n) (s.symm m)) rfl
  apply Setoid.ext
  intro a b
  rw [asks,Set.mem_singleton_iff,Set.mem_singleton_iff]
  by_cases u : a = x
  · subst a; rw [f]; tauto
  by_cases v : b = x
  · subst b; exact iff_of_false (fun m => u ((f _).mp (s.symm m))) (fun m => u (m.mpr rfl))
  exact iff_of_true (s.trans (s.symm ((i a).mpr u)) ((i b).mpr v)) (iff_of_false u v)

/-- Membership of a nonempty subset as a block of an experiment. -/
def Has (s : Setoid X) (A : Set X) := ∃ x, cell s x = A

def Full (D : Set (Setoid X)) := ∀ A : Set X, A.Nonempty → ∃ s ∈ D, Has s A

def Simple (D : Set (Setoid X)) := ∀ ⦃s⦄, s ∈ D → ∀ ⦃t⦄, t ∈ D →
  ∀ x, cell s x = cell t x → s = t

theorem Full.at_point (h : Full D) (i : x ∈ A) : ∃ r ∈ D, cell r x = A := by
  obtain ⟨r,u,y,w⟩ := h A ⟨x,i⟩
  exact ⟨r,u,(cell_eq (s := r) (x := y) (y := x) (show x ∈ cell r y by rwa [w])).symm.trans w⟩

theorem Full.star [Nontrivial X] (h : Full D) (x : X) : questionOf {x} ∈ D := by
  obtain ⟨y,n⟩ := exists_ne x
  obtain ⟨s,k,j⟩ := h.at_point (x := y) (A := ({x} : Set X)ᶜ) n
  exact cell_of_others j ▸ k

theorem Simple.eq (h : Simple D) (i : s ∈ D) (j : t ∈ D) (a : Has s A) (b : Has t A) :
    s = t := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,w⟩ := b
  have m : t y x := (show x ∈ cell t y by rw [w]; exact self _ _)
  exact h i j x (w.symm.trans (cell_eq m))

variable (e : E ≃ Slot X)

def rows (D : Set (Setoid X)) := apart e '' D

def experiments (C : Set (Set E)) := {r | apart e r ∈ C}

theorem rows_iff {a : Set E} : a ∈ rows e D ↔ ∃ s ∈ D, apart e s = a := Iff.rfl

theorem experiments_rows (D : Set (Setoid X)) : experiments e (rows e D) = D := by
  ext r
  exact ⟨by rintro ⟨s,k,w⟩; exact apart_injective e w ▸ k,fun k => ⟨_,k,rfl⟩⟩

theorem cell_at (s : Setoid X) (x : X) :
    (side e x (apart e s))ᶜ = cell s x := by
  ext y
  by_cases n : x = y
  · subst y; exact iff_of_true (off e _ _) (self _ _)
  rw [Set.mem_compl_iff,mem_side e n,apart_at,not_not]
  exact Iff.rfl

theorem same_trace (x : X) (s t : Setoid X) :
    (∀ d ∈ node e x, d ∈ apart e s ↔ d ∈ apart e t) ↔ cell s x = cell t x := by
  constructor
  · intro w
    rw [← cell_at e s,← cell_at e t]
    apply congrArg (fun S : Set X => Sᶜ)
    ext y
    by_cases n : x = y
    · subst y; exact iff_of_false (off e _ _) (off e _ _)
    rw [mem_side e n,mem_side e n]
    exact w _ ((link_node e n x).mpr (.inl rfl))
  intro m d u
  obtain ⟨y,n,rfl⟩ := link_from e u
  rw [apart_at,apart_at]
  exact not_congr (Set.ext_iff.mp m y)

theorem free_on (h : Full D) (x : X) :
    Function.Surjective (trace (C := rows e D) (node e x)) := by
  intro T
  let a := {d : E | ∃ u : d ∈ node e x, (⟨d,u⟩ : node e x) ∈ T}
  obtain ⟨r,i,k⟩ := h.at_point (A := (side e x a)ᶜ) (x := x) (off e x a)
  refine ⟨⟨apart e r,r,i,rfl⟩,?_⟩
  ext d
  have b : d.val ∈ a ↔ d ∈ T := ⟨fun ⟨_,l⟩ => l,fun l => ⟨d.property,l⟩⟩
  change d.val ∈ apart e r ↔ d ∈ T
  have w : side e x (apart e r) = side e x a :=
    compl_injective ((cell_at e r x).trans k)
  rw [← b,← fits e x a d.val d.property,← w]
  exact (fits e x (apart e r) d.val d.property).symm

#print axioms cell_of_others
#print axioms Full.at_point
#print axioms Full.star
#print axioms Simple.eq
#print axioms experiments_rows
#print axioms cell_at
#print axioms same_trace
#print axioms free_on

end Blocks

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
