import GaloisForLFunctions.HTGeometry.Distinctions.ObservationLaws

/-!
# What is lost by testing only restrictions to subsets?

On injective restrictions there is exactly one operation outside
the laws natural for all maps. It distinguishes every point even
when all input observations are silent. Any nontrivial identification
restores naturality under every change of source.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Laws

open Records
universe u

variable {I X : Type u} {B : Set I} {F : Operation B}

abbrev discrete (B : Set I) : Operation B := fun X _ => Setoid.ker (id : X → X)

theorem discrete_restricts (B : Set I) : Restrictions (discrete B) := by
  intro X Y e j a
  exact Setoid.ext fun x y => (j.eq_iff).symm

theorem discrete_empty (B : Set I) : kernel (discrete B) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro D k
  have w : (⟨false⟩ : Two.{u}) = ⟨true⟩ := k
  cases w

theorem discrete_extra (B : Set I) : ¬ Natural (discrete B) := by
  intro h
  have e := h.zero
  rw [discrete_empty] at e
  exact e.elim

abbrev Three := ULift.{u} (Option Bool)

def left : Three.{u} := ⟨none⟩
def middle : Three.{u} := ⟨some false⟩
def right : Three.{u} := ⟨some true⟩

theorem lm : left.{u} ≠ middle.{u} := fun k => nomatch k
theorem mr : middle.{u} ≠ right.{u} := fun k => nomatch k
theorem lr : left.{u} ≠ right.{u} := fun k => nomatch k

def fork (B D E : Set I) : Family B Three.{u} :=
  bits B (fun x => match x.down with
    | none => D
    | some false => ∅
    | some true => E)

theorem fork_left (B D E : Set I) : diff (fork B D E) left middle = D := by
  rw [fork,diff_bits]
  change toggle D ∅ = D
  ext x; simp [mem_toggle]

theorem fork_right (B D E : Set I) : diff (fork B D E) middle right = E := by
  rw [fork,diff_bits]
  change toggle ∅ E = E
  ext x; simp [mem_toggle]

theorem fork_ends (B D E : Set I) : diff (fork B D E) left right = toggle D E :=
  diff_bits _ _ _ _

theorem Restrictions.add (h : Restrictions F) {D E : Set I} (d : D ∈ kernel F)
    (e : E ∈ kernel F) : toggle D E ∈ kernel F := by
  let a := fork B D E
  have i := (h.formula a _ _ lm).mpr (by rw [fork_left]; exact d)
  have j := (h.formula a _ _ mr).mpr (by rw [fork_right]; exact e)
  exact fork_ends B D E ▸ (h.formula a _ _ lr).mp ((F _ a).trans i j)

theorem Restrictions.natural (h : Restrictions F) (m : (kernel F).Nonempty) :
    Natural F := by
  obtain ⟨D,g⟩ := m
  have z := h.add g g
  rw [show toggle D D = ∅ from by ext x; simp [mem_toggle]] at z
  have w {X : Type u} (a : Family B X) (x y : X) :
      (F X a) x y ↔ diff a x y ∈ kernel F := by
    by_cases n : x = y
    · subst y
      rw [diff_self]
      exact iff_of_true ((F _ a).refl _) z
    exact h.formula a x y n
  intro X Y e a
  apply Setoid.ext
  intro x y
  exact (w _ _ _).trans (w a (e x) (e y)).symm

theorem restrictions_iff :
    Restrictions F ↔ Natural F ∨ F = discrete B := by
  constructor
  · intro h
    by_cases g : (kernel F).Nonempty
    · exact .inl (h.natural g)
    right
    funext X a
    apply Setoid.ext
    intro x y
    change (F X a) x y ↔ x = y
    exact ⟨fun k => by_contra fun n => g ⟨_,(h.formula a x y n).mp k⟩,
      by rintro rfl; exact (F X a).refl _⟩
  rintro (n|rfl)
  · exact n.restricts
  exact discrete_restricts B

#print axioms discrete_extra
#print axioms Restrictions.add
#print axioms Restrictions.natural
#print axioms restrictions_iff

end Laws

end GaloisForLFunctions.HTGeometry.Distinctions
