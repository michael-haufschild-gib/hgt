import GaloisForLFunctions.HTGeometry.Distinctions.TableReconstruction

/-!
# What the inclusion of unary tests means

Inclusion in a regional test detects support exactly. Thus
the minimal nonconstant predicates in the full table identify precisely the elementary losses. The
regional test itself recovers the region which names it.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

theorem subset (h : Ample B) : yes u ⊆ yes v ↔ full u ⊆ full v := by
  refine ⟨fun k x g => ?_,fun t i a => t a⟩
  by_cases n : x = ⊤
  · subst x; exact top v
  by_cases m : x = ⊥
  · subst x
    rw [full_iff,v.keeps_bot.eq]
    rwa [full_iff,u.keeps_bot.eq] at g
  by_cases a : IsAtom x
  · have f : yes v = Set.univ := Set.Subset.antisymm (fun _ _ => Set.mem_univ _)
      (((all_true h).mpr ((on_atom a).mp g)).ge.trans k)
    exact (on_atom a).mpr ((all_true h).mp f)
  exact k (show (⟨x,⟨m,a⟩,n⟩ : Item B) ∈ yes u from g)

theorem support_iff : u ≤ forget r ↔ ∀ x ∈ full u, rᶜ ≤ x := by
  constructor
  · intro t x g
    by_cases n : x = ⊤
    · exact le_top.trans n.ge
    exact ((regional_reading n).mp (included t g)).le
  intro h
  apply under_forget.mpr
  intro x
  have a := h _ (hit u x)
  have b := h _ (hit u xᶜ)
  rw [doubt_neg] at b
  have c := le_inf a b
  rw [← sup_inf_right,inf_compl_eq_bot,bot_sup_eq] at c
  exact compl_le_compl_iff_le.mp c

theorem supported (h : Ample B) : yes u ⊆ yes (forget r) ↔ u ≤ forget r := by
  rw [subset h]
  exact ⟨fun t => support_iff.mpr fun _ g => support_iff.mp le_rfl _ (t g),included⟩

theorem regional_order (h : Ample B) (i j : Item B) :
    yes (forget i.val) ⊆ yes (forget j.val) ↔ i ≤ j :=
  (supported h).trans i.property.1.le

theorem bounds_reading (_h : Ample B) (d : u ≠ forget ⊤) :
    u ≤ forget r ↔ ∀ i ∈ yes u, rᶜ ≤ i.val := by
  refine ⟨fun t _ a => support_iff.mp t _ a,fun b => support_iff.mpr ?_⟩
  intro x g
  by_cases n : x = ⊤
  · exact le_top.trans n.ge
  have m : x ≠ ⊥ := by
    rintro rfl
    exact n (u.keeps_bot.eq.symm.trans (full_iff.mp g))
  have a : ¬ IsAtom x := fun l => d ((on_atom l).mp g)
  exact b ⟨x,⟨m,a⟩,n⟩ g

theorem not_total (i : Item B) : forget i.val ≠ forget ⊤ :=
  fun e => i.property.2 (i.property.1.identity (i.property.1.up le_top) e)

theorem lower (i : Item B) :
    IsGLB (Subtype.val '' yes (forget i.val)) i.valᶜ := by
  have h : Ample B := ⟨_,i.property⟩
  constructor
  · rintro _ ⟨a,t,rfl⟩
    exact support_iff.mp le_rfl _ t
  intro z t
  have g : forget i.val ≤ forget zᶜ := (bounds_reading h (not_total i)).mpr
    fun a l => by rw [compl_compl]; exact t ⟨_,l,rfl⟩
  exact le_compl_iff_le_compl.mpr (i.property.1.le.mp g)

theorem minimal (h : Ample B) : IsAtom u ↔ yes u ≠ ∅ ∧
    ∀ v, yes v ⊆ yes u → yes v ≠ ∅ → v = u := by
  constructor
  · intro t
    obtain ⟨r,g,_⟩ := unique_region t
    subst u
    exact ⟨mt (all_false h).mp t.1,fun _ p n =>
      (t.le_iff_eq (mt (all_false h).mpr n)).mp ((supported h).mp p)⟩
  rintro ⟨n,t⟩
  refine ⟨mt (all_false h).mpr n,fun v g => by_contra fun d => ?_⟩
  exact g.ne (t v ((subset h).mpr (included g.le)) (mt (all_false h).mp d))

#print axioms subset
#print axioms support_iff
#print axioms supported
#print axioms regional_order
#print axioms bounds_reading
#print axioms lower
#print axioms minimal

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
