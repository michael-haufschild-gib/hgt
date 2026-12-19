import GaloisForLFunctions.HTGeometry.Distinctions.FreeRegions
import GaloisForLFunctions.HTGeometry.Distinctions.JointAnswers

/-!
# Joint recovery as a single common label

A statement can be mistaken for truth by a family of losses
exactly when its complement has no nonzero part expressible
by any of them. Consequently even the intersections of just
the truth classes recover the complete family test.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Feasible

variable {D E : Set B} {a p q m : B}

variable {S : Set (Loss B)}

theorem truth (u : Loss B) : full u = {x | Answers.answers u x ⊤} := by
  ext x
  rw [full_iff,Set.mem_setOf_eq,Answers.collision,u.keeps_top.eq]

theorem top (u : Loss B) : ⊤ ∈ full u := u.keeps_top.eq

theorem included (h : u ≤ v) : full u ⊆ full v :=
  fun x m => full_iff.mpr (top_unique ((full_iff.mp m).ge.trans (order.mp h x)))

theorem always_in : x ∈ full u ↔ u.must xᶜ = ⊥ := by
  rw [full_iff,must_compl,compl_eq_bot]

theorem singleton : full u = {⊤} ↔ u = ⊥ := by
  have e : full (⊥ : Loss B) = {⊤} := rfl
  rw [← e,determined]

theorem nontrivial : (full u).Nontrivial ↔ u ≠ ⊥ := by
  constructor
  · intro h e
    obtain ⟨x,t,n⟩ := h.exists_ne ⊤
    rw [singleton.mpr e] at t
    exact n t
  intro h
  by_contra g
  apply h
  apply singleton.mp
  exact Set.ext fun x => ⟨fun l => by_contra fun n => g ⟨x,l,⊤,top u,n⟩,
    by rintro rfl; exact top _⟩

theorem common : Recovers S ↔ ∀ x, (∀ u ∈ S, x ∈ full u) → x = ⊤ := by
  rw [recovery_iff]
  refine ⟨fun h x t => compl_eq_bot.mp (h _ fun u m => always_in.mp (t u m)),?_⟩
  intro h x t
  exact compl_eq_top.mp (h xᶜ fun u m => always_in.mpr (by rw [compl_compl]; exact t u m))

theorem intersection : Recovers S ↔ ⋂₀ (full '' S) = {⊤} := by
  rw [common]
  constructor
  · intro h
    ext x
    exact ⟨fun l => h x fun u t => l _ ⟨_,t,rfl⟩,by rintro rfl _ ⟨u,_,rfl⟩; exact top u⟩
  intro e x t
  have a : x ∈ ⋂₀ (full '' S) := by rintro _ ⟨u,m,rfl⟩; exact t _ m
  rw [e] at a
  exact a

theorem compatible : u.Apart v ↔ full u ∩ full v = {⊤} := by
  rw [← recovery,intersection,Set.image_insert_eq,Set.image_singleton,
    Set.sInter_insert,Set.sInter_singleton]

theorem observation : Answers.Separates (Answers.answers '' S) ↔
    ⋂₀ (full '' S) = {⊤} :=
  Answers.joint.trans intersection

#print axioms truth
#print axioms included
#print axioms singleton
#print axioms nontrivial
#print axioms common
#print axioms intersection
#print axioms compatible
#print axioms observation

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
