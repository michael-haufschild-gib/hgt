import GaloisForLFunctions.HTGeometry.Distinctions.PolarGeometry

/-!
# All closed families of compatible losses

Besides the smallest and largest families the closed sets
are the two-sided cuts. The polar operation exchanges the
two sides. No completeness of the statements is assumed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Profiles

namespace Cuts

open DedekindCut

variable {P Q R : DedekindCut B}

variable {S T : Set (Loss B)} {p q : Core (DedekindCut B)}

def Active (S : Set (Loss B)) := ∃ u ∈ S, u ≠ ⊥

def Proper (S : Set (Loss B)) := Active S ∧ Active (polar S) ∧ polar (polar S) = S

theorem active_cone : Active (cone P) ↔ Wide P := by
  constructor
  · rintro ⟨u,t,n⟩
    exact (extent_wide n).up t
  intro k
  obtain ⟨x,h,l⟩ := sample k
  exact ⟨forget x,(extent_forget h).le.trans l,wide.mpr h⟩

theorem covers_zero (S : Set (Loss B)) : (⊥ : Loss B) ∈ polar S := by
  rw [polar_eq]
  exact (extent_zero.mpr rfl).le.trans bot_le

theorem inactive (h : ¬Active S) (z : (⊥ : Loss B) ∈ S) : S = {⊥} := by
  ext u
  exact ⟨fun k => show u = ⊥ from by_contra fun n => h ⟨u,k,n⟩,
    fun k => (Set.mem_singleton_iff.mp k).symm ▸ z⟩

theorem polar_zero : polar ({⊥} : Set (Loss B)) = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  rintro u v k
  rw [Set.mem_singleton_iff.mp k]
  exact orthogonal.mpr (by rw [extent_zero.mpr rfl]; exact disjoint_bot_left)

theorem polar_all : polar (Set.univ : Set (Loss B)) = {⊥} :=
  inactive (by
    rintro ⟨u,t,n⟩
    exact n (self_apart.mp (t _ (Set.mem_univ u)))) (covers_zero _)

theorem Proper.two (h : Proper S) : TwoSided (space S) := by
  obtain ⟨u,k,n⟩ := h.1
  have m := h.2.1
  rw [polar_eq,active_cone] at m
  exact ⟨(extent_wide n).up (inside k),m⟩

theorem Proper.identified (h : Proper S) : cone (space S) = S := by
  have a := h.2.2
  rwa [polar_eq S,polar_cone h.two.2,compl_compl] at a

theorem proper_cone (h : TwoSided P) : Proper (cone P) := by
  rw [Proper,polar_cone h.1,polar_cone h.2,compl_compl,active_cone,active_cone]
  exact ⟨h.1,h.2,rfl⟩

theorem all_closed :
    polar (polar S) = S ↔ S = {⊥} ∨ S = Set.univ ∨
      ∃ p : Core (DedekindCut B), S = cone p.val := by
  constructor
  · intro h
    by_cases k : Active S
    · by_cases l : Active (polar S)
      · have t : Proper S := ⟨k,l,h⟩
        exact .inr (.inr ⟨⟨_,t.two⟩,t.identified.symm⟩)
      exact .inr (.inl (h.symm.trans (by rw [inactive l (covers_zero S),polar_zero])))
    exact .inl (inactive k (h ▸ covers_zero _))
  rintro (rfl|rfl|⟨p,rfl⟩)
  · rw [polar_zero,polar_all]
  · rw [polar_all,polar_zero]
  exact (proper_cone p.property).2.2

def polarOrder (B : Type*) [BooleanAlgebra B] :
    Core (DedekindCut B) ≃o {S : Set (Loss B) // Proper S} where
  toFun p := ⟨_,proper_cone p.property⟩
  invFun S := ⟨_,S.property.two⟩
  left_inv p := Subtype.ext (fills p.property.1)
  right_inv S := Subtype.ext S.property.identified
  map_rel_iff' := by intro p q; exact cone_order p.property.1

#print axioms active_cone
#print axioms polar_zero
#print axioms polar_all
#print axioms Proper.two
#print axioms Proper.identified
#print axioms proper_cone
#print axioms all_closed
#print axioms polarOrder

end Cuts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
