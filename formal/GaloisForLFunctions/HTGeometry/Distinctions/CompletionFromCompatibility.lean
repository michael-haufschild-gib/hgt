import GaloisForLFunctions.HTGeometry.Distinctions.TransportOfPolars
import GaloisForLFunctions.HTGeometry.Distinctions.CompatibilityReconstruction

/-!
# What recovery remembers without completeness

The binary recovery relation determines the order completion
and the precise support of every loss having a nonzero partner.
Every bijection respecting these data is a symmetry.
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

variable {f : Loss B ≃ Loss C}

def Acts (f : Loss B ≃ Loss C) (i : DedekindCut B ≃o DedekindCut C) :=
  ∀ u : Loss B, Exposed u → i (extent u) = extent (f u)

theorem Symmetry.compare (h : Symmetry f) (u : Loss B) (p : Core (DedekindCut B)) :
    extent (f u) ≤ (h.regions p).val ↔ extent u ≤ p.val := by
  change f u ∈ cone (h.regions p).val ↔ u ∈ cone p.val
  rw [h.image]
  exact ⟨fun ⟨v,t,e⟩ => f.injective e ▸ t,fun t => ⟨u,t,rfl⟩⟩

theorem Symmetry.fixed_support (h : Symmetry f) (k : Exposed u) :
    (h.regions ⟨_,exposed.mp k⟩).val = extent (f u) := by
  refine le_antisymm ?_ ((h.compare u _).mpr le_rfl)
  obtain ⟨p,t⟩ := h.regions.surjective ⟨_,exposed.mp ((h.visible _).mpr k)⟩
  have b : (h.regions p).val = extent (f u) := congrArg Subtype.val t
  exact (show (h.regions ⟨_,exposed.mp k⟩).val ≤ (h.regions p).val from
    h.regions.monotone (show (⟨_,exposed.mp k⟩ : Core (DedekindCut B)) ≤ p from
      (h.compare u p).mp b.ge)).trans b.le

variable {i j : DedekindCut B ≃o DedekindCut C}

theorem Acts.compare (hi : Acts f i) (hj : Acts f j) (p : Core (DedekindCut B)) :
    i p.val ≤ j p.val := by
  apply i.symm.le_iff_le.mp
  rw [i.symm_apply_apply]
  apply (wide_dense p.property.1).mpr
  intro x w t
  have g : Exposed (forget x) := exposed.mpr (by
    rw [extent_forget w]
    exact ⟨respects_wide w,p.property.2.up (compl_le_compl t)⟩)
  rw [i.le_symm_apply,← extent_forget w,hi _ g,← hj _ g,extent_forget w]
  exact j.monotone t

theorem Symmetry.completion (h : Symmetry f) (b : Rich B) :
    ∃! i : DedekindCut B ≃o DedekindCut C, Acts f i := by
  have a := rich_completion.mpr b
  have k : Acts f (h.dual.lift a) := fun u t =>
    (h.dual.acts a ⟨_,exposed.mp t⟩).trans (h.fixed_support t)
  exact ⟨_,k,fun _ l => core_unique a fun p => le_antisymm (l.compare k p) (k.compare l p)⟩

theorem apart :
    u.Apart v ↔ u = ⊥ ∨ v = ⊥ ∨ Exposed u ∧ Exposed v ∧ Disjoint (extent u) (extent v) := by
  constructor
  · intro t
    by_cases a : u = ⊥
    · exact .inl a
    by_cases b : v = ⊥
    · exact .inr (.inl b)
    exact .inr (.inr ⟨⟨a,_,b,t⟩,⟨b,_,a,t.symm⟩,orthogonal.mp t⟩)
  rw [orthogonal]
  rintro (a|a|⟨_,_,d⟩)
  · rw [extent_zero.mpr a]; exact disjoint_bot_left
  · rw [extent_zero.mpr a]; exact disjoint_bot_right
  exact d

theorem classify (b : Rich B) :
    Symmetry f ↔ (∀ u, f u = ⊥ ↔ u = ⊥) ∧ (∀ u, Exposed (f u) ↔ Exposed u) ∧
      ∃! i : DedekindCut B ≃o DedekindCut C, Acts f i := by
  refine ⟨fun h => ⟨h.zero,h.visible,h.completion b⟩,?_⟩
  rintro ⟨z,a,i,k,_⟩ u v
  rw [apart,apart,z,z,a,a]
  by_cases l : Exposed u
  · by_cases m : Exposed v
    · rw [← k _ l,← k _ m,← le_compl_iff_disjoint_right,← map_not,i.le_iff_le,
        le_compl_iff_disjoint_right]
    simp only [m,false_and,and_false]
  simp only [l,false_and]

#print axioms Symmetry.compare
#print axioms Symmetry.fixed_support
#print axioms Acts.compare
#print axioms Symmetry.completion
#print axioms apart
#print axioms classify

end Cuts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
