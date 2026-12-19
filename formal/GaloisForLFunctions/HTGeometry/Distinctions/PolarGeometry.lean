import GaloisForLFunctions.HTGeometry.Distinctions.DenseStatements
import GaloisForLFunctions.HTGeometry.ConstitutivePolarityRevision

/-!
# The polar geometry of arbitrary Boolean languages

Take the join of uncertainty in the order completion. Every
loss has such a support. The polar of any family consists of
exactly those losses supported on the complementary cut.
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

def extent (u : Loss B) := ⨆ x, principal (u.doubt x)

theorem extent_below : extent u ≤ principal r ↔ u ≤ forget r := by
  simp only [extent,iSup_le_iff,principal_le_principal,under_forget]

theorem extent_zero : extent u = ⊥ ↔ u = ⊥ := by
  simp only [extent,iSup_eq_bot,zero_iff,Loss.zero,exact_iff]

theorem extent_wide (k : u ≠ ⊥) : Wide (extent u) := by
  obtain ⟨x,n⟩ := changes k
  exact (respects_wide (wide.mp (uncertain_moves n))).up (le_iSup (fun z : B => principal (u.doubt z)) x)

theorem extent_forget (h : Wide r) : extent (forget r) = principal r := by
  obtain ⟨x,n⟩ := changes (wide.mpr h)
  refine le_antisymm (extent_below.mpr le_rfl) ?_
  exact le_iSup_of_le x (by rw [forget_cross n])

theorem orthogonal : u.Apart v ↔ Disjoint (extent u) (extent v) := by
  rw [Apart,extent,extent,iSup_disjoint_iff]
  simp only [disjoint_iSup_iff,disjoint]

def Exposed (u : Loss B) := u ≠ ⊥ ∧ ∃ v, v ≠ ⊥ ∧ u.Apart v

theorem exposed : Exposed u ↔ TwoSided (extent u) := by
  constructor
  · rintro ⟨n,v,m,h⟩
    exact ⟨extent_wide n,(extent_wide m).up (orthogonal.mp h).le_compl_left⟩
  rintro ⟨l,r⟩
  obtain ⟨x,h,k⟩ := sample r
  exact ⟨mt extent_zero.mpr l.1,forget x,wide.mpr h,orthogonal.mpr
    (Disjoint.mono le_rfl ((extent_forget h).le.trans k) disjoint_compl_right)⟩

def space (S : Set (Loss B)) : DedekindCut B := ⨆ u ∈ S, extent u

def cone (P : DedekindCut B) : Set (Loss B) := {u | extent u ≤ P}

def polar (S : Set (Loss B)) := constitutiveRulePolar Apart S

variable {S T : Set (Loss B)}

theorem inside (t : u ∈ S) : extent u ≤ space S :=
  le_iSup₂ (f := fun v (_ : v ∈ S) => extent v) u t

theorem covering : space S ≤ P ↔ S ⊆ cone P := by
  simp only [space,iSup_le_iff]
  exact ⟨fun h u => h u,fun h u k => h k⟩

theorem polar_eq (S : Set (Loss B)) : polar S = cone (space S)ᶜ := by
  ext v
  change (∀ u ∈ S, u.Apart v) ↔ extent v ≤ (space S)ᶜ
  rw [← le_compl_iff_le_compl,covering]
  exact ⟨fun h u k => (orthogonal.mp (h u k)).le_compl_right,
    fun h u k => orthogonal.mpr (le_compl_iff_disjoint_right.mp (h k))⟩

theorem fills (h : Wide P) : space (cone P) = P := by
  refine le_antisymm (covering.mpr fun _ a => a) ((wide_dense h).mpr fun x k l => ?_)
  exact (extent_forget k).ge.trans (inside (u := forget x) ((extent_forget k).le.trans l))

theorem cone_order (h : Wide P) : cone P ⊆ cone Q ↔ P ≤ Q := by
  rw [← covering,fills h]

theorem polar_cone (h : Wide P) : polar (cone P) = cone Pᶜ := by
  rw [polar_eq,fills h]

#print axioms extent_below
#print axioms extent_zero
#print axioms extent_wide
#print axioms extent_forget
#print axioms orthogonal
#print axioms exposed
#print axioms covering
#print axioms polar_eq
#print axioms fills
#print axioms cone_order
#print axioms polar_cone

end Cuts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
