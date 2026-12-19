import GaloisForLFunctions.HTGeometry.Distinctions.FiniteFamilyRecovery

/-!
# Atoms test recovery of infinite families

An atom belongs to the support iff it is lost. Testing
only atoms suffices whenever the joint uncertainty has an
atom in every nonzero region. In particular this holds for
arbitrary families in an atomic algebra.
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

variable {S T : Set (Loss B)}

theorem atom_erased (a : IsAtom x) :
    principal x ≤ extent u ↔ ¬u.Keeps x := by
  refine ⟨fun l k => a.1 (zero_iff.mp ((exact_below.mp (atom_exact a k)).eq_bot_of_le l)),
    fun k => erased_below ?_⟩
  exact (a.le_iff.mp (u.below x)).resolve_right (mt fixed_lower.mpr k)

def Diffuse (P : DedekindCut B) := ∀ x : B, IsAtom x → ¬principal x ≤ P

theorem diffuse_iff :
    Diffuse (common S) ↔ ∀ x : B, IsAtom x → ∃ u ∈ S, u.Keeps x := by
  constructor
  · intro h x a
    by_contra t
    exact h x a (below_common.mpr fun u b => (atom_erased a).mpr fun m => t ⟨u,b,m⟩)
  intro h x a t
  obtain ⟨u,k,b⟩ := h x a
  exact (atom_erased a).mp (t.trans (common_le k)) b

theorem no_common_atom (k : Recovers S) : Diffuse (common S) := by
  apply diffuse_iff.mpr
  intro x a
  obtain ⟨u,h,y,n,t,l⟩ := k x a.1
  exact ⟨u,h,(a.le_iff_eq n).mp t ▸ l⟩

theorem recovery_on_atoms [IsAtomic B] : Recovers S ↔ common S = ⊥ := by
  refine ⟨fun k => ?_,recover_zero⟩
  by_contra n
  obtain ⟨x,t,w⟩ := contains n
  obtain ⟨p,a,l⟩ := find_atom t
  exact no_common_atom k p a ((principal_le_principal.mpr l).trans w)

theorem atoms_suffice [IsAtomic B] :
    Recovers S ↔ ∀ x : B, IsAtom x → ∃ u ∈ S, u.Keeps x := by
  refine ⟨fun k => diffuse_iff.mp (no_common_atom k),fun k x n => ?_⟩
  obtain ⟨p,a,l⟩ := find_atom n
  obtain ⟨u,b,t⟩ := k p a
  exact ⟨u,b,p,a.1,l,t⟩

theorem extent_mono (l : u ≤ v) : extent u ≤ extent v := by
  apply from_above.mpr
  intro x t
  exact extent_below.mpr (l.trans (extent_below.mp t))

theorem diffuse_wide (h : Diffuse P) (n : P ≠ ⊥) (k : P ≤ principal x) : Wide x := by
  obtain ⟨z,t,l⟩ := contains n
  have a := principal_le_principal.mp (l.trans k)
  exact ⟨fun e => t (bot_unique (a.trans e.le)),fun b => h x b
    ((principal_le_principal.mpr ((b.le_iff_eq t).mp a).ge).trans l)⟩

theorem diffuse_cut (h : Diffuse P) (x : B) : P ⊓ principal x ≤ extent (forget x) := by
  by_cases n : P ⊓ principal x = ⊥
  · rw [n]; exact bot_le
  have m : Diffuse (P ⊓ principal x) := fun z a t => h z a (t.trans inf_le_left)
  rw [extent_forget (diffuse_wide m n inf_le_right)]
  exact inf_le_right

#print axioms atom_erased
#print axioms diffuse_iff
#print axioms no_common_atom
#print axioms recovery_on_atoms
#print axioms atoms_suffice
#print axioms extent_mono
#print axioms diffuse_wide
#print axioms diffuse_cut

end Cuts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
