import GaloisForLFunctions.HTGeometry.Distinctions.ShatteringCount

/-!
# Simultaneous coordinates for all erasure tests

When all local detectors can be isolated, there is a single
system of coordinates diagonalising every test for invisibility.
Every possible upward family is realised, and every discrepancy
has a unique additive decomposition into pure contributions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

def reconstruct (h : Independent C) (g : Set I → R) : Set I → R := (interpolate h g).choose

theorem reconstructs (h : Independent C) (g : Set I → R) :
    Supported C (reconstruct h g) ∧ ∀ A ∈ shattered C, moment (reconstruct h g) A = g A :=
  (interpolate h g).choose_spec.1

theorem reconstructed (h : Independent C) (s : Supported C w) :
    reconstruct h (moment w) = w :=
  moment_ext (reconstructs h _).1 s (reconstructs h _).2

theorem detects_reconstructed (h : Independent C) (g : Set I → R) :
    Detects entry (reconstruct h g) B ↔ ∃ A ∈ shattered C, A ⊆ B ∧ g A ≠ 0 := by
  have t := reconstructs h g
  rw [moment_test t.1]
  exact ⟨fun ⟨A,k,l,n⟩ => ⟨A,k,l,by rwa [← t.2 A k]⟩,
    fun ⟨A,k,l,n⟩ => ⟨A,k,l,by rwa [t.2 A k]⟩⟩

def component (h : Independent C) (A : Set I) (r : R) :=
  reconstruct h (fun B => if B = A then r else 0)

theorem component_moment (h : Independent C) (r : R) (A : Set I) (b : B ∈ shattered C) :
    moment (component h A r) B = if B = A then r else 0 :=
  (reconstructs h _).2 _ b

theorem component_response (h : Independent C) {r : R} :
    Detects entry (component h A r) B ↔ A ∈ shattered C ∧ A ⊆ B ∧ r ≠ 0 := by
  rw [component,detects_reconstructed]
  constructor
  · rintro ⟨D,d,l,t⟩
    have e : D = A := by_contra fun n => t (if_neg n)
    subst D
    rw [if_pos rfl] at t
    exact ⟨d,l,t⟩
  rintro ⟨i,l,n⟩
  exact ⟨A,i,l,by rwa [if_pos rfl]⟩

theorem moment_many {J : Type*} [Fintype J] (g : J → Set I → R) (A : Set I) :
    moment (fun x => ∑ i, g i x) A = ∑ i, moment (g i) A := by
  unfold moment total
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases b : x ∈ block entry A ∅
  · simp only [if_pos b]
  simp only [if_neg b,Finset.sum_const_zero]

theorem expansion (h : Independent C) (s : Supported C w) :
    (fun T => ∑ A : shattered C, component h A.val (moment w A.val) T) = w := by
  apply moment_ext _ s
  · intro B b
    rw [moment_many]
    rw [Finset.sum_eq_single (⟨B,b⟩ : shattered C)]
    · exact (component_moment h _ _ b).trans (if_pos rfl)
    · intro D _ n
      exact (component_moment h _ _ b).trans (if_neg (fun e => n (Subtype.ext e.symm)))
    exact fun n => (n (Finset.mem_univ _)).elim
  exact fun T n => Finset.sum_eq_zero fun A _ => (reconstructs h _).1 T n

def upward (H : Set (Set I)) := {B | ∃ A ∈ H, A ⊆ B}

theorem profile (h : Independent C) [Nontrivial R] :
    (∃ w : Set I → R, Supported C w ∧ ∀ B, Detects entry w B ↔ B ∈ H) ↔
      H = upward (H ∩ shattered C) := by
  constructor
  · rintro ⟨w,t,e⟩
    ext B
    rw [← e B]
    constructor
    · intro v
      obtain ⟨A,l,_,i⟩ := v.reduce
      exact ⟨A,⟨(e _).mp i.1,supported_shatters t i⟩,l⟩
    rintro ⟨A,⟨g,_⟩,u⟩
    exact ((e _).mpr g).mono u
  intro e
  obtain ⟨r,n⟩ := exists_ne (0 : R)
  let g (A : Set I) := if A ∈ H then r else 0
  refine ⟨_,(reconstructs h g).1,fun B => ?_⟩
  rw [detects_reconstructed]
  constructor
  · rintro ⟨A,k,u,x⟩
    have i : A ∈ H := by_contra fun t => x (if_neg t)
    exact (Set.ext_iff.mp e B).mpr ⟨A,⟨i,k⟩,u⟩
  intro t
  obtain ⟨A,⟨i,k⟩,u⟩ := (Set.ext_iff.mp e B).mp t
  exact ⟨A,k,u,by unfold g; rw [if_pos i]; exact n⟩

#print axioms reconstructed
#print axioms detects_reconstructed
#print axioms component_response
#print axioms moment_many
#print axioms expansion
#print axioms profile

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
