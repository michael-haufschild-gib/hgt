import GaloisForLFunctions.HTGeometry.Distinctions.MarginalAgreement

/-!
# Moving a population to admissible answers

A selection of records preserving the observed answers can be applied
to every population at once. On a shattered set of places, every
abstract measurement table on its subsets is individually realisable
by a population supported on the actual records.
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

def send (f : Set I → Set I) (w : Set I → R) (T : Set I) :=
  ∑ S, if f S = T then w S else 0

theorem send_total (f : Set I → Set I) (w : Set I → R) (H : Set (Set I)) :
    total (send f w) H = total w (f ⁻¹' H) := by
  have t (T : Set I) : (if T ∈ H then send f w T else 0) =
      ∑ S, if f S = T then (if f S ∈ H then w S else 0) else 0 := by
    unfold send
    by_cases k : T ∈ H
    · rw [if_pos k]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases e : f S = T
      · subst T; rw [if_pos k]
      rw [if_neg e,if_neg e]
    rw [if_neg k]
    symm
    apply Finset.sum_eq_zero
    intro S _
    by_cases e : f S = T
    · subst T; simp only [if_neg k,ite_self]
    rw [if_neg e]
  unfold total
  simp only [t]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,Set.mem_preimage]

theorem send_supported {f : Set I → Set I} (s : Supported C w) (p : ∀ S ∈ C, f S ∈ H) :
    Supported H (send f w) := by
  intro T n
  apply Finset.sum_eq_zero
  intro S _
  split
  · next e => exact s S fun t => n (e ▸ p S t)
  rfl

theorem send_agree {f : Set I → Set I} (k : ∀ S, f S ∈ block entry A S)
    (w : Set I → R) : Agree (send f w) w A := by
  intro S
  rw [send_total]
  exact congrArg (total w) (Set.ext fun T =>
    (readable_block Set.Subset.rfl entry S _ _ (k T)).symm)

theorem project (s : A ∈ shattered C) (w : Set I → R) :
    ∃ v, Supported C v ∧ Agree v w A := by
  choose f p t using s
  exact ⟨_,send_supported (all_supported w) (fun _ _ => p _),send_agree t w⟩

omit [Fintype I] in
theorem all_independent : Independent (Set.univ : Set (Set I)) :=
  fun _ _ => ⟨∅,Set.subset_univ _⟩

omit [Fintype I] in
theorem all_shattered (A : Set I) : A ∈ shattered Set.univ :=
  fun S => ⟨S,Set.mem_univ _,fun _ _ => (entry _).refl _⟩

theorem prescribe (s : A ∈ shattered C) (g : Set I → R) :
    ∃ v, Supported C v ∧ ∀ B ⊆ A, moment v B = g B := by
  obtain ⟨v,t,k⟩ := project s (reconstruct all_independent g)
  exact ⟨v,t,fun B l => (k.sample l).trans ((reconstructs all_independent g).2 _ (all_shattered B))⟩

theorem shatter_table [Nontrivial R] :
    A ∈ shattered C ↔ ∀ g : Set I → R, ∃ v, Supported C v ∧ ∀ B ⊆ A, moment v B = g B := by
  refine ⟨prescribe,fun k => ?_⟩
  obtain ⟨r,n⟩ := exists_ne (0 : R)
  obtain ⟨v,t,p⟩ := k (fun S => if S = A then r else 0)
  have d := detects_moment (show moment v A ≠ 0 by rw [p _ Set.Subset.rfl,if_pos rfl]; exact n)
  obtain ⟨B,l,_,j⟩ := d.reduce
  have e : B = A := by_contra fun g => essential_moment j ((p _ l).trans (if_neg g))
  exact e ▸ supported_shatters t j

#print axioms send_total
#print axioms send_supported
#print axioms send_agree
#print axioms project
#print axioms prescribe
#print axioms shatter_table

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
