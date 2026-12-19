import GaloisForLFunctions.HTGeometry.Distinctions.ExistenceOfErasures

/-!
# Canonical coordinates for possibly nonlinear erasures

For each region take the alternating difference of measurements
after erasing down to each of its subregions. A missing place
pairs off the terms exactly, over any additive abelian group.
No additivity in the erasure maps is needed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable {p q : (Set I → R) → Set I → R} {F : Set I → (Set I → R) → Set I → R}

def pieces (D : Set I) := Finset.univ.filter (fun A : Set I => A ⊆ D)

theorem piece : A ∈ pieces D ↔ A ⊆ D := by
  simp only [pieces,Finset.mem_filter,Finset.mem_univ,true_and]

def mode (F : Set I → (Set I → R) → Set I → R) (w : Set I → R) (D : Set I) :=
  ∑ E ∈ pieces D, sign E (sign D (moment (F E w) D))

theorem Stable.lost (h : Stable C F) (s : Supported C w) (l : ¬D ⊆ A) :
    mode F (F A w) D = 0 := by
  obtain ⟨i,d,a⟩ := Set.not_subset.mp l
  refine Finset.sum_involution (fun E _ => toggle {i} E) ?_
    (fun E _ _ => changed_bit i E) ?_ (fun E _ => toggle_twice _ E)
  · intro E _
    have e : toggle {i} E ∩ A = E ∩ A := by
      ext j
      by_cases v : j = i
      · subst j; simp [a]
      simp [mem_toggle,v]
    rw [h.product s,h.product s,e,single_sign,add_neg_cancel]
  intro E t
  exact piece.mpr ((toggle_subset _ _).trans (Set.union_subset
    (Set.singleton_subset_iff.mpr d) (piece.mp t)))

theorem Stable.visible (h : Stable C F) (s : Supported C w) (A D : Set I) :
    mode F (F A w) D = if D ⊆ A then mode F w D else 0 := by
  split
  · next l =>
      refine Finset.sum_congr rfl fun E t => ?_
      rw [(h.1 E).absorb (h.1 A) ((piece.mp t).trans l) s]
  next l => exact h.lost s l

theorem Stable.triangular (h : Stable C F) (s : Supported C w) (t : Supported C v)
    (a : ∀ E ⊂ D, Agree w v E) :
    mode F w D - mode F v D = moment w D - moment v D := by
  unfold mode
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single D]
  · rw [twice,twice,((h.1 D).2.1 _ s).sample Set.Subset.rfl,
      ((h.1 D).2.1 _ t).sample Set.Subset.rfl]
  · intro E m n
    rw [(h.1 E).determined s t (a E (Set.ssubset_iff_subset_ne.mpr ⟨piece.mp m,n⟩)),sub_self]
  exact fun n => (n (piece.mpr Set.Subset.rfl)).elim

theorem Stable.on_region (h : Stable C F) (s : Supported C w) (t : Supported C v)
    (k : Agree w v A) (l : D ⊆ A) : mode F w D = mode F v D := by
  exact sub_eq_zero.mp ((h.triangular s t (D := D) (fun _ r => k.mono (r.1.trans l))).trans
    (sub_eq_zero.mpr (k.sample l)))

#print axioms Stable.lost
#print axioms Stable.visible
#print axioms Stable.triangular
#print axioms Stable.on_region

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
