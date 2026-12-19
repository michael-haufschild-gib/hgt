import GaloisForLFunctions.HTGeometry.Distinctions.TranslationsOfHistories

/-!
# Every possible detector of a minimum population

If an observation ever fails to separate two occupied
histories, it admits a nontrivial translation which
preserves every answer and reverses every weight.
All its totals then vanish.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

variable {I X R : Type*} [Fintype X] [AddCommGroup R]
  {F : I → Setoid X} {w : X → R} {A B : Set I} {o x y z v : X}
  {i j k : I} {D E : Set A} {C U : Set X}


def InvisibleDirections (F : I → Setoid X) (w : X → R) (A B : Set I) :=
  {D : Set A | ∀ k ∈ B, Even (D ∩ directions F w A k).ncard}

def SimpleWeights (w : X → R) := ∃ x, -w x ≠ w x

namespace Tight

variable (t : Tight F w A)
include t

theorem unique_direction (g : SimpleWeights w) (u : A)
    (p : u ∈ directions F w A k) : directions F w A k = {u} := by
  obtain ⟨x,e⟩ := g
  have a : x ∈ occupied w := fun v => e (by rw [v,neg_zero])
  exact Set.ext fun j => ⟨fun l => by_contra fun n =>
    e (t.two_changes j u n l p a),fun h => (show j = u from h).symm ▸ p⟩

theorem zero_when_reversed (s : D ∈ InvisibleDirections F w A B) (n : D ≠ ∅)
    (h : ¬Even D.ncard ∨ ¬SimpleWeights w) (C : Set X) (l : Readable F B C) :
    total w C = 0 := by
  have a (x) (p : x ∈ occupied w) : w (t.translate D x) = -w x := by
    obtain ⟨b,m⟩ := t.translated p D
    rw [t.weight p b,m]
    split
    next e => exact (show -w x = w x from by_contra fun g =>
      (h.resolve_left fun v => v e) ⟨x,g⟩).symm
    rfl
  unfold total
  refine Finset.sum_ninvolution (t.translate D) ?_ ?_ (fun _ => Finset.mem_univ _) (t.translate_twice D)
  · intro x
    by_cases p : x ∈ occupied w
    · have u : t.translate D x ∈ block F B x := by
        intro i q
        obtain ⟨b,m⟩ := t.translated p D
        rw [t.parity_reading p b,m]
        exact s i q
      rw [a x p,← l x _ u]
      split
      · exact add_neg_cancel _
      exact add_zero _
    have g : w x = 0 := by_contra fun z => p z
    rw [show t.translate D x = x from dif_neg p,g,ite_self,zero_add]
  intro x v
  have b : x ∈ occupied w := fun e => v (by rw [e,ite_self])
  exact t.changes_every b n

theorem obstruction (s : D ∈ InvisibleDirections F w A B) (n : D ≠ ∅) :
    ¬ Detects F w B := by
  rintro ⟨x,k⟩
  by_cases g : SimpleWeights w
  · obtain ⟨u,m⟩ := Set.nonempty_iff_ne_empty.mpr n
    have l : ({u} : Set A) ∈ InvisibleDirections F w A B := by
      intro j p
      by_cases b : u ∈ directions F w A j
      · have a := s j p
        rw [t.unique_direction g u b,Set.inter_singleton_of_mem m,Set.ncard_singleton] at a
        exact (Nat.not_even_one a).elim
      rw [Set.inter_comm,Set.inter_singleton_of_notMem b,Set.ncard_empty]
      exact ⟨0,rfl⟩
    apply k
    exact t.zero_when_reversed l (Set.nonempty_iff_ne_empty.mp ⟨u,rfl⟩)
      (.inl (by rw [Set.ncard_singleton]; exact Nat.not_even_one)) _
      (readable_block Set.Subset.rfl _ _)
  exact k (t.zero_when_reversed s n (.inr g) _ (readable_block Set.Subset.rfl _ _))

theorem detects : Detects F w B ↔
    ∀ x ∈ occupied w, ∀ y ∈ occupied w, y ∈ block F B x → x = y := by
  refine ⟨fun d x a y b v => ?_,fun k => ?_⟩
  · have l : pattern F A x y ∈ InvisibleDirections F w A B :=
      fun i p => (t.parity_reading a b i).mp (v i p)
    exact t.inject a a b ((anchor _ _ _).trans
      (show pattern F A x y = ∅ from by_contra fun n => t.obstruction l n d).symm)
  obtain ⟨x,a⟩ := t.nonempty
  exact detects_one (k _ a) a

theorem directions_test : Detects F w B ↔
    ∀ D ∈ InvisibleDirections F w A B, D = ∅ := by
  refine ⟨fun d _ s => by_contra fun n => t.obstruction s n d,fun k => ?_⟩
  rw [t.detects]
  intro x a y b l
  exact t.inject a a b ((anchor _ _ _).trans (k _ (fun i p =>
    (t.parity_reading a b i).mp (l i p))).symm)

end Tight


#print axioms Tight.unique_direction
#print axioms Tight.zero_when_reversed
#print axioms Tight.obstruction
#print axioms Tight.detects
#print axioms Tight.directions_test

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
