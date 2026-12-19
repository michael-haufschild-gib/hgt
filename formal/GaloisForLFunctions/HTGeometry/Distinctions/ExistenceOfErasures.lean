import GaloisForLFunctions.HTGeometry.Distinctions.LocalErasures

/-!
# Exactly which record families permit every erasure?

If a region supports every pattern, isolate one contrast on
that region and erase the rest. The resulting discrepancy
forces all patterns to occur with a single common exterior.
Conversely zeroing the missing measurements suffices.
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

theorem Erases.forces [Nontrivial R] (p' : Erases C A p) (a : A ∈ shattered C) :
    A ∈ fixedOutside C := by
  obtain ⟨r,n⟩ := exists_ne (0 : R)
  obtain ⟨w,s,t⟩ := prescribe a (fun D => if D = A then r else 0)
  have z : Supported C (0 : Set I → R) := fun _ _ => rfl
  refine necessity ((p'.1 _ s).sub (p'.1 _ z)) ?_ ?_
  · intro B h
    by_contra k
    apply agree_iff.mp (show Agree (p w) (p 0) B from ?_) h
    apply p'.2.2 B _ _ s z
    exact agree_complete.mpr fun D l => by
      rw [moment_zero,t D (l.trans Set.inter_subset_left)]
      exact if_neg fun e : D = A => k (e ▸ l.trans Set.inter_subset_right)
  intro e
  have g := ((p'.kernel s z).mp (sub_eq_zero.mp e)).sample Set.Subset.rfl
  rw [moment_zero,t A Set.Subset.rfl,if_pos rfl] at g
  exact n g

theorem id_erases (C : Set (Set I)) :
    Erases C Set.univ (id : (Set I → R) → Set I → R) :=
  ⟨fun _ t => t,fun _ _ => Agree.refl _ _,fun _ _ _ _ _ k => k.mono (fun _ h => ⟨trivial,h⟩)⟩

def ExistsAt (C : Set (Set I)) (A : Set I) (R : Type*) [AddCommGroup R] :=
  ∃ p : (Set I → R) → Set I → R, Erases C A p

theorem from_singles (h : ∀ i, ExistsAt C ({i} : Set I)ᶜ R) (A : Set I) :
    ExistsAt C A R := by
  have other (D : Set I) (s : D.Finite) : ExistsAt C Dᶜ R := by
    induction D,s using Set.Finite.induction_on with
    | empty => rw [Set.compl_empty]; exact ⟨id,id_erases _⟩
    | @insert i D _ _ ih =>
      obtain ⟨p,t⟩ := h i
      obtain ⟨q,k⟩ := ih
      have e : (insert i D)ᶜ = ({i} : Set I)ᶜ ∩ Dᶜ := by ext x; simp
      rw [e]
      exact ⟨_,t.comp k⟩
  simpa only [compl_compl] using other Aᶜ (Set.toFinite _)

def drop (h : Independent C) (A : Set I) (w : Set I → R) :=
  reconstruct h (fun D => if D ⊆ A then moment w D else 0)

theorem stays (h : Independent C) (A : Set I) (w : Set I → R) :
    Supported C (drop h A w) := (reconstructs h _).1

theorem reading (h : Independent C) (A : Set I) (w : Set I → R) (d : D ∈ shattered C) :
    moment (drop h A w) D = if D ⊆ A then moment w D else 0 :=
  (reconstructs h _).2 _ d

theorem erase (h : Independent C) (A : Set I) : Erases C A (drop (R := R) h A) := by
  refine ⟨fun w _ => stays _ _ _,fun w s => (agree_test (stays _ _ _) s).mpr ?_,
    fun B w v _ _ k => (agree_test (stays _ _ _) (stays _ _ _)).mpr ?_⟩
  · exact fun D d t => (reading h _ _ d).trans (if_pos t)
  intro D d l
  rw [reading h _ _ d,reading h _ _ d]
  split
  · next a => exact k.sample (Set.subset_inter a l)
  rfl

theorem standard (h : Independent C) : Stable C (drop (R := R) h) := by
  refine ⟨erase h,fun A B l w _ => moment_ext (stays _ _ _) (stays _ _ _) fun D d => ?_⟩
  rw [reading h A _ d]
  split
  · rfl
  next k =>
    rw [reading h B _ d,if_neg (fun s => k (s.trans l))]

theorem every_iff [Nontrivial R] : (∀ A, ExistsAt C A R) ↔ Independent C :=
  ⟨fun t A a => by obtain ⟨_,p⟩ := t A; exact p.forces a,fun h A => ⟨_,erase h A⟩⟩

theorem singles_iff [Nontrivial R] :
    (∀ i, ExistsAt C ({i} : Set I)ᶜ R) ↔ Independent C :=
  ⟨fun a => every_iff.mp (from_singles a),fun h _ => ⟨_,erase h _⟩⟩

theorem stable_exists [Nontrivial R] :
    (∃ F : Set I → (Set I → R) → Set I → R, Stable C F) ↔ Independent C :=
  ⟨fun ⟨_,p⟩ => every_iff (R := R) |>.mp fun A => ⟨_,p.1 A⟩,
    fun h => ⟨_,standard h⟩⟩

#print axioms Erases.forces
#print axioms from_singles
#print axioms reading
#print axioms erase
#print axioms standard
#print axioms every_iff
#print axioms singles_iff
#print axioms stable_exists

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
