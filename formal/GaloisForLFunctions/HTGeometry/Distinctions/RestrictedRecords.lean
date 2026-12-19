import GaloisForLFunctions.HTGeometry.Distinctions.PositiveExtensions

/-!
# Separating the restrictions on records from those on observations

If the unrestricted observation problem always has a nonnegative
solution, the only additional obstruction on restricted records
is whether a locally admissible point extends to a single record.
When every observed region is shattered the two tests are exact.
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

variable [LinearOrder R] [IsOrderedAddMonoid R] {r : R}

theorem Positive.send (p : Positive w) (f : Set I → Set I) : Positive (Margins.send f w) := by
  intro S
  apply Finset.sum_nonneg
  intro T _
  split
  · exact p T
  exact le_rfl

theorem positive_project (s : A ∈ shattered C) (p : Positive w) :
    ∃ v, Supported C v ∧ Agree v w A ∧ Positive v := by
  choose f a b using s
  exact ⟨_,send_supported (all_supported w) (fun _ _ => a _),send_agree b w,p.send f⟩

theorem Positive.local_record (p : Positive w) (s : Supported C v)
    (k : Agree w v A) (l : w S ≠ 0) : ∃ T ∈ C, T ∈ block entry A S := by
  by_contra n
  have t : total v (block entry A S) = 0 := by
    refine Finset.sum_eq_zero fun T _ => ?_
    split
    · next h => exact s T (fun u => n ⟨T,u,h⟩)
    rfl
  exact l (p.absent ((k S).trans t) (show S ∈ block entry A S from fun _ _ => (entry _).refl _))

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem send_stays {f : Set I → Set I}
    (s : ∀ S, w S ≠ 0 → f S ∈ C) : Supported C (send f w) := by
  intro T n
  apply Finset.sum_eq_zero
  intro S _
  split
  · next e => exact by_contra fun p => n (e ▸ s _ p)
  rfl

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem send_preserves {f : Set I → Set I}
    (s : ∀ S, w S ≠ 0 → f S ∈ block entry A S) : Agree (send f w) w A := by
  intro T
  rw [send_total]
  apply Finset.sum_congr rfl
  intro S _
  by_cases k : w S = 0
  · simp only [k,ite_self]
  have t : S ∈ block entry A T ↔ f S ∈ block entry A T :=
    readable_block Set.Subset.rfl entry T _ _ (s _ k)
  simp only [Set.mem_preimage,t]

theorem PositiveGlue.restrict (g : PositiveGlue Set.univ H R) (e : ExtendsRecords C H) :
    PositiveGlue C H R := by
  intro z k p
  obtain ⟨w,j,t⟩ := g z ⟨fun _ _ => all_supported _,k.2⟩ p
  have choices (S : Set I) : ∃ T, w S ≠ 0 → T ∈ C ∧ ∀ A ∈ H, T ∈ block entry A S := by
    by_cases l : w S = 0
    · exact ⟨S,fun n => (n l).elim⟩
    obtain ⟨T,b⟩ := e S fun _ a => t.local_record (k.1 _ a) (j.2 _ a) l
    exact ⟨T,fun _ => b⟩
  choose f q using choices
  exact ⟨_,⟨send_stays (fun _ n => (q _ n).1),fun _ a =>
    (send_preserves (fun _ n => (q _ n).2 _ a)).trans (j.2 _ a)⟩,t.send f⟩

theorem PositiveGlue.lift (g : PositiveGlue C H R) (s : H ⊆ shattered C) :
    PositiveGlue Set.univ H R := by
  intro z k p
  have choices (A : Set I) : ∃ w, A ∈ H → Supported C w ∧ Agree w (z A) A ∧ Positive w := by
    by_cases a : A ∈ H
    · obtain ⟨w,t⟩ := positive_project (s a) (p A a)
      exact ⟨w,fun _ => t⟩
    exact ⟨0,fun t => (a t).elim⟩
  choose u m using choices
  have h : Compatible C H u :=
    ⟨fun _ a => (m _ a).1,fun _ a _ b => ((m _ a).2.1.mono Set.inter_subset_left).trans
      ((k.2 _ a _ b).trans (((m _ b).2.1.mono Set.inter_subset_right).symm))⟩
  obtain ⟨w,j,t⟩ := g u h (fun _ a => (m _ a).2.2)
  exact ⟨w,⟨all_supported _,fun _ a => (j.2 _ a).trans (m _ a).2.1⟩,t⟩

omit [Fintype I] in
theorem extension_iff (s : H ⊆ shattered C) :
    ExtendsRecords C H ↔ ⋃₀ H ∈ shattered C := by
  constructor
  · intro e S
    obtain ⟨T,t,g⟩ := e S (fun _ a => s a S)
    exact ⟨T,t,by rintro i ⟨A,a,l⟩; exact g A a i l⟩
  intro e S _
  obtain ⟨T,t,g⟩ := e S
  exact ⟨T,t,fun A a i l => g i ⟨A,a,l⟩⟩

theorem full_regions [Nontrivial R] (s : H ⊆ shattered C) (h : H.Nonempty) :
    PositiveGlue C H R ↔ ⋃₀ H ∈ shattered C ∧ PositiveGlue Set.univ H R :=
  ⟨fun g => ⟨(extension_iff s).mp (g.extends_records h),g.lift s⟩,
    fun t => t.2.restrict ((extension_iff s).mpr t.1)⟩

#print axioms positive_project
#print axioms Positive.local_record
#print axioms send_stays
#print axioms send_preserves
#print axioms PositiveGlue.restrict
#print axioms PositiveGlue.lift
#print axioms extension_iff
#print axioms full_regions

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
