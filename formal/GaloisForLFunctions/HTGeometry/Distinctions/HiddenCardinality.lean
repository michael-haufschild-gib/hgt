import GaloisForLFunctions.HTGeometry.Distinctions.HiddenStructure

/-!
# How many distinct laws agree through a given resolution?

For a partition with infinitely many blocks, say κ, there
are exactly 2^κ families of visible changes with the same least
changes. Even prescribing all answers of size below any given
finite threshold can leave that many choices.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I : Type*} {C P Q K L M : Set (Set I)} {S T D E : Set I}
variable {J H : Type*} {r : Setoid I}

open Cardinal
variable {m : ℕ}

theorem oddImage_count (f : I → J) (t : D.Finite) : (oddImage f D).ncard ≤ D.ncard := by
  have sub : oddImage f D ⊆ f '' D := by
    intro j h
    by_contra n
    have e : (f ⁻¹' {j}) ∩ D = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun i a => n ⟨i,a.2,a.1⟩
    exact h (by rw [e,Set.ncard_empty]; exact ⟨0,rfl⟩)
  exact (Set.ncard_le_ncard sub (t.image _)).trans (Set.ncard_image_le t)

def coordinateSpace (S : Set I) : Spaces I :=
  ⟨{D | D.Finite ∧ D ⊆ S},
    ⟨⟨Set.finite_empty,Set.empty_subset _⟩,fun _ _ d e =>
      ⟨toggle_finite d.1 e.1,fun _ w => (toggle_subset _ _ w).elim
        (fun t => d.2 t) (fun t => e.2 t)⟩⟩,fun _ w => w.1⟩

theorem coordinate_injective : Function.Injective (coordinateSpace (I := I)) := by
  have t (S : Set I) (i : I) : {i} ∈ (coordinateSpace S).val ↔ i ∈ S :=
    (and_iff_right (Set.finite_singleton i)).trans Set.singleton_subset_iff
  intro S T e
  ext i
  rw [← t,← t T,e]

theorem room (I : Type*) [Infinite I] (m : ℕ) :
    ∃ f : I × Fin m → I, Function.Injective f := by
  obtain ⟨e⟩ := spread_exists I
  refine ⟨fun p => e (.inl (p.1,Infinite.natEmbedding I p.2.val)),?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ t
  have w := Sum.inl.inj (e.injective t)
  have u := congrArg Prod.fst w
  have v := congrArg Prod.snd w
  exact Prod.ext u (Fin.ext ((Infinite.natEmbedding I).injective v))

theorem upper [Infinite I] : #(Remaining I) ≤ 2 ^ #I := by
  let f := fun N : Remaining I => {s : Finset I | (s : Set I) ∈ N.val}
  have inj : Function.Injective f := by
    intro N W e
    apply Subtype.ext
    ext S
    by_cases t : S.Finite
    · have q := Set.ext_iff.mp e t.toFinset
      change (t.toFinset : Set I) ∈ N.val ↔ (t.toFinset : Set I) ∈ W.val at q
      rwa [t.coe_toFinset] at q
    exact iff_of_false (fun k => t (N.property.1.finite _ k))
      (fun k => t (W.property.1.finite _ k))
  have w := Cardinal.mk_le_of_injective inj
  rwa [Cardinal.mk_set,Cardinal.mk_finset_of_infinite] at w

abbrev Truncated (C : Set (Set I)) (r : Setoid I) (b : ℕ) :=
  {M : Above C r // ∀ D : Set I, D.ncard ≤ b → (D ∈ M.val ↔ D ∈ largest r)}

theorem beyond (h : Completes C) (a : C.Nonempty) (b : ℕ)
    (r : Setoid I) [Infinite (Quotient r)] :
    ∃ g : Spaces (Quotient r) → Truncated C r b, Function.Injective g ∧
      ∀ L N, (g L).val.val ⊆ (g N).val.val ↔ N.val ⊆ L.val := by
  let m := (b+2)+(b+2)
  obtain ⟨f,t⟩ := room (Quotient r) m
  have p : 4 ≤ m := by unfold m; omega
  have v : Even m := ⟨b+2,rfl⟩
  let e := choicesAbove h a r
  let j := embedSpaces t v p
  have fixed (N : Spaces (Quotient r)) (D : Set I) (d : D.ncard ≤ b) :
      D ∈ (e.symm (j N)).val ↔ D ∈ largest r := by
    rw [choicesAbove_at]
    refine ⟨fun u => ⟨u.1,fun k => u.2 ?_⟩,fun u => ⟨u.1,fun k => ?_⟩⟩
    · rw [(span_iff.mp k).2]
      exact (j N).property.1.1.1
    have n : oddImage (Quotient.mk r) D ≠ ∅ := fun y => u.2 (span_iff.mpr ⟨u.1,y⟩)
    have l := (minimum_repeat t N k n).trans ((oddImage_count _ u.1.1).trans d)
    unfold m at l
    omega
  refine ⟨fun N => ⟨_,fixed N⟩,fun _ _ x => embed_injective t v p
    (e.symm.injective (congrArg Subtype.val x)),?_⟩
  intro L N
  rw [← embed_order t v p N L]
  change (e.symm (j L)).val ⊆ (e.symm (j N)).val ↔ (j N).val ⊆ (j L).val
  constructor
  · intro u S s
    have y := (j N).property.1.2 s
    have c := oddImage_lift r y.1
    by_contra n
    have w := u ((choicesAbove_at h a (N := j L)).mpr
      ⟨oddImage_even Quotient.out y,by rw [c]; exact n⟩)
    exact ((choicesAbove_at h a (N := j N)).mp w).2 (by rw [c]; exact s)
  intro u D d
  have w := (choicesAbove_at h a (N := j L)).mp d
  exact (choicesAbove_at h a).mpr ⟨w.1,fun k => w.2 (u k)⟩

theorem truncated_count (h : Completes C) (a : C.Nonempty) (b : ℕ)
    (r : Setoid I) [Infinite (Quotient r)] :
    #(Truncated C r b) = 2 ^ #(Quotient r) := by
  obtain ⟨g,t,_⟩ := beyond h a b r
  have l := Cardinal.mk_le_of_injective (t.comp coordinate_injective)
  rw [Cardinal.mk_set] at l
  have u : Function.Injective (fun x : Truncated C r b => choicesAbove h a r x.val) :=
    fun _ _ e => Subtype.ext ((choicesAbove h a r).injective e)
  exact le_antisymm ((Cardinal.mk_le_of_injective u).trans upper) l

theorem count (h : Completes C) (a : C.Nonempty) (r : Setoid I) [Infinite (Quotient r)] :
    #(Above C r) = 2 ^ #(Quotient r) := by
  have u := Cardinal.mk_le_of_injective
    (show Function.Injective (fun x : Truncated C r 0 => x.val) from fun _ _ e => Subtype.ext e)
  rw [truncated_count h a] at u
  exact le_antisymm ((Cardinal.mk_congr (choicesAbove h a r)).le.trans upper) u

#print axioms oddImage_count
#print axioms coordinate_injective
#print axioms upper
#print axioms beyond
#print axioms truncated_count
#print axioms count

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
