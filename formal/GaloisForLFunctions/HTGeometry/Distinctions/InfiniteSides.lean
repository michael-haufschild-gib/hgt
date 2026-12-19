import GaloisForLFunctions.HTGeometry.Distinctions.FourLaws
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Logic.Equiv.Set

/-!
# The infinite part of a symmetric law

If the smaller side of a division is infinite, every subset of that
side is the disagreement of two images under permutations of the
division. It suffices to ignore either side of the original division
to force this entire ideal of small differences.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Laws

open Records
universe u

open Cardinal

variable {I : Type u} {K : Set (Set I)} {S T : Set I}

theorem toggle_compls (S T : Set I) : toggle Sᶜ Tᶜ = toggle S T := by
  ext x; simp only [mem_toggle,Set.mem_compl_iff]; tauto

theorem toggle_compl (S T : Set I) : toggle S Tᶜ = (toggle S T)ᶜ := by
  ext x; simp only [mem_toggle,Set.mem_compl_iff]; tauto

theorem toggle_full (S : Set I) : toggle Set.univ S = Sᶜ := by
  ext x; simp [mem_toggle]

theorem Linear.complement (k : Linear K) (h : Set.univ ∈ K) (S : Set I) :
    Sᶜ ∈ K ↔ S ∈ K := by rw [← toggle_full]; exact k.shift h _

/-- The full permutation orbit of a subset is detected by the two sizes. -/
theorem orbit (a : #S = #T) (b : #↥Sᶜ = #↥Tᶜ) :
    ∃ e : Equiv.Perm I, e '' S = T := by
  obtain ⟨f⟩ := Cardinal.eq.mp a
  obtain ⟨g⟩ := Cardinal.eq.mp b
  let e := ((Equiv.Set.sumCompl S).symm.trans
    (Equiv.sumCongr f g)).trans (Equiv.Set.sumCompl T)
  have w (x : S) : e x.val = (f x).val := by
    change Equiv.Set.sumCompl T (Equiv.sumCongr f g ((Equiv.Set.sumCompl S).symm x.val)) = _
    rw [Equiv.Set.sumCompl_symm_apply]
    rfl
  refine ⟨e,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,i,rfl⟩
    rw [w ⟨x,i⟩]
    exact (f ⟨x,i⟩).property
  intro y j
  obtain ⟨x,r⟩ := f.surjective ⟨y,j⟩
  exact ⟨x.val,x.property,(w x).trans (congrArg Subtype.val r)⟩

theorem Invariant.sizes (w : Invariant K) (a : #S = #T) (b : #↥Sᶜ = #↥Tᶜ) :
    S ∈ K ↔ T ∈ K := by
  obtain ⟨e,k⟩ := orbit a b
  exact (w.image e S).symm.trans (by rw [k])

/-- A copy of the smaller side may be set aside in the larger one
while still leaving a full copy of the latter. -/
theorem reserve (m : ℵ₀ ≤ #↥Sᶜ) (h : #S ≤ #↥Sᶜ) :
    ∃ P ⊆ Sᶜ, #P = #S ∧ #↥(P ∪ S)ᶜ = #↥Sᶜ := by
  have a : #(S ⊕ ↥Sᶜ) = #↥Sᶜ := by
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.add_eq_right m h]
  obtain ⟨f⟩ := Cardinal.eq.mp a
  let g : S → I := fun x => (f (.inl x)).val
  let P := Set.range g
  have t : Function.Injective g := fun _ _ k => Sum.inl.inj (f.injective (Subtype.ext k))
  have k : P ⊆ Sᶜ := by rintro _ ⟨x,rfl⟩; exact (f (.inl x)).property
  have w : #P = #S := by
    have v := Cardinal.mk_range_eq_of_injective t
    rwa [Cardinal.lift_id,Cardinal.lift_id] at v
  refine ⟨P,k,w,le_antisymm (Cardinal.mk_le_mk_of_subset (fun _ i j => i (.inr j))) ?_⟩
  have outside (x : ↥Sᶜ) : (f (.inr x)).val ∈ (P ∪ S)ᶜ := by
    rintro (⟨y,e⟩|i)
    · have p : (Sum.inl y : S ⊕ ↥Sᶜ) = .inr x := f.injective (Subtype.ext e)
      cases p
    exact (f (.inr x)).property i
  let b : ↥Sᶜ → ↥(P ∪ S)ᶜ := fun x => ⟨(f (.inr x)).val,outside x⟩
  exact Cardinal.mk_le_of_injective (f := b) fun _ _ j =>
    Sum.inr.inj (f.injective (Subtype.ext (congrArg (fun z : ↥(P ∪ S)ᶜ => z.val) j)))

/-- A single orbit suffices. -/
theorem two_images (m : ℵ₀ ≤ #S) (h : #S ≤ #↥Sᶜ) (u : T ⊆ S) :
    ∃ P Q : Set I, #P = #S ∧ #↥Pᶜ = #↥Sᶜ ∧ #Q = #S ∧ #↥Qᶜ = #↥Sᶜ ∧
      toggle P Q = T := by
  obtain ⟨P,k,b,r⟩ := reserve (m.trans h) h
  have room : #I = #↥Sᶜ :=
    (Cardinal.mk_sum_compl S).symm.trans (Cardinal.add_eq_right (m.trans h) h)
  have g : #(P ∪ T : Set I) ≤ #S := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    rw [b,Cardinal.add_eq_left m (Cardinal.mk_le_mk_of_subset u)]
  have v (A : Set I) (i : A ⊆ P ∪ S) : #↥Aᶜ = #↥Sᶜ := by
    apply le_antisymm ((Cardinal.mk_set_le Aᶜ).trans_eq room)
    rw [← r]
    exact Cardinal.mk_le_mk_of_subset (fun _ p q => p (i q))
  refine ⟨P,P ∪ T,b,v _ Set.subset_union_left,
    le_antisymm g (b ▸ Cardinal.mk_le_mk_of_subset (Set.subset_union_left (t := T) (s := P))),
    v _ (fun _ i => i.imp_right (fun j => u j)),?_⟩
  ext x
  rw [mem_toggle,Set.mem_union]
  have z : x ∈ P → x ∈ T → False := fun i j => k i (u j)
  tauto

def core (K : Set (Set I)) : Set (Set I) := {S | ∀ T ⊆ S, T ∈ K}

theorem infinite_side (l : Linear K) (w : Invariant K) (m : ℵ₀ ≤ #S)
    (h : #S ≤ #↥Sᶜ) (g : S ∈ K ∨ Sᶜ ∈ K) : S ∈ core K := by
  intro T u
  obtain ⟨P,Q,p,a,q,b,r⟩ := two_images m h u
  rw [← r]
  rcases g with i|i
  · exact l.2 ((w.sizes p a).mpr i) ((w.sizes q b).mpr i)
  rw [← toggle_compls]
  exact l.2 ((w.sizes a (by rw [compl_compl,compl_compl]; exact p)).mpr i)
    ((w.sizes b (by rw [compl_compl,compl_compl]; exact q)).mpr i)

#print axioms orbit
#print axioms Invariant.sizes
#print axioms reserve
#print axioms two_images
#print axioms infinite_side

end Laws

end GaloisForLFunctions.HTGeometry.Distinctions
