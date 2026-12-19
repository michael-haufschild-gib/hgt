import GaloisForLFunctions.HTGeometry.Distinctions.TheSizeOfAMergeableMessage

/-!
# The optimum with bitwise AND and parity

When every empty channel is one, updates are pointwise products and the final reading is parity, every shortest list of channels consists of exactly the same modes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

namespace BinaryRank

open Finset

variable {X Y I J : Type*} {x : X} {S T U : Set X} {M N A B : Set (Set X)}
  {P Q : Finset (Set (Set X))} {f : I → Set (Set X)} {R : Finset I}
  {i j : I} {w v : I → ZMod 2}

/-- The number of occurrences of a given character, modulo two. -/
def multiplicity (R : Finset I) (f : I → Set (Set X)) (A : Set (Set X)) : ZMod 2 :=
  ∑ _i ∈ R with f _i = A, 1

def survives (R : Finset I) (f : I → Set (Set X)) :=
  (R.image f).filter fun A => multiplicity R f A ≠ 0

theorem regroup (R : Finset I) (f : I → Set (Set X)) (S : Set X) :
    combination (R.image f) id (multiplicity R f) S = ∑ i ∈ R, bit (f i) S := by
  unfold combination
  apply Finset.sum_image' (fun i => bit (f i) S)
  intro i _
  rw [multiplicity,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j t
  rw [(mem_filter.mp t).2,one_mul,id_eq]

/-- Multiple occurrences cancel exactly in even fibres. -/
theorem support_of_list (h : ∀ i ∈ R, Mode (f i))
    (e : ∀ S, bit M S = ∑ i ∈ R, bit (f i) S) :
    Spectrum M (survives R f) := by
  have p : Proper (R.image f) := by
    intro A a
    obtain ⟨i,b,rfl⟩ := mem_image.mp a
    exact h i b
  have w := weighted_support (f := id) p Function.injective_id
    (fun S => (regroup R f S).trans (e S).symm)
  simpa only [Finset.image_id,survives] using w

theorem survives_card (R : Finset I) (f : I → Set (Set X)) :
    (survives R f).card ≤ R.card := (Finset.card_filter_le _ _).trans Finset.card_image_le

theorem Spectrum.from_list (h : Spectrum M P) (k : ∀ i ∈ R, Mode (f i))
    (e : ∀ S, bit M S = ∑ i ∈ R, bit (f i) S) :
    P ⊆ R.image f := by
  rw [h.unique (support_of_list k e)]
  exact Finset.filter_subset _ _

theorem Spectrum.list_equality (h : Spectrum M P) (k : ∀ i ∈ R, Mode (f i))
    (e : ∀ S, bit M S = ∑ i ∈ R, bit (f i) S) (b : R.card ≤ P.card) :
    R.image f = P ∧ Set.InjOn f R := by
  have t := h.from_list k e
  have q := Finset.eq_of_subset_of_card_le t (Finset.card_image_le.trans b)
  exact ⟨q.symm,Finset.card_image_iff.mp
    (le_antisymm Finset.card_image_le (b.trans (Finset.card_le_card t)))⟩

/-- Each stored bit of the empty sample is one. Merging is pointwise
AND and reading the result is XOR. -/
def Channels (M : Set (Set X)) (I : Type*) [Fintype I] :=
  ∃ c : Set X → I → ZMod 2, (∀ i, c ∅ i = 1) ∧
    (∀ S T i, c (S ∪ T) i = c S i * c T i) ∧ ∀ S, bit M S = ∑ i, c S i

theorem channel_list [Fintype I] :
    Channels M I ↔ ∃ f : I → Set (Set X), (∀ i, Mode (f i)) ∧
      ∀ S, bit M S = ∑ i, bit (f i) S := by
  constructor
  · rintro ⟨c,b,m,r⟩
    refine ⟨fun i => {S | c S i = 1},fun i => ⟨b i,fun S T => ?_⟩,fun S => ?_⟩
    · simp only [Set.mem_setOf_eq,m]
      rcases two_values (c S i) with t|t <;> simp [t]
    rw [r]
    apply Finset.sum_congr rfl
    intro i _
    rcases two_values (c S i) with t|t <;> simp [bit,t]
  rintro ⟨f,h,t⟩
  exact ⟨fun S i => bit (f i) S,fun i => by simp only [bit,if_pos (h i).1],
    fun S T i => (h i).mul S T,t⟩

theorem channel_minimum {b : ℕ} :
    (∃ n ≤ b, Channels M (Fin n)) ↔ Few M ∧ cost M ≤ b := by
  constructor
  · rintro ⟨n,l,m⟩
    obtain ⟨f,p,t⟩ := channel_list.mp m
    have h := support_of_list (R := univ) (f := f) (fun i _ => p i) t
    refine ⟨h.few,?_⟩
    rw [h.rank]
    exact (survives_card _ _).trans (by simpa only [card_univ,Fintype.card_fin] using l)
  rintro ⟨k,l⟩
  obtain ⟨P,h,_⟩ := spectrum_iff.mpr k
  rw [h.rank] at l
  obtain ⟨e⟩ := Fintype.card_eq.mp (show Fintype.card (Fin P.card) = Fintype.card ↥P by
    rw [Fintype.card_fin,Fintype.card_coe])
  refine ⟨P.card,l,channel_list.mpr ⟨fun i => (e i).val,fun i => h.1 _ (e i).property,
    fun S => ?_⟩⟩
  exact (h.2 S).trans (((Finset.sum_coe_sort P (fun A => bit A S)).symm).trans
    (e.sum_comp (fun A => bit A.val S)).symm)

#print axioms regroup
#print axioms support_of_list
#print axioms survives_card
#print axioms Spectrum.from_list
#print axioms Spectrum.list_equality
#print axioms channel_list
#print axioms channel_minimum

end BinaryRank

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
