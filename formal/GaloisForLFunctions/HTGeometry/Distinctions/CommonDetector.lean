import GaloisForLFunctions.HTGeometry.Distinctions.MinimalReadings

/-!
# From a minimal detector to a unique minimal detector

Work with weights extended by zero outside the observed records.
To need a reading in every detection, it suffices to be invisible
when just that reading is erased. This is equivalent to exact
cancellation within each fibre of size two.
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

def Supported {R : Type*} [Zero R] (C : Set (Set I)) (w : Set I → R) := ∀ S ∉ C, w S = 0

theorem supported_shatters (u : Supported C w) (h : Essential entry w A) : A ∈ shattered C := by
  obtain ⟨o,p⟩ := h.1
  intro S
  have v : excess entry w A o (pattern entry A o S) ≠ 0 := by
    rw [h.alternating]
    split
    · exact p
    exact neg_ne_zero.mpr p
  by_contra n
  apply v
  apply Finset.sum_eq_zero
  intro T _
  by_cases k : T ∈ cell entry A o (pattern entry A o S)
  · rw [if_pos k]
    exact u T fun t => n ⟨T,t,(full_block_iff small o S T).mpr
      (show pattern entry A o T = pattern entry A o S from k).symm⟩
  exact if_neg k

theorem supported_iff : A ∈ shattered C ↔
    ∃ w : Set I → ℤ, Supported C w ∧ Essential entry w A := by
  refine ⟨fun s => ?_,fun ⟨_,u,h⟩ => supported_shatters u h⟩
  choose a b k using shatter_iff_blank.mp s
  refine ⟨weight a,?_,contrast_of_section small k⟩
  intro S t
  unfold weight
  exact Finset.sum_eq_zero fun D _ => if_neg (fun e : a D = S => t (e ▸ b D))

def Requires (w : Set I → R) (A : Set I) :=
  ∀ B, Detects entry w B → A ⊆ B

def Alternating {R : Type*} [Neg R] (w : Set I → R) (A : Set I) :=
  ∀ i ∈ A, ∀ S, w (toggle {i} S) = -w S

theorem requires_iff : Requires w A ↔
    ∀ i ∈ A, ¬Detects entry w ({i} : Set I)ᶜ := by
  constructor
  · exact fun h i a d => h _ d a rfl
  exact fun h _ d i a => by_contra fun n => h i a (d.mono
    fun j t e => n ((show j = i from e) ▸ t))

omit [Fintype I] in
theorem erased (i : I) (S : Set I) :
    block entry ({i} : Set I)ᶜ S = {S,toggle {i} S} := by
  ext T
  rw [match_iff,Set.mem_insert_iff,Set.mem_singleton_iff,← two_lifts]
  exact Iff.rfl

theorem total_one (w : Set I → R) (S : Set I) : total w {S} = w S := by
  unfold total
  simp only [Set.mem_singleton_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem erased_total (w : Set I → R) (i : I) (S : Set I) :
    total w (block entry ({i} : Set I)ᶜ S) = w (toggle {i} S) + w S := by
  rw [erased,show ({S,toggle {i} S} : Set (Set I)) = {toggle {i} S} ∪ {S} by
    ext x; simp]
  have t : Disjoint ({toggle {i} S} : Set (Set I)) {S} :=
    Set.disjoint_left.mpr fun _ a b => changed_bit i S
      ((Set.mem_singleton_iff.mp a).symm.trans (Set.mem_singleton_iff.mp b))
  rw [total_union _ t,total_one,total_one]

theorem alternation : Requires w A ↔ Alternating w A := by
  rw [requires_iff]
  constructor
  · intro h i a S
    have t : total w (block entry ({i} : Set I)ᶜ S) = 0 :=
      by_contra fun v => h i a ⟨S,v⟩
    rwa [erased_total,add_eq_zero_iff_eq_neg] at t
  rintro h i a ⟨S,p⟩
  exact p (by rw [erased_total,h i a,neg_add_cancel])

theorem principal : Requires w A ∧ Detects entry w A ↔
    ∀ B, Detects entry w B ↔ A ⊆ B :=
  ⟨fun h _ => ⟨h.1 _,h.2.mono⟩,fun t =>
    ⟨fun _ => (t _).mp,(t _).mpr Set.Subset.rfl⟩⟩

theorem unique_essential : (∃! B, Essential entry w B) ↔
    ∃ A, ∀ B, Detects entry w B ↔ A ⊆ B := by
  constructor
  · rintro ⟨A,t,k⟩
    refine ⟨A,principal.mp ⟨fun B d => ?_,t.1⟩⟩
    obtain ⟨S,l,_,g⟩ := d.reduce
    exact k S g ▸ l
  rintro ⟨A,g⟩
  have d := (g _).mpr Set.Subset.rfl
  refine ⟨A,⟨d,fun _ _ v => (g _).mp v⟩,fun B p => ?_⟩
  have t := (g _).mp p.1
  exact Set.Subset.antisymm (p.2 _ t d) t

#print axioms supported_shatters
#print axioms supported_iff
#print axioms requires_iff
#print axioms erased_total
#print axioms alternation
#print axioms principal
#print axioms unique_essential

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
