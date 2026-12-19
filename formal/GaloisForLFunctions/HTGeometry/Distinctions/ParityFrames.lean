import GaloisForLFunctions.HTGeometry.Distinctions.OrderDifferences

/-!
# Realizing all frames by parity

Record the parity seen by every binary coarsening of an experiment.
For differences of size zero or two this commutes with arbitrary
simultaneous observation. The differences can be read back exactly.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Maps

variable {X Y : Type*} {F : Setoid Y → Setoid X} {v : X → Set Y} {D : Set Y}

theorem singleton_even (S : Set Y) (a : Y) : Even (S ∩ {a}).ncard ↔ a ∉ S := by
  have w : a ∈ kept (parity S) ↔ a ∈ S := by rw [kept_parity]
  change (¬Even (S ∩ {a}).ncard) ↔ _ at w
  tauto

theorem Short.parity (h : Short D) (S : Set Y) :
    Even (S ∩ D).ncard ↔ Together (questionOf S) D := by
  rcases h with rfl | ⟨a,b,n,rfl⟩
  · rw [Set.inter_empty,Set.ncard_empty]
    exact iff_of_true ⟨0,rfl⟩ (together_empty _)
  rw [together_pair,asks,← singleton_sum n,inter_toggle,toggle_even
    ((Set.finite_singleton a).subset Set.inter_subset_right)
    ((Set.finite_singleton b).subset Set.inter_subset_right),
    singleton_even,singleton_even]
  tauto

/-- One bit, read without choosing an orientation for the output. -/
abbrev bit (v : X → Set Y) (S : Set Y) :=
  questionOf {x : X | Even (S ∩ v x).ncard}

abbrev model (v : X → Set Y) (r : Setoid Y) : Setoid X :=
  sInf (bit v '' coarser r)

namespace Frame
variable (h : Frame v)
include h

theorem test (S : Set Y) (x y : X) :
    bit v S x y ↔ Together (questionOf S) (toggle (v x) (v y)) := by
  rw [bit,asks,← (h.2 x y).parity,inter_toggle,
    toggle_even ((h.1 x).subset Set.inter_subset_right)
    ((h.1 y).subset Set.inter_subset_right)]
  exact Iff.rfl

theorem formula (r : Setoid Y) (x y : X) :
    model v r x y ↔ Together r (toggle (v x) (v y)) := by
  rw [model,Setoid.sInf_iff]
  constructor
  · intro w a i b j
    have q := (h.test _ x y).mp (w _ ⟨_,recognizes r a,rfl⟩) a i b j
    exact ((asks _ _ _).mp q).mp (r.refl _)
  rintro k _ ⟨S,l,rfl⟩
  exact (h.test _ _ _).mpr fun a i b j => (show r ≤ questionOf S from l) (k a i b j)

theorem question (S : Set Y) : model v (questionOf S) = bit v S :=
  Setoid.ext fun x y => (h.formula _ x y).trans (h.test _ x y).symm

theorem lawful : Lawful (model v) := by
  constructor
  · intro A x y
    rw [h.formula]
    exact ⟨fun k r u => (h.formula _ _ _).mpr fun a i b j =>
      Setoid.sInf_iff.mp (k a i b j) r u,fun w a i b j => Setoid.sInf_iff.mpr
      fun r u => (h.formula _ _ _).mp (w r u) a i b j⟩
  intro r n
  obtain ⟨S,rfl⟩ := narrow_iff.mp n
  rw [h.question]
  exact narrow_question _

theorem recover (x y : X) : delta (model v) x y = toggle (v x) (v y) := by
  ext i
  change (¬model v (questionOf {i}) x y) ↔ _
  rw [h.question,bit,asks]
  simp only [Set.mem_setOf_eq]
  rw [Set.inter_comm,Set.inter_comm ({i} : Set Y),singleton_even,singleton_even,mem_toggle]
  tauto

theorem exact {x y : X} : model v ⊥ x y ↔ v x = v y := by
  refine ⟨fun k => ?_,fun k => (h.formula _ _ _).mpr ?_⟩
  · have p := h.lawful.null k
    rw [h.recover] at p
    ext i
    exact by_contra fun n => (show i ∈ (∅ : Set Y) by rw [← p]; exact n).elim
  rw [k,toggle_same]; exact together_empty _

end Frame

theorem Lawful.reconstruct (h : Lawful F) (k : ¬Narrow (F ⊥)) (o : X) :
    F = model (delta F o) := by
  funext r
  apply Setoid.ext
  intro x y
  rw [h.read k,(h.frame k o).formula,h.cocycle]

theorem representation :
    Lawful F ↔ (∃ p q, Narrow q ∧ F = step p q) ∨ ∃ v, Frame v ∧ F = model v := by
  constructor
  · intro h
    by_cases k : Narrow (F ⊥)
    · obtain ⟨p,e⟩ := low h.1 k
      exact .inl ⟨p,_,k,e⟩
    have m : F ⊥ ≠ ⊤ := fun e => k (top_or_coatom.mp (.inl e))
    obtain ⟨o,_,_⟩ := visible.mp m
    exact .inr ⟨_,h.frame k o,h.reconstruct k o⟩
  rintro (⟨p,q,k,rfl⟩|⟨v,h,rfl⟩)
  · exact lawful_step p k
  exact h.lawful

theorem model_points (f : X → Y) (o : Y) :
    model (fun x => toggle {o} {f x}) = Setoid.comap f := by
  have h : Frame (fun x => toggle {o} {f x}) := by
    refine ⟨fun x => toggle_finite (Set.finite_singleton _) (Set.finite_singleton _),?_⟩
    intro x y
    rw [two_copies]
    by_cases p : f x = f y
    · exact .inl (by rw [p,toggle_same])
    exact .inr ⟨_,_,p,singleton_sum p⟩
  funext r
  apply Setoid.ext
  intro x y
  rw [h.formula,two_copies]
  change _ ↔ r (f x) (f y)
  by_cases p : f x = f y
  · rw [p,toggle_same]; exact iff_of_true (together_empty _) (r.refl _)
  rw [singleton_sum p,together_pair]

#print axioms Short.parity
#print axioms Frame.formula
#print axioms Frame.lawful
#print axioms Frame.recover
#print axioms Frame.exact
#print axioms Lawful.reconstruct
#print axioms representation
#print axioms model_points

end Maps

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
