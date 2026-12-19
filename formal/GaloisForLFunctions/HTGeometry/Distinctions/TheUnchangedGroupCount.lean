import GaloisForLFunctions.HTGeometry.Distinctions.AddingAnUnusedSite

/-!
# Insertion without a singleton group

If there is no singleton at the new place, deleting it preserves every
group. There are exactly one more choices than existing groups.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Binary

open Finset

variable {V : Type*} [Fintype V] {d : ℕ}
  {P Q : Set (Set V)} {A B C D E : Set V} {i j : V}

omit [Fintype V] in
theorem split_off (h : Q ∈ inside (insert i A) d) (g : {i} ∉ Q) :
    cut i '' Q ∈ inside A d ∧
      ∃ B ∈ insert ∅ (cut i '' Q), grow i B '' (cut i '' Q) = Q := by
  have k (C) (b : C ∈ Q) : (cut i C).Nonempty := by
    by_contra a
    have e (x) (t : x ∈ C) : x = i := by_contra fun l => a ⟨x,t,l⟩
    obtain ⟨x,t⟩ := h.1.1.1 _ b
    apply g
    have r : C = {i} := Set.ext fun j =>
      ⟨e j,fun u => show j ∈ C by rw [show j = i from u,← e x t]; exact t⟩
    exact r ▸ b
  have inv : Set.InjOn (cut i) Q := by
    intro C c D a e
    obtain ⟨j,l⟩ := k _ c
    exact h.1.1.2 _ c _ a _ l.1 (show j ∈ cut i D from e ▸ l).1
  refine ⟨⟨⟨⟨?_,?_⟩,inv.ncard_image.trans h.1.2⟩,?_⟩,?_⟩
  · rintro _ ⟨C,c,rfl⟩
    exact k _ c
  · rintro _ ⟨C,c,rfl⟩ _ ⟨D,b,rfl⟩ j a f
    exact congrArg _ (h.1.1.2 _ c _ b _ a.1 f.1)
  · rintro _ ⟨C,c,rfl⟩ j u
    exact (h.2 C c u.1).resolve_left u.2
  have key : ∃ B ∈ insert ∅ (cut i '' Q), ∀ C ∈ Q, cut i C = B ↔ i ∈ C := by
    by_cases n : ∃ C ∈ Q, i ∈ C
    · obtain ⟨C,c,l⟩ := n
      exact ⟨_,.inr ⟨C,c,rfl⟩,fun D b => ⟨fun e => (inv b c e).symm ▸ l,
        fun t => congrArg _ (h.1.1.2 _ b _ c _ t l)⟩⟩
    refine ⟨∅,.inl rfl,fun C c => iff_of_false ?_ (fun l => n ⟨C,c,l⟩)⟩
    exact (k C c).ne_empty
  obtain ⟨B,b,e⟩ := key
  refine ⟨B,b,?_⟩
  rw [Set.image_image]
  refine Eq.trans ?_ (Set.image_id' Q)
  apply Set.image_congr
  intro C c
  rw [grow]
  split
  next a => exact Set.insert_diff_self_of_mem ((e C c).mp a)
  next a =>
    have m := mt (e C c).mpr a
    exact Set.ext fun j => ⟨fun l => l.1,fun l => ⟨l,fun r => m ((show j = i from r) ▸ l)⟩⟩

def stay (i : V) (A : Set V) (d : ℕ) := {P ∈ inside (insert i A) d | {i} ∉ P}

abbrev Choices (A : Set V) (d : ℕ) :=
  Σ P : inside A d, (insert (∅ : Set V) P.val : Set (Set V))

def extend (n : i ∉ A) (r : Choices A d) : stay i A d :=
  ⟨_,(enlarge n r.1.property r.2.val).1,no_singleton n r.1.property _⟩

omit [Fintype V] in
theorem extension (n : i ∉ A) : Function.Bijective (extend (d := d) n) := by
  constructor
  · rintro ⟨⟨P,h⟩,⟨B,b⟩⟩ ⟨⟨Q,l⟩,⟨D,g⟩⟩ e
    have a : grow i B '' P = grow i D '' Q := congrArg Subtype.val e
    have v := (enlarge n h B).2.symm.trans ((congrArg (Set.image (cut i)) a).trans
      (enlarge n l D).2)
    subst Q
    have w := Set.Subset.antisymm (destination n h b a) (destination n h g a.symm)
    subst D
    rfl
  rintro ⟨Q,h,g⟩
  obtain ⟨p,B,b,e⟩ := split_off h g
  exact ⟨⟨⟨_,p⟩,⟨B,b⟩⟩,Subtype.ext e⟩

theorem stay_count (n : i ∉ A) (d : ℕ) :
    (stay i A d).ncard = (d+1) * (inside A d).ncard := by
  rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective _ (extension (d := d) n)),
    Choices,Nat.card_sigma]
  have count (P : inside A d) :
      Nat.card (insert (∅ : Set V) P.val : Set (Set V)) = d+1 := by
    have e : ∅ ∉ P.val := fun h => (P.property.1.1.1 _ h).ne_empty rfl
    rw [Nat.card_coe_set_eq,Set.ncard_insert_of_notMem e,P.property.1.2]
  simp only [count,sum_const,card_univ,smul_eq_mul]
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,mul_comm]

#print axioms split_off
#print axioms extension
#print axioms stay_count

end Contrast.Binary

end GaloisForLFunctions.HTGeometry.Distinctions
