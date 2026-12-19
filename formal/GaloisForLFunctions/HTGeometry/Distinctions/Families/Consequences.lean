import GaloisForLFunctions.HTGeometry.Distinctions.Families.PrivateCounts

/-!
# Seven arbitrary generators

Every nontrivial union family on at most seven generators has an
abundant column. Generators may have arbitrary size, overlap and
multiplicity. A failure would need a principal restriction with at
least eight distinct nonempty generators fitting inside it.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

namespace Basis

private theorem eight {N n r d s v : ℕ} (p : 3 ≤ n) (q : 3 ≤ d)
    (a : 4 * n + 3 ≤ N) (b : 3 * r ≤ d * n)
    (c : d + s = r) (h : N < 2 * v) (m : v ≤ 2 ^ s)
    (f : d = 3 → 5 * s + 2 * v ≤ 3 * (n - 1) + 2 * 2 ^ s) :
    8 ≤ r := by
  by_contra w
  have cap (k : ℕ) (l : s ≤ k) : v ≤ 2 ^ k := m.trans (Nat.pow_le_pow_right (by decide) l)
  have t : 3 ≤ s := by
    by_contra z
    have := cap 2 (by omega)
    omega
  have j : 4 ≤ s := by
    by_contra z
    have := cap 3 (by omega)
    have e : d = 3 ∨ d = 4 := by omega
    rcases e with e|e <;> rw [e] at b <;> omega
  have e : d = 3 := by omega
  have u := f e
  rw [e] at b
  rw [show s = 4 by omega] at u m
  omega

variable {I : Type*} [Finite I] {B : Set (Set I)} {R : Set I}

/-- Combine the two sides of the incidence count at a largest column. -/
theorem principal_eight (r : R ∈ unions B) (p : R.Nonempty)
    (t : ∀ K ∈ B, K ⊆ R ∧ K.Nonempty)
    (n : ∀ i, ¬ Abundant (unions B) i)
    (a : 4 * (profiles (unions B) R).ncard + 3 ≤ (unions B).ncard) :
    8 ≤ B.ncard := by
  obtain ⟨x,v,m⟩ := Set.exists_max_image R (fun z => (affirmative B z).ncard) (Set.toFinite _) p
  have l (P) (w : P ∈ labels B R) : P.ncard ≤ (affirmative B x).ncard := by
    obtain ⟨y,g,rfl⟩ := w
    exact m y g
  have b := mass_bound (row_degree t n) l
  obtain ⟨z,q,c⟩ := large_column r p (fun K k => (t K k).1) n
  have d := c.trans (m z q)
  have g : 3 ≤ (profiles (unions B) R).ncard := three_profiles (generated_closed _) (empty_generated _) n r p
  rw [← label_rank] at g a
  have h : (unions B).ncard < 2 * (negative (unions B) x).ncard := by
    have u := frequency_add_negative (unions B) x
    have w : 2 * frequency (unions B) x < (unions B).ncard := lt_of_not_ge (n x)
    omega
  exact eight g d a b (frequency_add_negative B x) h (negative_capacity B x)
    (fun e => three_capacity t n v (fun P w => (l P w).trans e.le))

#print axioms principal_eight

end Basis

open Basis

variable {I J : Type*} [Finite I]

/-- The witnesses to the generator and profile lower bounds can be
taken in the same principal restriction. Only distinct nonempty
generators entirely contained in the witnessing row are counted. -/
theorem generator_barrier (G : J → Set I) :
    (∀ j, G j = ∅) ∨ (∃ i, Abundant (generated G) i) ∨
      ∃ R ∈ generated G, R.Nonempty ∧ 8 ≤ (retain G R).ncard ∧
        4 * (labels (retain G R) R).ncard + 3 ≤ (below (generated G) R).ncard := by
  refine or_iff_not_imp_left.mpr fun f => or_iff_not_imp_left.mpr fun l => ?_
  have b : ∃ j, (G j).Nonempty := by
    by_contra w
    exact f (fun j => Set.not_nonempty_iff_eq_empty.mp fun p => w ⟨j,p⟩)
  obtain ⟨j,k⟩ := b
  obtain ⟨R,r,p,n,a,_⟩ := strict_principal_bound (generated_closed G)
    (empty_generated G) (generator G j) k (fun i v => l ⟨i,v⟩)
  have v : R ∈ below (generated G) R := ⟨r,Set.Subset.rfl⟩
  rw [← retained] at n a v
  refine ⟨R,r,p,principal_eight v p (fun _ q => q.2) n a,?_⟩
  rw [label_rank,← retained]
  exact a

theorem generator_count (G : J → Set I) :
    (∀ j, G j = ∅) ∨ (∃ i, Abundant (generated G) i) ∨ 8 ≤ (Set.range G).ncard := by
  rcases generator_barrier G with h|a|⟨R,_,_,b,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl a)
  exact Or.inr (Or.inr (b.trans (Set.ncard_le_ncard (fun _ t => t.1))))

/-- Seven arbitrary sets either are all empty or have a column
occurring on at least half of their distinct unions. -/
theorem seven (G : Fin 7 → Set I) :
    (∀ j, G j = ∅) ∨ ∃ i, Abundant (generated G) i := by
  have l : Set.range G ⊆ G '' Set.univ := by
    rintro _ ⟨j,rfl⟩
    exact ⟨j,Set.mem_univ _,rfl⟩
  have t := (Set.ncard_le_ncard l).trans Set.ncard_image_le
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at t
  rcases generator_count G with h|a|b
  · exact Or.inl h
  · exact Or.inr a
  omega

/-- A marked entry makes the seven-row construction nontrivial. -/
theorem seven_marked (G : Fin 7 → Set I) (z : I) :
    ∃ i, Abundant (generated (fun j => if j = 0 then insert z (G j) else G j)) i := by
  refine (seven _).resolve_left fun h => ?_
  have b := h 0
  rw [if_pos rfl] at b
  exact Set.notMem_empty z (b ▸ Set.mem_insert z (G 0))

#print axioms generator_barrier
#print axioms generator_count
#print axioms seven
#print axioms seven_marked

end GaloisForLFunctions.HTGeometry.Distinctions.Families
