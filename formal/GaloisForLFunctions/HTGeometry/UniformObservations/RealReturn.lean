import GaloisForLFunctions.HTGeometry.UniformObservations.PhaseBalance

/-!
# Reality forces the exchange of pairs

Local pulses require two compatible common blockers for every compatible
pair. The total imaginary part at full illumination then forces exactly
two. These facts give reciprocity and hence conservation of squared
length on every complex input, including inputs never tested.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reality

open Activation

variable {E : Type*} [Fintype E] {N : Set (Set E)} {x y a b : E}

def RealReturn (N : Set (Set E)) : Prop := ∀ z, (returned N z).im = 0

/-- Only signs of local readings and one total are compared. -/
def Tests (N : Set (Set E)) : Prop :=
  (∀ x y, ¬ Touch N x y → 0 ≤ (returned N (pulse (support N x y) x)).im) ∧
  ∑ t : E, (returned N (pulse Set.univ t)).im ≤ 0

theorem RealReturn.tests (h : RealReturn N) : Tests N :=
  ⟨fun _ _ _ => (h _).ge,by simp only [h _,sum_const_zero,le_refl]⟩

/-- With no compatible pair among the blockers, the only imaginary
contributions are the two orders of the illuminated ends, both −1. -/
theorem alternatives (n : ¬Touch N x y)
    (h : 0 ≤ (returned N (pulse (support N x y) x)).im) :
    ∃ a b, ¬ Touch N a b ∧ (Touch N x a ∧ Touch N a y) ∧ Touch N x b ∧ Touch N b y := by
  by_contra no
  let z := pulse (support N x y) x
  have miss (t : E) (e : t ∉ support N x y) : z t = 0 := if_neg e
  have le (p : E × E) (_ : p ∈ univ) : contribution N z p.1 p.2 ≤ 0 := by
    obtain ⟨a,b⟩ := p
    change contribution N z a b ≤ 0
    by_cases t : Touch N a b
    · exact (touching t z).le
    by_cases u : a ∈ support N x y
    case neg => exact (missing miss (.inl u) N).le
    by_cases v : b ∈ support N x y
    case neg => exact (missing miss (.inr v) N).le
    rcases u with rfl|rfl|u <;> rcases v with rfl|rfl|v
    · exact (t (.inl rfl)).elim
    · exact (on_pair n).1.trans_le (by norm_num)
    · exact (t v.1).elim
    · exact (on_pair n).2.trans_le (by norm_num)
    · exact (t (.inl rfl)).elim
    · exact (t v.2.flip).elim
    · exact (t u.1.flip).elim
    · exact (t u.2).elim
    · exact (no ⟨a,b,t,u,v⟩).elim
  rw [imaginary] at h
  exact (not_lt_of_ge h) (sum_neg' le ⟨(x,y),mem_univ _,(on_pair n).1.trans_lt (by norm_num)⟩)

theorem inside (u : Touch N x a ∧ Touch N a y) (v : Touch N x b ∧ Touch N b y) :
    ({a,b} : Finset E) ⊆ neighbours N x y := by
  intro t p
  rw [mem_insert,mem_singleton] at p
  rcases p with rfl|rfl
  · exact mem_filter.mpr ⟨mem_univ _,u⟩
  · exact mem_filter.mpr ⟨mem_univ _,v⟩

theorem Tests.lower (h : Tests N) (n : ¬ Touch N x y) :
    2 ≤ (neighbours N x y).card := by
  obtain ⟨a,b,d,u,v⟩ := alternatives n (h.1 _ _ n)
  rw [← card_pair (show a ≠ b from fun e => d (.inl e))]
  exact card_le_card (inside u v)

theorem Tests.two (h : Tests N) (n : ¬ Touch N x y) :
    (neighbours N x y).card = 2 := by
  have pos (p : E × E) (_ : p ∈ univ) : 0 ≤ excess N p.1 p.2 := by
    unfold excess
    split
    · exact le_rfl
    · next ne =>
      apply sub_nonneg.mpr
      exact_mod_cast h.lower ne
  have le := h.2
  rw [total] at le
  have k : excess N x y = 0 :=
    (sum_eq_zero_iff_of_nonneg pos).mp (le_antisymm le (sum_nonneg pos)) (x,y) (mem_univ _)
  rw [excess,if_neg n,sub_eq_zero] at k
  exact_mod_cast k

theorem Tests.pairs (h : Tests N) : Pairs N := by
  apply pairs_of_partners
  intro x y n
  obtain ⟨a,b,d,u,v⟩ := alternatives n (h.1 _ _ n)
  have eq : ({x,y} : Finset E) = neighbours N a b := by
    refine eq_of_subset_of_card_le (inside ⟨u.1.flip,v.1⟩ ⟨u.2,v.2.flip⟩) ?_
    rw [h.two d,card_pair (show x ≠ y from fun e => n (.inl e))]
  refine ⟨a,b,d,fun t => ?_⟩
  have w := Finset.ext_iff.mp eq t
  simpa only [neighbours,mem_filter,mem_univ,true_and,mem_insert,mem_singleton] using w.symm

theorem tests_iff (N : Set (Set E)) : Tests N ↔ Pairs N :=
  ⟨Tests.pairs,fun h => RealReturn.tests (fun z => conj_eq_iff_im.mp (h.real_return z))⟩

theorem reality_iff (N : Set (Set E)) : RealReturn N ↔ Pairs N :=
  ⟨fun h => h.tests.pairs,fun h z => conj_eq_iff_im.mp (h.real_return z)⟩

theorem reality_conservation (N : Set (Set E)) : RealReturn N ↔ Lossless N :=
  (reality_iff N).trans (lossless_iff N).symm

theorem RealReturn.bound (h : RealReturn N) (z : E → ℂ) :
    (returned N z).re ≤ (mass z)^2 := h.tests.pairs.lossless.upper z

#print axioms alternatives
#print axioms Tests.two
#print axioms Tests.pairs
#print axioms tests_iff
#print axioms reality_iff
#print axioms reality_conservation
#print axioms RealReturn.bound

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reality
