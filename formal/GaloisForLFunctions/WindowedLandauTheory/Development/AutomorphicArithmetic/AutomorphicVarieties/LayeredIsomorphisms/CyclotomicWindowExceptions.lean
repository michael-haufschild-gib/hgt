import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.CyclotomicSelmerFirstBound
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.LayeredIsomorphisms.CyclotomicTowerWindowBounds
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicCentreSeparation

/-! Extract a set of exceptional integer weights from the p-adic centres. -/

open NumberField UpperTheory.V UpperTheory.V.Win UpperTheory.V.PropA UpperTheory.V.LDataCardLeFinrank

private theorem near1 (l : ℕ) [Fact l.Prime] (K : Type) [NormedField K]
    [NormedAlgebra ℚ_[l] K] [IsUltrametricDist K] (s : K) (Z a b : ℕ)
    (ha : a ≤ Z) (hb : b ≤ Z)
    (has : ‖s - (a : K)‖ < (l : ℝ) ^ (-(Nat.log l Z : ℤ)))
    (hbs : ‖s - (b : K)‖ < (l : ℝ) ^ (-(Nat.log l Z : ℤ))) : a = b := by
  have he : (b : K) - (a : K) = (s - (a : K)) + -(s - (b : K)) := by abel
  have h : ‖(b : K) - (a : K)‖ < (l : ℝ) ^ (-(Nat.log l Z : ℤ)) := by
    rw [he]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
    rw [norm_neg, max_lt_iff]
    exact ⟨has, hbs⟩
  have hnorm :
      ‖(b : K) - (a : K)‖ = ‖(b : ℤ_[l]) - (a : ℤ_[l])‖ := by
    rw [PadicInt.norm_def]
    rw [← map_natCast (algebraMap ℚ_[l] K) b, ← map_natCast (algebraMap ℚ_[l] K) a,
      ← map_sub, norm_algebraMap' K]
    push_cast <;> rfl
  rw [hnorm] at h
  rcases le_total a b with hab | hba
  · exact nat_eq_of_padicInt_sub_norm_lt hab hb h
  · exact (nat_eq_of_padicInt_sub_norm_lt hba ha (by simpa only [norm_sub_rev] using h)).symm

theorem UpperTheory.V.Win.exc :
    ∀ (l R : ℕ) [Fact l.Prime] (L₀ : Type) [Field L₀], ABound l R L₀ →
      ∃ c : ℕ, (∃ ζ : L₀, IsPrimitiveRoot ζ (l ^ c)) ∧ ∀ Z : ℕ, ∃ Exc : Finset ℕ, FirstBound l R c L₀ Z Exc := by
  intro l R _ L₀ _ h
  classical
  obtain ⟨⟨K, _, _, hU, c, R', s, hR', hζ, hb⟩, -⟩ := h
  refine ⟨c, hζ, fun Z => ?_⟩
  obtain ⟨near, hnear⟩ : ∃ near : Fin R' → Finset ℕ, near = fun i =>
      (Finset.Icc 1 Z : Finset ℕ).filter
        (fun e : ℕ => ‖s i - (e : K)‖ < (l : ℝ) ^ (-(Nat.log l Z : ℤ))) :=
    ⟨_, rfl⟩
  refine ⟨Finset.univ.biUnion near, ?_⟩
  unfold FirstBound
  refine ⟨?_, ?_⟩
  · have hone : ∀ i : Fin R', (near i).card ≤ 1 := by
      intro i
      rw [Finset.card_le_one]
      intro a ha b hb'
      rw [hnear] at ha hb'
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb'
      exact near1 l K (s i) Z a b ha.1.2 hb'.1.2 ha.2 hb'.2
    calc (Finset.univ.biUnion near).card ≤ ∑ i : Fin R', (near i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin R', 1 := Finset.sum_le_sum (fun i _ => hone i)
      _ = R' := by simp
      _ ≤ R := hR'
  · intro e he1 heZ hne m L₁ _ _ _ hL
    have hfar : ∀ i : Fin R', (l : ℝ) ^ (-(Nat.log l Z : ℤ)) ≤ ‖s i - (e : K)‖ := by
      intro i
      by_contra hlt
      push_neg at hlt
      apply hne
      rw [hnear]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨i, ⟨he1, heZ⟩, hlt⟩
    have h1 := hb e he1 m L₁ hL (Nat.log l Z) hfar
    exact h1.trans (by gcongr)

#print axioms UpperTheory.V.Win.exc
