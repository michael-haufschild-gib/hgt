import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Swaps

/-! # Distance to an open set in the coordinate metric

The minimum number of coordinates which must be resampled to
enter the open set is upper semicontinuous. Its change under
one coordinate replacement has absolute value at most one. -/

open MeasureTheory Finset Set
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
noncomputable section
variable {I : Type} [Fintype I]
variable {G : Set (I → ℝ)}

private theorem feasible (g : G.Nonempty) (x : I → ℝ) :
    ∃ n : ℕ, ∃ s : Finset I, s.card = n ∧ ∃ y ∈ G, ∀ j ∉ s, y j = x j :=
  ⟨_,Finset.univ,rfl,g.choose,g.choose_spec,fun _ hj => (hj (Finset.mem_univ _)).elim⟩

open scoped Classical in
def changes (g : G.Nonempty) (x : I → ℝ) : ℝ := Nat.find (feasible g x)

theorem achieve (g : G.Nonempty) (x : I → ℝ) :
    ∃ s : Finset I, (s.card:ℝ) = changes g x ∧ ∃ y ∈ G, ∀ j ∉ s, y j = x j := by
  classical
  obtain ⟨s,hs,hy⟩ := Nat.find_spec (feasible g x)
  exact ⟨s,congrArg Nat.cast hs,hy⟩

theorem changes_le (g : G.Nonempty) {x y : I → ℝ} (s : Finset I) (hy : y ∈ G)
    (h : ∀ j ∉ s, y j = x j) : changes g x ≤ s.card := by
  classical
  exact Nat.cast_le.mpr (Nat.find_min' (feasible g x) ⟨s,rfl,y,hy,h⟩)

theorem changes_zero (g : G.Nonempty) {x : I → ℝ} (hx : x ∈ G) : changes g x = 0 := by
  have h := changes_le (x:=x) g ∅ hx fun _ _ => rfl
  rw [Finset.card_empty,Nat.cast_zero] at h
  exact le_antisymm h (Nat.cast_nonneg _)

variable [DecidableEq I]

theorem changes_measurable (g : G.Nonempty) (hg : IsOpen G) :
    Measurable (changes g) := by
  refine measurable_of_Iio fun a => IsOpen.measurableSet (isOpen_iff_forall_mem_open.mpr ?_)
  intro x hx
  obtain ⟨s,hs,y,hy,h⟩ := achieve g x
  let f (z : I → ℝ) (i : I) := if i ∈ s then y i else z i
  have hc : Continuous f := by
    refine continuous_pi fun j => ?_
    by_cases hj : j ∈ s
    · simp only [f,if_pos hj]
      exact continuous_const
    · simp only [f,if_neg hj]
      exact continuous_apply j
  have he : f x = y := by
    funext j
    unfold f
    split
    · rfl
    next hj => exact (h j hj).symm
  refine ⟨f ⁻¹' G,?_,hg.preimage hc,show f x ∈ G from he.symm ▸ hy⟩
  intro z hz
  exact lt_of_le_of_lt (changes_le (x:=z) g s (show f z ∈ G from hz)
    (fun j hj => if_neg hj)) (hs.trans_lt (show changes g x < a from hx))

private theorem one_change (g : G.Nonempty) {x z : I → ℝ} (i : I)
    (h : ∀ j, j ≠ i → x j = z j) : changes g x ≤ changes g z + 1 := by
  obtain ⟨s,hs,y,hy,hz⟩ := achieve g z
  have hb := card_insert_le i s
  rw [←hs]
  apply (changes_le (x:=x) g (insert i s) hy ?_).trans (by exact_mod_cast hb)
  intro j hj
  have h₁ : j ≠ i := fun he => hj (Finset.mem_insert.mpr (Or.inl he))
  have h₂ : j ∉ s := fun he => hj (Finset.mem_insert.mpr (Or.inr he))
  exact (hz j h₂).trans (h j h₁).symm

def difference (g : G.Nonempty) (z : Pairs I) :=
  changes g (fun j => (z j).1) - changes g (fun j => (z j).2)

theorem difference_measurable (g : G.Nonempty) (hg : IsOpen G) :
    Measurable (difference g) := by
  have hm := changes_measurable g hg
  exact (hm.comp (measurable_pi_lambda _ fun j => (measurable_pi_apply j).fst)).sub
    (hm.comp (measurable_pi_lambda _ fun j => (measurable_pi_apply j).snd))

private theorem difference_flip (g : G.Nonempty) (i : I) (z : Pairs I) :
    |difference g z - difference g (flipAt i z)| ≤ 2 := by
  have he (p : ℝ × ℝ → ℝ) (j) (hj : j ≠ i) : p (z j) = p (flipAt i z j) := by
    rw [flipAt,if_neg hj]
  have hu (p : ℝ × ℝ → ℝ) := one_change (x:=fun j => p (z j))
    (z:=fun j => p (flipAt i z j)) g i (he p)
  have hl (p : ℝ × ℝ → ℝ) := one_change (x:=fun j => p (flipAt i z j))
    (z:=fun j => p (z j)) g i (fun j hj => (he p j hj).symm)
  unfold difference
  exact abs_le.mpr ⟨by linarith only [hl Prod.fst,hu Prod.snd],
    by linarith only [hu Prod.fst,hl Prod.snd]⟩

theorem difference_moment (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (g : G.Nonempty) (hg : IsOpen G) (t : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (t*difference g z)) ∂Measure.pi (fun _ => ν.prod ν)) ≤
      ENNReal.ofReal (Real.exp (Fintype.card I*t^2)) := by
  rw [←Finset.card_univ]
  refine swap_moment ν t Finset.univ _ (difference_measurable g hg) ?_
    (difference_flip g) (fun i hi => (hi (Finset.mem_univ i)).elim)
  intro z
  unfold difference reverseAll
  exact (neg_sub _ _).symm

#print axioms changes_measurable
#print axioms difference_moment

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
