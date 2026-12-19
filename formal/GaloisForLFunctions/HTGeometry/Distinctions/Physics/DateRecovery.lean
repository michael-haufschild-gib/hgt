import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Snapshots
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.GapRecovery

/-!
# Two finite sampling thresholds for labelled spectra

An incommensurate pair of dates recovers the full projective relation
lattice. A pairwise incommensurate triple recovers every numerical
gap up to one common reflection. Neither criterion can be weakened
even with arbitrary normalized populations.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Sampling _root_.HTGeometry

variable {X : Type*} [Fintype X] [DecidableEq X] {T : Finset ℝ} {E F : X → ℝ}

private theorem all_rows (E : X → ℝ) (a : X) :
    ∃ b : ℝ → X, (∀ t, Pivot t E a (b t)) ∧
      ∀ F (T : Finset ℝ), TripleDates T →
        ((∀ t ∈ T, SameRows E F t a (b t)) ↔ Sampling.Congruent E F) := by
  choose b h using fun t : ℝ => exists_pivot t E a
  refine ⟨b,h,fun F T d => ?_⟩
  simp only [SameRows,pair_snapshot]
  exact ⟨fun r => recover_rows (a := a) d (fun t m => ⟨b t,h t,r t m⟩),
    fun e t _ => ⟨fun i => congruent_readings e t i a,
      fun i => congruent_readings e t i (b t)⟩⟩

/-- An explicit universal schedule for numerical recovery, including
the rule selecting the second row from the first one. -/
theorem three_snapshots (E : X → ℝ) (a : X) :
    ∃ b : ℝ → X, (∀ t, Pivot t E a (b t)) ∧
      ∀ F, ((∀ t ∈ ({1,Real.sqrt 2,1+Real.sqrt 2} : Finset ℝ),
        SameRows E F t a (b t)) ↔ Sampling.Congruent E F) := by
  obtain ⟨b,p,h⟩ := all_rows E a
  exact ⟨b,p,fun F => h F _ explicit_triple⟩

omit [DecidableEq X] in
theorem congruent_iff [Nonempty X] (d : TripleDates T) :
    Sampling.Congruent E F ↔ ∀ t ∈ T, ∀ w, Probability w → snapshot w E t = snapshot w F t := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  obtain ⟨b,_,r⟩ := all_rows E a
  simp only [all_preparations_iff,SamePairs,pair_snapshot]
  refine ⟨fun h t _ => congruent_readings h t,fun e => (r F T d).mp ?_⟩
  simp only [SameRows,pair_snapshot]
  exact fun t m => ⟨fun i => e t m i a,fun i => e t m i (b t)⟩

/-- Exactly the sets of dates that identify all real gaps. -/
theorem gap_dates (X : Type*) [Fintype X] [Nontrivial X] (T : Finset ℝ) :
    (∀ E F : X → ℝ, (∀ t ∈ T, ∀ w, Probability w → snapshot w E t = snapshot w F t) →
      Sampling.Congruent E F) ↔ TripleDates T := by
  classical
  refine ⟨fun h => Classical.byContradiction fun n => ?_,fun d _ _ => (congruent_iff d).mpr⟩
  obtain ⟨E,F,e,k⟩ := missed_dates (X := X) n
  exact e (h E F (fun t m w _ => by rw [snapshot_eq,snapshot_eq,k t m w]))

private theorem equal_labels (E : X → ℝ) (i j : X) :
    Scalar.transfer i j ∈ projectiveSpectralRelationLattice E ↔ E i = E j := by
  rw [mem_projectiveSpectralRelationLattice_iff,SpectralCharacterBalanced,
    and_iff_right (Scalar.transfer_balanced i j)]
  simp [finiteTorusCharacterDetuning,Scalar.transfer,sub_mul,sum_sub_distrib,ite_mul,sub_eq_zero]

/-- Exactly the sets of dates that identify all integral relations. -/
theorem relation_dates (X : Type*) [Fintype X] [Nontrivial X] (T : Finset ℝ) :
    (∀ E F : X → ℝ, (∀ t ∈ T, ∀ w, Probability w → snapshot w E t = snapshot w F t) →
      projectiveSpectralRelationLattice E = projectiveSpectralRelationLattice F) ↔
        PairDates T := by
  classical
  constructor
  · intro h
    by_contra n
    obtain ⟨p,nz,m⟩ := common_period n
    obtain ⟨i,j,d⟩ := exists_pair_ne X
    let E := fun _ : X => (0 : ℝ)
    let F := fun k => if k = i then p else 0
    have same (t) (a : t ∈ T) (w : X → ℝ) : wave w F t = wave w E t := by
      apply sum_congr rfl
      intro k _
      by_cases e : k = i <;> simp [E,F,e,show
        phaseClockValue t p = phaseClockValue t 0 from m t a]
    have e := h E F (fun t a w _ => by rw [snapshot_eq,snapshot_eq,survival,survival,same t a])
    have u := (equal_labels E i j).mpr rfl
    rw [e] at u
    exact nz (by simpa [F,d.symm] using (equal_labels F i j).mp u)
  rintro ⟨t,a,u,b,nt,r⟩ E F h
  exact two_snapshots nt r (all_preparations_iff.mp (h t a)) (all_preparations_iff.mp (h u b))

omit [DecidableEq X] in
private theorem equal_detuning (h : EqualGaps E F) (a : X)
    (z : X → ℤ) (b : SpectralCharacterBalanced z) :
    finiteTorusCharacterDetuning z E = finiteTorusCharacterDetuning z F := by
  have zero : ∑ i, (z i : ℝ) = 0 := by
    rw [← Int.cast_sum,show ∑ i, z i = 0 from b,Int.cast_zero]
  have d (D : X → ℝ) :
      (∑ i, (z i : ℝ) * (D i - D a)) = finiteTorusCharacterDetuning z D := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,zero,zero_mul,sub_zero,finiteTorusCharacterDetuning]
  rw [← d E,← d F]
  exact sum_congr rfl fun i _ => by rw [h i a]

/-- The common sign applies to every nonconstant interaction coefficient. -/
theorem all_coefficients (V : Type*) [Fintype V] [DecidableEq V] (E : Finset V → ℝ) :
    ∃ b : ℝ → Finset V, (∀ t, Pivot t E ∅ (b t)) ∧
      ∀ F, (∀ t ∈ ({1,Real.sqrt 2,1+Real.sqrt 2} : Finset ℝ), SameRows E F t ∅ (b t)) →
        ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ ∀ s : Finset V, s.Nonempty →
          finiteTorusCharacterDetuning (contrast s) E =
            r * finiteTorusCharacterDetuning (contrast s) F := by
  obtain ⟨b,p,h⟩ := three_snapshots E ∅
  refine ⟨b,p,fun F e => ?_⟩
  rcases (h F).mp e with u|u
  · refine ⟨1,.inl rfl,fun s a => ?_⟩
    rw [one_mul]
    exact equal_detuning u ∅ _ (contrast_balanced a)
  refine ⟨-1,.inr rfl,fun s a => ?_⟩
  rw [equal_detuning u ∅ _ (contrast_balanced a)]
  simp only [finiteTorusCharacterDetuning,Pi.neg_apply,mul_neg,sum_neg_distrib,neg_mul,one_mul]

#print axioms three_snapshots
#print axioms congruent_iff
#print axioms gap_dates
#print axioms relation_dates
#print axioms all_coefficients

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
