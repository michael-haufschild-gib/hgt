import GaloisForLFunctions.HTGeometry.UniformObservations.SignThresholds
import GaloisForLFunctions.HTGeometry.UniformObservations.ChartTables
import GaloisForLFunctions.HTGeometry.UniformObservations.MeanDefect

/-!
# The obstruction to a single binary reading

A line has the largest possible score at every input. Averaging over
labellings puts a square below any other rectangle of the same size.
Consequently for any proposed input a rectangle can be labelled so its
bit agrees with either a line or a square.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading

open Mixture

variable {E I J : Type*} {N : Set (Set E)} {m : E → E → E}

theorem all_touch (x y : E) : Touch (∅ : Set (Set E)) x y := .inr (by simp)

theorem flat (E : Type*) : Binary.Responds (∅ : Set (Set E)) (fun x _ => x) :=
  ⟨fun _ _ _ => .inl rfl,fun _ _ _ => ⟨all_touch _ _,all_touch _ _⟩,
    fun _ _ _ _ => .inl rfl⟩

variable [Fintype E]

theorem flat_predicts (o : E) :
    Predicts (accepted (returned (∅ : Set (Set E)))) o := by
  left
  have h := partition (∅ : Set (Set E)) o
  simpa only [partners,all_touch,not_true_eq_false,filter_false,card_empty,add_zero] using h

theorem flat_le (h : Binary.Responds N m) :
    accepted (returned (∅ : Set (Set E))) ⊆ accepted (returned N) := by
  intro z h₀
  refine ⟨(Reality.reality_iff _).mpr h.pairs z,reading_nonneg h z,?_⟩
  have f : Fixed (∅ : Set (Set E)) z := by
    intro x y
    rw [signal,Matrix.of_apply,if_pos (all_touch x y)]
  exact (h.pairs.lossless.upper z).trans
    ((((flat E).pairs.lossless.maximal_iff z).mpr f).ge.trans h₀.2.2)

private theorem relabel_cross (e : E ≃ I × J) (σ : Equiv.Perm E) (x y : E) :
    cross (σ.symm.trans e) (σ x) (σ y) = σ (cross e x y) := by
  apply (σ.symm.trans e).injective
  rw [cross_eq]
  simp only [Equiv.trans_apply,σ.symm_apply_apply,cross_eq]

theorem relabel (e : E ≃ I × J) (σ : Equiv.Perm E) (z : E → ℂ) :
    returned (arranged e) (z ∘ σ) = returned (arranged (σ.symm.trans e)) z := by
  rw [returned_eq,returned_eq]
  refine Fintype.sum_equiv (σ.prodCongr σ) _ _ (fun p => ?_)
  change signal _ _ p.1 p.2 * _ = signal _ _ (σ p.1) (σ p.2) * conj (z (σ p.1) * z (σ p.2))
  rw [(responds e).signal_eq,(responds (σ.symm.trans e)).signal_eq,relabel_cross,relabel_cross]
  rfl

variable {d a b : ℕ}

theorem partners_arranged (f : E ≃ Fin a × Fin b) (x : E) :
    a+b + partners (arranged f) x = Fintype.card E + 1 := by
  have h := (dimensions f x).1
  rw [Fintype.card_fin,Fintype.card_fin] at h
  have t := partition (arranged f) x
  omega

theorem square_below (e : E ≃ Fin d × Fin d) (f : E ≃ Fin a × Fin b) (z : E → ℂ) :
    ∃ σ : Equiv.Perm E, z ∈ accepted (returned (arranged (σ.symm.trans f))) →
        z ∈ accepted (returned (arranged (σ.symm.trans e))) := by
  have eq : d*d = a*b := by
    have l := (Fintype.card_congr e).symm.trans (Fintype.card_congr f)
    simpa only [Fintype.card_prod,Fintype.card_fin] using l
  have le : ∀ x : E, partners (arranged f) x ≤ partners (arranged e) x := by
    intro x
    have l := partners_arranged e x
    have r := partners_arranged f x
    have u := square_bound a b d eq
    omega
  obtain ⟨σ,t⟩ := compare_scores (responds e).pairs (responds f).pairs le z
  rw [relabel,relabel] at t
  have h := responds (σ.symm.trans e)
  exact ⟨σ,fun u => ⟨(Reality.reality_iff _).mpr h.pairs _,reading_nonneg h z,t.trans u.2.2⟩⟩

/-- The input can be any complex vector. No choice of labelling is
promised to the tester, even though the reference is fixed. -/
theorem ambiguous (o : E) (e : E ≃ Fin d × Fin d) (f : E ≃ Fin a × Fin b)
    (l : a ≠ 1) (r : b ≠ 1) (ne : a ≠ b) (z : E → ℂ) :
    ∃ N M : Set (Set E), Mixes (accepted (returned N)) ∧ Mixes (accepted (returned M)) ∧
      Predicts (accepted (returned N)) o ∧ ¬ Predicts (accepted (returned M)) o ∧
      (z ∈ accepted (returned N) ↔ z ∈ accepted (returned M)) := by
  obtain ⟨σ,u⟩ := square_below e f z
  let g := σ.symm.trans f
  have bad : ¬ Predicts (accepted (returned (arranged g))) o := by
    rw [prediction,Fintype.card_fin,Fintype.card_fin]
    exact fun t => ne ((t.resolve_left l).resolve_left r)
  by_cases p : z ∈ accepted (returned (arranged g))
  · exact ⟨_,_,closed_table (σ.symm.trans e),closed_table g,
      (prediction _ _).mpr (.inr (.inr rfl)),bad,iff_of_true (u p) p⟩
  exact ⟨_,_,closed (flat E),closed_table g,flat_predicts o,bad,
    iff_of_false (fun v => p (flat_le (responds g) v)) p⟩

#print axioms flat_predicts
#print axioms flat_le
#print axioms relabel
#print axioms square_below
#print axioms ambiguous

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading
