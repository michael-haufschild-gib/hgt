import GaloisForLFunctions.HTGeometry.UniformObservations.VisibleRates
import GaloisForLFunctions.HTGeometry.UniformObservations.OriginCount
import GaloisForLFunctions.HTGeometry.UniformObservations.Recurrence
import GaloisForLFunctions.HTGeometry.PhaseGridApproximation

/-!
# When the acceptance set forces exact recurrence

With one elementary reference, every compatible continuous linear motion
returns exactly on a square or a single axis. In every other rectangle,
motions of both positive temporal ranks approximate each compatible motion
on any bounded time interval, with the acceptance set and reference fixed.
The rank comes from the actual energy packet on all alternatives.
-/

open Filter Set
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion

open Mixture Intrinsic

variable {E : Type*} [Fintype E] {N : Set (Set E)} {m : E → E → E}
    (h : Binary.Responds N m)

theorem repeats_iff (o : E) (a b : ℝ) :
    Repeats (rotation h o a b) ↔ rationalCoordinateRank (visible h a b) ≤ 1 := by
  let F : Fin (2+1) → ℝ := Fin.cases 0 (visible h a b)
  have zero : F 0 = 0 := rfl
  have succ (j : Fin 2) : F j.succ = visible h a b j := by simp only [F,Fin.cases_succ]
  have q : Repeats (rotation h o a b) ↔ HasPositiveProjectiveReturn F := by
    unfold Repeats HasPositiveProjectiveReturn
    refine exists_congr fun t => and_congr_right fun _ => ?_
    rw [by_two]
    simp only [zero,succ,sub_zero,oscillation_one_iff]
  have gap : (fun j : Fin 2 => F j.succ - F 0) = visible h a b := by
    funext j
    rw [succ,zero,sub_zero]
  rw [q,hasPositiveProjectiveReturn_iff_gapRank_le_one,gap]

variable {d : ℕ}

/-- Use any enumeration with the reference at index zero. -/
def levels (e : Fin (d+1) ≃ E) (a b : ℝ) (i : Fin (d+1)) := energy h (e 0) a b (e i)

theorem temporal_rank (e : Fin (d+1) ≃ E) (a b : ℝ) :
    projectiveTemporalRank (levels h e a b) = rationalCoordinateRank (visible h a b) := by
  have z : levels h e a b 0 = 0 := energy_self h _ _ _
  have eq : visibleGapSubspace (projectiveGapPacket (levels h e a b)) =
      Submodule.span ℚ (Set.range (energy h (e 0) a b)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rw [projectiveGapPacket,z,sub_zero]
      exact Submodule.subset_span ⟨e j.succ,rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective x
    have t := anchoredGap_mem_projectiveGapSubspace (levels h e a b) i
    rw [z,sub_zero] at t
    exact t
  change Module.finrank ℚ (visibleGapSubspace (projectiveGapPacket (levels h e a b))) = _
  rw [eq,rate_space]
  rfl

theorem exponent (e : Fin (d+1) ≃ E) (a b : ℝ) :
    Tendsto (fun ε => Real.log (projectiveCompletedReturnFraction (levels h e a b) ε) /
      Real.log ε) (nhdsWithin 0 (Ioi 0))
      (nhds (rationalCoordinateRank (visible h a b) : ℝ)) := by
  have eq := Nat.sub_eq_of_eq_add (projectiveTemporalRank_add_relationRank (levels h e a b)).symm
  rw [temporal_rank] at eq
  have t := projectiveRecurrenceOccupation_constraint_conservation (levels h e a b)
  rwa [eq] at t

/-- Uniform relative error at each coordinate, hence on all amplitudes.
A zero coordinate remains exactly zero for both evolutions. -/
def CloseOn (T η : ℝ) (U V : Path E) : Prop :=
  ∀ t : ℝ, |t| ≤ T → ∀ z x, ‖U t z x - V t z x‖ ≤ η * ‖z x‖

omit [Fintype E] in
theorem close_of_rates (o : E) {T η a b c f : ℝ} (p : 0 < T)
    (k : dist a c + dist b f < η / T) :
    CloseOn T η (rotation h o a b) (rotation h o c f) := by
  intro t u z x
  rw [rotation_at,rotation_at,← sub_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_exp_sub_exp_le (t * energy h o a b x) (t * energy h o c f x)).trans ?_
  rw [← mul_sub,abs_mul,← Real.dist_eq]
  have v := mul_le_mul u (energy_change h o a b c f x) dist_nonneg p.le
  exact v.trans (by rw [mul_comm T]; exact (lt_div_iff₀ p).mp k |>.le)

/-- Both recurrence types occur in every finite observation window
of every compatible motion, within the same symmetry class. -/
theorem near_rank (o : E) (l : Fintype.card h.roles.L ≠ 1)
    (r : Fintype.card h.roles.R ≠ 1) (n : Fintype.card h.roles.L ≠ Fintype.card h.roles.R)
    {U : Path E} (u : Evolves (accepted (returned N)) (point o) U)
    {k : ℕ} (kp : 0 < k) (kb : k ≤ 2) {T η : ℝ} (p : 0 < T) (v : 0 < η) :
    ∃ a b, Evolves (accepted (returned N)) (point o) (rotation h o a b) ∧
      CloseOn T η (rotation h o a b) U ∧
      rationalCoordinateRank (visible h a b) = k ∧ (Repeats (rotation h o a b) ↔ k ≤ 1) := by
  obtain ⟨c,f,_,rfl⟩ := (evolves_iff h o U).mp u
  obtain ⟨g,rank,_,_,near⟩ := exists_injective_exactRank_close kp kb ![c,f] (half_pos (div_pos v p))
  have q : dist (g 0) c + dist (g 1) f < η / T :=
    (add_lt_add (near 0) (near 1)).trans_eq (add_halves _)
  have same : visible h (g 0) (g 1) = g := by
    rw [visible_pair h l r,funext_iff,Fin.forall_fin_two]
    exact ⟨rfl,rfl⟩
  refine ⟨g 0,g 1,evolves h o _ _ (fun e => (n e).elim),close_of_rates h o p q,?_,?_⟩
  · rwa [same]
  rw [repeats_iff,same,rank]

theorem forces_iff (o : E) :
    ForcesReturn (accepted (returned N)) (point o) ↔
      Fintype.card h.roles.L = 1 ∨ Fintype.card h.roles.R = 1 ∨
        Fintype.card h.roles.L = Fintype.card h.roles.R := by
  refine ⟨fun f => ?_,one_rate h o⟩
  by_contra bad
  obtain ⟨l,r,n⟩ := (show Fintype.card h.roles.L ≠ 1 ∧ Fintype.card h.roles.R ≠ 1 ∧
    Fintype.card h.roles.L ≠ Fintype.card h.roles.R from by simpa only [not_or] using bad)
  obtain ⟨_,_,u,_,_,e⟩ := near_rank h o l r n (evolves h o 0 0 (fun _ => rfl))
    two_pos le_rfl (T := 1) (η := 1) one_pos one_pos
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (e.mp (f _ u))

private theorem ordered (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (a = 1 ∨ b = 1 ∨ a = b) ↔ min a b = 1 ∨ min a b = max a b := by omega

/-- All quantities on the right are reconstructed from one membership set.
The reference may be any original alternative. -/
theorem measured (o : E) (g : Mixes (accepted (returned N)))
    {R : (E → ℂ) → ℂ} (read : Reads (accepted (returned N)) R) {a b : ℕ} (s : Sides R a b) :
    ForcesReturn (accepted (returned N)) (point o) ↔ a = 1 ∨ a = b := by
  letI : Nonempty E := ⟨o⟩
  obtain ⟨m,k⟩ := g.responds
  rw [read.unique g.reads,sides_iff k] at s
  rw [forces_iff k o,s.1,s.2]
  exact ordered _ _ Fintype.card_pos Fintype.card_pos

/-- One input for each other label suffices. No coordinate system,
orientation, scalar interpolation or time observation is required. -/
theorem count_test (o : E) (g : Mixes (accepted (returned N))) :
    ForcesReturn (accepted (returned N)) (point o) ↔
      Reading.Predicts (accepted (returned N)) o := by
  obtain ⟨_,k⟩ := g.responds
  exact (forces_iff k o).trans (Reading.predicts_iff k o).symm

#print axioms count_test
#print axioms repeats_iff
#print axioms temporal_rank
#print axioms exponent
#print axioms close_of_rates
#print axioms near_rank
#print axioms forces_iff
#print axioms measured

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion
