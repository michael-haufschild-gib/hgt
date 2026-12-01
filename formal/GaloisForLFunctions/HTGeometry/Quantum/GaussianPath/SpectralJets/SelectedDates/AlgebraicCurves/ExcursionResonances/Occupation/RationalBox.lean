import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.Occupation.ClosingResidues
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.Occupation.ForwardBox
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ResonantOccupation.ResidueCounts
import GaloisForLFunctions.HTGeometry.TorusCoveringNumbers

/-! # Exact box frequency with one rational endpoint rotation -/

open Set Filter Finset Topology
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open AdaptiveSampling
noncomputable section

/-- The pivot returns exactly after its denominator many ticks. -/
private theorem denominator_turn (q : ℚ) : q.den • ((q:ℝ):UnitAddCircle)=0 := by
  have hL : (q.den:ℝ)≠0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hv : (q.den:ℝ)*(q:ℝ)=q.num := by rw [Rat.cast_def]; field_simp
  rw [←AddCircle.coe_nsmul,nsmul_eq_mul,hv,coe_int_circle_eq_zero]

private theorem count_eq (P : ℕ → Prop) (a b : DecidablePred P) (n : ℕ) :
    @Nat.count P a n=@Nat.count P b n := congrArg (fun d => @Nat.count P d n) (Subsingleton.elim a b)

/-- With one rational pivot starting at the right endpoint and a free
complement on its denominator progression, the joint forward-box density
is at least one arc-length factor per coordinate. -/
theorem rational_box_count {I : Type*} [Fintype I] (w : I → ℝ) (a τ : ℝ) (q : ℚ)
    (hf : FreeAtStep w ((q.den:ℝ)*τ)) (r : Icc (0:ℝ) (1/2)) :
    let hit (j : ℕ) := ((r.val:UnitAddCircle)+j • ((q:ℝ):UnitAddCircle))∈forwardUnitArc r ∧
      ∀ i, finiteClockPhasePoint w (a+(j:ℝ)*τ) i∈forwardUnitArc r
    ∃ p ≥ (r:ℝ)^(Fintype.card I+1), Tendsto (fun n : ℕ => (Nat.count hit n:ℝ)/n) atTop (𝓝 p) := by
  classical
  intro hit
  let L := q.den
  let good (b : ℕ) := ((r.val:UnitAddCircle)+b • ((q:ℝ):UnitAddCircle))∈forwardUnitArc r
  let c := (r:ℝ)^Fintype.card I
  let v (b : ℕ) := if good b then c else 0
  have hL : 0<L := q.den_pos
  have hclock (b n : ℕ) : a+((L*n+b:ℕ):ℝ)*τ=(a+(b:ℝ)*τ)+(n:ℝ)*((L:ℝ)*τ) := by
    push_cast; ring
  have hperiod (b n : ℕ) : good (L*n+b) ↔ good b := by
    have hz : (L*n) • ((q:ℝ):UnitAddCircle)=0 := by
      rw [mul_nsmul,show L • ((q:ℝ):UnitAddCircle)=0 from denominator_turn q,nsmul_zero]
    simp only [good,add_nsmul,hz,zero_add]
  have hd (b : ℕ) (_ : b<L) : Tendsto (fun n : ℕ => (Nat.count (fun j => hit (L*j+b)) n:ℝ)/n)
      atTop (𝓝 (v b)) := by
    have ht (j : ℕ) : hit (L*j+b) ↔ good b ∧
        ∀ i, finiteClockPhasePoint w ((a+(b:ℝ)*τ)+(j:ℝ)*((L:ℝ)*τ)) i∈forwardUnitArc r :=
      (and_congr (hperiod b j) (by rw [hclock]))
    by_cases hg : good b
    · simpa only [ht,hg,true_and,v,if_pos,c] using (box_count w (a+(b:ℝ)*τ) ((L:ℝ)*τ) hf r :
        Tendsto _ atTop (𝓝 c))
    · simp only [ht,hg,false_and,Nat.count_false,Nat.cast_zero,zero_div,v,if_false,tendsto_const_nhds]
  let A := univ.filter fun j : Fin L => good j.val
  have hsum : (∑ b ∈ range L, v b)=(A.card:ℝ)*c := by
    rw [←Fin.sum_univ_eq_sum_range (fun j => v j)]
    change (∑ j : Fin L, if good j.val then c else 0)=_
    rw [←sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hr : (r:ℝ)<1 := r.2.2.trans_lt (by norm_num)
  have hcard : r.val*(L:ℝ)≤A.card :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast closing_residue_count q r r.2.1 hr)
  have hlim := ResonantOccupation.density_of_residue_densities hit hL v (fun b hb =>
    (hd b hb).congr fun n => congrArg (fun k : ℕ => (k:ℝ)/n) (count_eq _ _ _ n))
  refine ⟨_,?_,hlim.congr fun n => congrArg (fun k : ℕ => (k:ℝ)/n) (count_eq _ _ _ n)⟩
  rw [hsum]
  change (r:ℝ)^(Fintype.card I+1)≤(A.card:ℝ)*c/L
  rw [le_div_iff₀ (Nat.cast_pos.mpr hL),pow_succ]
  calc c*(r:ℝ)*(L:ℝ) = (r.val*L)*c := by ring
       _ ≤ (A.card:ℝ)*c := mul_le_mul_of_nonneg_right hcard (pow_nonneg r.2.1 _)

#print axioms rational_box_count
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
