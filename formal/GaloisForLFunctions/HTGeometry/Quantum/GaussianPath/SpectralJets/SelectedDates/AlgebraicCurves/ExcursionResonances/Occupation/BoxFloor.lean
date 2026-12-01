import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.Occupation.RationalBox
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.Occupation.ProjectedClock

/-! # A positive fraction of first-wait ticks in a full forward phase box -/

open Finset Set MeasureTheory Filter Topology
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open AdaptiveSampling EntrySensitivity.PrescribedCharacters
open private count_eq from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.Occupation.RationalBox
noncomputable section

/-- Sampling from the closing endpoint controls the rational pivot even if
it is frozen. Every other coordinate contributes exactly one arc factor. -/
theorem first_wait_box_floor {I : Type*} [Fintype I] [DecidableEq I] (E : I → ℝ)
    (i j : I) (hij : i≠j) (v τ : ℝ) (r : Icc (0:ℝ) (1/2))
    (hgap : ∃ l : ℤ, v*(E i-E j)=2*Real.pi*((l:ℝ)+(r:ℝ)))
    (hres : ∀ m : I → ℤ, (∑ p, m p)=0 →
      (∃ l : ℤ, τ*(∑ p, (m p:ℝ)*E p)=2*Real.pi*l) → ∀ p, m p=m i*pairCharge i j p) :
    ∃ (hit : ℕ → Prop) (p : ℝ), (r:ℝ)^(Fintype.card I-1)≤p ∧
      Tendsto (fun n : ℕ => (Nat.count hit n:ℝ)/n) atTop (𝓝 p) ∧
      ∀ n, hit n → ∀ z, finiteClockPhasePoint (projectiveFrequency E j) (v+(n:ℝ)*τ) z∈forwardUnitArc r := by
  let J := {z : I // z≠j}
  let z₀ : J := ⟨i,hij⟩
  let D := {z : J // z≠z₀}
  have hJ : Fintype.card J=Fintype.card I-1 := by
    rw [Fintype.card_subtype_compl (fun z => z=j),Fintype.card_subtype_eq]
  rcases free_or_rational E i j τ hres with hf|⟨q,hq⟩
  · let good (n : ℕ) := ∀ z : J, finiteClockPhasePoint (projectiveFrequency E j) (v+(n:ℝ)*τ) z∈forwardUnitArc r
    refine ⟨good,(r:ℝ)^Fintype.card J,?_,?_,fun _ h => h⟩
    · rw [hJ]
    · exact (box_count (projectiveFrequency E j) v τ hf r).congr fun n =>
        congrArg (fun k : ℕ => (k:ℝ)/n) (count_eq good _ _ n)
  let w (d : D) := E d.val.val-E j
  have hf := outside_free E i j hij τ hres q.den q.den_pos
  obtain ⟨p,hp,hh⟩ := rational_box_count w v τ q hf r
  have hD : Fintype.card D+1=Fintype.card J := by
    have hcard : Fintype.card D=Fintype.card J-1 := by
      rw [Fintype.card_subtype_compl (fun z => z=z₀),Fintype.card_subtype_eq]
    have hpos : 0<Fintype.card J := Fintype.card_pos_iff.mpr ⟨z₀⟩
    omega
  let good (n : ℕ) := ((r.val:UnitAddCircle)+n • ((q:ℝ):UnitAddCircle))∈forwardUnitArc r ∧
    ∀ z : D, finiteClockPhasePoint w (v+(n:ℝ)*τ) z∈forwardUnitArc r
  refine ⟨good,p,by simpa only [hD,hJ] using hp,?_,?_⟩
  · exact hh.congr fun n => congrArg (fun k : ℕ => (k:ℝ)/n) (count_eq good _ _ n)
  intro n hn z
  by_cases he : z=z₀
  · subst z
    obtain ⟨l,hl⟩ := hgap
    have hv : v*(E i-E j)/(2*Real.pi)=(l:ℝ)+(r:ℝ) :=
      (div_eq_iff two_pi_pos.ne').mpr (hl.trans (mul_comm _ _))
    have ht : (v+(n:ℝ)*τ)*(E i-E j)/(2*Real.pi)=(l:ℝ)+(r:ℝ)+(n:ℝ)*(q:ℝ) := by
      rw [←hv,←hq]
      ring
    change (((v+(n:ℝ)*τ)*(E i-E j)/(2*Real.pi):ℝ):UnitAddCircle)∈forwardUnitArc r
    rw [ht,AddCircle.coe_add,AddCircle.coe_add,coe_int_circle_eq_zero,zero_add,←nsmul_eq_mul,AddCircle.coe_nsmul]
    exact hn.1
  · exact hn.2 ⟨z,he⟩

#print axioms first_wait_box_floor
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
