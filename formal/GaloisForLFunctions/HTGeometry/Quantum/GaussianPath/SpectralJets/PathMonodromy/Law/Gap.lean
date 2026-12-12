import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.GapClock

/-! # Several simultaneous winding frequencies at one physical collision clock -/

open MeasureTheory Finset
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets.IsospectralFrames SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics

variable {I : Type} [Fintype I] [DecidableEq I] {r k : ℕ}

private def clockRowsAt (i j : I) (m : Fin r → Outside i j → ℝ) : Fin (r+1) → I → ℝ :=
  Fin.cons (fun a => (if a=i then 1 else 0) - (if a=j then 1 else 0))
    (fun t => SingleHarmonics.anchoredWeight i j (-m t))

private theorem clockRowsAt_balanced (i j : I) (m : Fin r → Outside i j → ℝ)
    (t : Fin (r+1)) : ∑ a, clockRowsAt i j m t a = 0 := by
  refine Fin.cases ?_ (fun s => ?_) t
  · simp [clockRowsAt,sum_sub_distrib]
  · exact anchored_balance i j (-m s)

private theorem clock_independent (i j : I) (hij : i ≠ j) (m : Fin r → Outside i j → ℝ)
    (hm : ∀ u, (∀ l, combine m u l = 0) → u = 0) :
    independentModConstants (clockRowsAt i j m) := by
  intro u hu
  have hzero (a : I) : combine (clockRowsAt i j m) u a = 0 := by
    have he : ∑ b, combine (clockRowsAt i j m) u b = 0 := by
      unfold combine
      rw [sum_comm]
      simp only [←mul_sum,clockRowsAt_balanced,mul_zero,sum_const_zero]
    simp only [fun b => hu b a,sum_const,card_univ,nsmul_eq_mul] at he
    haveI : Nonempty I := ⟨i⟩
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have htail : (fun t : Fin r => u t.succ) = 0 := by
    apply hm
    intro l
    have h := hzero l.val
    rw [combine,Fin.sum_univ_succ] at h
    simpa only [clockRowsAt,Fin.cons_zero,Fin.cons_succ,if_neg l.property.1,if_neg l.property.2,
      sub_self,mul_zero,zero_add,anchored_outside,Pi.neg_apply,mul_neg,sum_neg_distrib,neg_eq_zero,
      combine] using h
  have hfirst := hzero i
  rw [combine,Fin.sum_univ_succ] at hfirst
  have hs (t : Fin r) : u t.succ = 0 := congrFun htail t
  simp only [clockRowsAt,Fin.cons_zero,if_true,if_neg hij,sub_zero,mul_one,hs,
    zero_mul,sum_const_zero,add_zero] at hfirst
  exact funext fun a => Fin.cases (motive := fun b => u b = 0) hfirst hs a

def projections (k : ℕ) (i j : Level k) (m : Fin r → Outside i j → ℝ)
    (ω : PathPauliDisorder) (t : Fin r) :=
  ∑ l, m t l * gapFrequency k i j (sample k ω) l

def pivot (k : ℕ) (i j : Level k) (ω : PathPauliDisorder) :=
  levels (k+3) (sample k ω) i - levels (k+3) (sample k ω) j

private theorem pivot_eq (k : ℕ) (i j : Level k) (m : Fin r → Outside i j → ℝ)
    (ω : PathPauliDisorder) :
    observables k (clockRowsAt i j m) ω 0 = pivot k i j ω := by
  simp [observables,readings,clockRowsAt,mul_sub,mul_ite,sum_sub_distrib,pivot,levels]

private theorem projections_eq (k : ℕ) (i j : Level k) (m : Fin r → Outside i j → ℝ) :
    (fun ω => ratios (observables k (clockRowsAt i j m) ω)) = projections k i j m := by
  funext ω t
  let E := levels (k+3) (sample k ω)
  have hp : observables k (clockRowsAt i j m) ω 0 = E i - E j := pivot_eq k i j m ω
  rw [ratios,hp]
  have hv : observables k (clockRowsAt i j m) ω t.succ =
      ∑ a, SingleHarmonics.anchoredWeight i j (-m t) a * E a := by
    simp only [observables,readings,clockRowsAt,Fin.cons_succ,E]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [hv,←normalizedAction,anchored_action]
  simp only [projections,gapFrequency,Pi.neg_apply,neg_mul,mul_neg,E,levels]

/-- Independent real projections of the off-pair frequencies have a
joint density up to dimension 2K−2. -/
theorem projection_density (k : ℕ) (i j : Level k) (hij : i ≠ j) (hr : r ≤ 2*(k+3)-2)
    (m : Fin r → Outside i j → ℝ) (hm : ∀ u, (∀ l, combine m u l = 0) → u = 0) :
    pathPauliDisorderLaw.map (projections k i j m) ≪ volume := by
  rw [←projections_eq]
  exact (gaussian_clocks hr (clock_independent i j hij m hm)).2

/-- The same projections have a joint density with the signed pivot gap. -/
theorem pivot_projection_density (k : ℕ) (i j : Level k) (hij : i ≠ j) (hr : r ≤ 2*(k+3)-2)
    (m : Fin r → Outside i j → ℝ) (hm : ∀ u, (∀ l, combine m u l = 0) → u = 0) :
    pathPauliDisorderLaw.map (fun ω => (pivot k i j ω, projections k i j m ω)) ≪ volume := by
  rw [←projections_eq]
  simpa only [pivot_eq] using (gaussian_clocks hr (clock_independent i j hij m hm)).1

/-- Pick any distinct off-pair levels, with one common collision clock. -/
theorem gap_density (k : ℕ) (i j : Level k) (hij : i ≠ j) (hr : r ≤ 2*(k+3)-2)
    (e : Fin r ↪ Outside i j) :
    pathPauliDisorderLaw.map (fun ω t => gapFrequency k i j (sample k ω) (e t)) ≪ volume := by
  let m := fun t l => if e t = l then (1:ℝ) else 0
  have hm (u : Fin r → ℝ) (h : ∀ l, combine m u l = 0) : u = 0 := by
    funext t
    simpa [combine,m,e.injective.eq_iff,mul_ite] using h (e t)
  have he : projections k i j m = fun ω t => gapFrequency k i j (sample k ω) (e t) := by
    funext ω t
    simp [projections,m,ite_mul]
  rw [←he]
  exact projection_density k i j hij hr m hm

#print axioms pivot_projection_density
#print axioms projection_density
#print axioms gap_density
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
