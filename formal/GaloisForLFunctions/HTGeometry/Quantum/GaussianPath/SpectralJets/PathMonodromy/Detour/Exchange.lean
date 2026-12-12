import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Detour.Order
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Detour.Arc

/-! # A real simple-spectrum path exchanging the crossing labels -/

open Matrix Filter Topology unitInterval
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {D : ℕ} {d : ℝ → Fin D → ℝ} {B : Box D} {c : ℝ} {i j : Fin D}

private theorem ordered_root (hB : B.IsHermitian) (d : ℝ → Fin D → ℝ) (p) (l : Fin D) :
    (plane d B p).charpoly.eval (ordered d hB p l : ℂ) = 0 := by
  let hA := plane_hermitian d hB p
  rw [hA.charpoly_eq,Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (Tuple.sort hA.eigenvalues l))
  simp [ordered,sortedTuple]

private theorem simple_axis (hB : B.IsHermitian) {z : ℝ} (hz : Function.Injective (d z)) :
    Function.Injective (ordered d hB (z,0)) := by
  rw [ordered_axis]
  exact hz.comp (Tuple.sort _).injective

/-- On the detour the roots follow their sorted ranks. Relative to the
affine labels this exchanges the two branches with opposite ordering. -/
theorem real_exchange (hd : Continuous d) (hB : B.IsHermitian)
    (hc : crossing (d c) i j) (hij : B i j ≠ 0)
    (hor : ∀ z, d z i - d z j = z-c) :
    ∃ z w : ℝ, Function.Injective (d z) ∧ Function.Injective (d w) ∧
      ∃ (p : I → ℝ × ℝ) (E : I → Fin D → ℂ), Continuous p ∧ p 0 = (z,0) ∧
        p 1 = (w,0) ∧ Continuous E ∧ (∀ s, Function.Injective (E s)) ∧
        (∀ s l, (plane d B (p s)).charpoly.eval (E s l) = 0) ∧
        (∀ l, E 0 l = (d z l : ℂ)) ∧
        (∀ l, E 1 l = (d w (Equiv.swap i j l) : ℂ)) := by
  have ho := (continuous_fst.tendsto (c,(0:ℝ))).eventually (refines_near hd c)
  obtain ⟨t,ht,h⟩ := small_arc ((simple_off_axis hd hB hc hij).and ho)
  have h0 := h 0
  have h1 := h 1
  rw [arc_left] at h0
  rw [arc_right] at h1
  have hl : d (c-t) i < d (c-t) j := sub_neg.mp (by rw [hor]; linarith only [ht])
  have hr : d (c+t) j < d (c+t) i := sub_pos.mp (by rw [hor]; linarith only [ht])
  have hz := simple_refinement hc h0.2 hl.ne
  have hw := simple_refinement hc h1.2 hr.ne'
  let e := (Tuple.sort (d (c-t))).symm
  have hs (s : I) : Function.Injective (ordered d hB (arc c t s)) := by
    by_cases hs0 : s = 0
    · rw [hs0,arc_left]
      exact simple_axis hB hz
    by_cases hs1 : s = 1
    · rw [hs1,arc_right]
      exact simple_axis hB hw
    exact (h s).1 (arc_mixing ht s hs0 hs1)
  refine ⟨c-t,c+t,hz,hw,arc c t,fun s l => (ordered d hB (arc c t s) (e l) : ℂ),
    continuous_arc _ _,arc_left _ _,arc_right _ _,?_,?_,?_,?_,?_⟩
  · exact continuous_pi fun l => Complex.continuous_ofReal.comp
      ((continuous_apply (e l)).comp ((continuous_ordered hd hB).comp (continuous_arc c t)))
  · exact fun s => Complex.ofReal_injective.comp ((hs s).comp e.injective)
  · exact fun s l => ordered_root hB d _ _
  · intro l
    simp [ordered_axis,sortedTuple,e]
  · intro l
    simp only [arc_right,ordered_axis]
    exact congrArg Complex.ofReal (ordered_swap hc h0.2 h1.2 hl hr l)

#print axioms real_exchange
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
