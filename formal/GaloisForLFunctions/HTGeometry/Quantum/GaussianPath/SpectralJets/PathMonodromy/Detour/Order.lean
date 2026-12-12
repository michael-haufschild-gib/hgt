import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Detour.Plane

/-! # Transposition of two affine labels at an isolated crossing -/

open Matrix Filter Topology
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {D : ℕ} {d : ℝ → Fin D → ℝ} {c : ℝ} {i j : Fin D}

/-- The nearby tuples refine every strict comparison at the center. -/
def refinesOrder (a b : Fin D → ℝ) : Prop := ∀ k l, a k < a l → b k < b l

theorem refines_near (hd : Continuous d) (c : ℝ) :
    ∀ᶠ z in 𝓝 c, refinesOrder (d c) (d z) := by
  apply eventually_all.mpr
  intro k
  apply eventually_all.mpr
  intro l
  by_cases h : d c k < d c l
  · have hp := ((continuous_apply k).comp hd).continuousAt.eventually_lt
      ((continuous_apply l).comp hd).continuousAt h
    exact hp.mono fun _ hz _ => hz
  exact .of_forall fun _ h' => (h h').elim

theorem simple_refinement (hc : crossing (d c) i j) {z : ℝ}
    (hr : refinesOrder (d c) (d z)) (hij : d z i ≠ d z j) : Function.Injective (d z) := by
  intro k l hkl
  rcases lt_trichotomy (d c k) (d c l) with h|h|h
  · exact ((hr k l h).ne hkl).elim
  · rcases hc.2 k l h with h'|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h'
    · exact (hij hkl).elim
    · exact (hij hkl.symm).elim
  · exact ((hr l k h).ne hkl.symm).elim

private theorem swap_le (hc : crossing (d c) i j) {z w : ℝ}
    (hz : refinesOrder (d c) (d z)) (hw : refinesOrder (d c) (d w))
    (hl : d z i < d z j) (hr : d w j < d w i)
    (a b : Fin D) (hab : d z a ≤ d z b) :
    d w (Equiv.swap i j a) ≤ d w (Equiv.swap i j b) := by
  have he (k : Fin D) : d c (Equiv.swap i j k) = d c k := by
    by_cases hi : k=i
    · rw [hi,Equiv.swap_apply_left,hc.1]
    by_cases hj : k=j
    · rw [hj,Equiv.swap_apply_right,hc.1]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  rcases lt_trichotomy (d c a) (d c b) with h|h|h
  · exact (hw _ _ (by rwa [he,he])).le
  · rcases hc.2 a b h with h'|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [h']
    · rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
      exact hr.le
    · exact (hl.not_ge hab).elim
  · exact ((hz b a h).not_ge hab).elim

/-- If the doublet reverses order, following the sorted ranks from z to w
exchanges its two assigned labels and fixes every other label. -/
theorem ordered_swap (hc : crossing (d c) i j) {z w : ℝ}
    (hz : refinesOrder (d c) (d z)) (hw : refinesOrder (d c) (d w))
    (hl : d z i < d z j) (hr : d w j < d w i) (a : Fin D) :
    sortedTuple (d w) ((Tuple.sort (d z)).symm a) = d w (Equiv.swap i j a) := by
  let e := (Tuple.sort (d z)).trans (Equiv.swap i j)
  have hm : Monotone (d w ∘ e) := fun k l h =>
    swap_le hc hz hw hl hr _ _ (monotone_sortedTuple (d z) h)
  have he : sortedTuple (d w) = d w ∘ e := by
    apply eq_of_monotone_of_sum_pow_eq (monotone_sortedTuple _) hm
    intro p
    rw [sum_pow_sortedTuple]
    exact (Equiv.sum_comp e (fun k => d w k ^ p)).symm
  rw [he]
  simp only [e,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]

#print axioms ordered_swap
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
