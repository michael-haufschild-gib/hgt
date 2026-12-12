import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Detour.Border
import GaloisForLFunctions.HTGeometry.SortedSpectrumContinuity

/-! # Simplicity off the diagonal axis near one isolated doublet -/

open Matrix Filter Topology
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {D : ℕ}
abbrev Box (D : ℕ) := Matrix (Fin D) (Fin D) ℂ

def crossing {J : Type*} (e : J → ℝ) (i j : J) : Prop :=
  e i = e j ∧ ∀ a b, e a = e b → a=b ∨ (a=i ∧ b=j) ∨ (a=j ∧ b=i)

def plane (d : ℝ → Fin D → ℝ) (B : Box D) (p : ℝ × ℝ) : Box D :=
  diagonal (fun k => (d p.1 k:ℂ)) + (p.2:ℂ) • B

variable {B : Box D} {d : ℝ → Fin D → ℝ}

theorem plane_hermitian (d : ℝ → Fin D → ℝ) (hB : B.IsHermitian) (p) :
    (plane d B p).IsHermitian :=
  (isHermitian_diagonal_iff.mpr (fun k => Complex.conj_ofReal (d p.1 k))).add
    (hB.smul (Complex.conj_ofReal p.2))

def ordered (d : ℝ → Fin D → ℝ) (hB : B.IsHermitian) (p) :=
  sortedTuple (plane_hermitian d hB p).eigenvalues

theorem continuous_plane (hd : Continuous d) (B : Box D) : Continuous (plane d B) := by
  have h : Continuous (fun p : ℝ × ℝ => fun k => (d p.1 k:ℂ)) :=
    continuous_pi fun k => Complex.continuous_ofReal.comp ((continuous_apply k).comp (hd.comp continuous_fst))
  exact h.matrix_diagonal.add ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)

theorem continuous_ordered (hd : Continuous d) (hB : B.IsHermitian) :
    Continuous (ordered d hB) :=
  continuous_sortedTuple_eigenvalues (continuous_plane hd _) (plane_hermitian d hB)

/-- On the zero-coupling line the increasing spectrum is the increasing
rearrangement of the assigned energies, even at a crossing. -/
theorem ordered_axis (d : ℝ → Fin D → ℝ) (hB : B.IsHermitian) (z : ℝ) :
    ordered d hB (z,0) = sortedTuple (d z) := by
  apply eq_of_monotone_of_sum_pow_eq (monotone_sortedTuple _) (monotone_sortedTuple _)
  intro p
  rw [sum_pow_sortedTuple,sum_pow_sortedTuple,sum_pow_eigenvalues_eq_trace_pow_re]
  simp only [plane,Complex.ofReal_zero,zero_smul,add_zero,diagonal_pow,trace_diagonal]
  change (∑ i, (d z i:ℂ)^p).re = ∑ i, d z i ^ p
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [←Complex.ofReal_pow,Complex.ofReal_re]

private theorem pin_at_crossing {e : Fin D → ℝ} {i j : Fin D}
    (hc : crossing e i j) (hij : B i j ≠ 0) (k : Fin D) :
    ∃ a b, (border (diagonal (fun l => (e l:ℂ))) B (e k) a b).det ≠ 0 := by
  by_cases h : e k = e i
  · refine ⟨i,j,border_det ?_ (fun _ => hij)⟩
    intro l hli hlj he
    rcases hc.2 l i ((Complex.ofReal_injective he).trans h) with hl|hl|hl
    · exact hli hl
    · exact hli hl.1
    · exact hlj hl.1
  · refine ⟨k,k,border_det ?_ (fun h => (h rfl).elim)⟩
    intro l hl _ he
    rcases hc.2 l k (Complex.ofReal_injective he) with h'|h'|h'
    · exact hl h'
    · exact h ((congrArg e h'.2).trans hc.1.symm)
    · exact h (congrArg e h'.2)

private theorem continuous_border (hd : Continuous d) (hB : B.IsHermitian) (l a b : Fin D) :
    Continuous fun p => (border (plane d B p) B (ordered d hB p l) a b).det := by
  have hc := Complex.continuous_ofReal.comp ((continuous_apply l).comp (continuous_ordered hd hB))
  have hm : Continuous fun p => plane d B p - (ordered d hB p l:ℂ) • (1 : Box D) :=
    (continuous_plane hd B).sub (hc.smul continuous_const)
  apply Continuous.matrix_det
  apply continuous_pi
  intro k
  apply continuous_pi
  intro m
  simp only [border,of_apply]
  split_ifs <;> first | exact continuous_const |
    exact (continuous_apply m).comp ((continuous_apply k).comp hm)

/-- A direct off-diagonal coupling resolves an isolated crossing on a
whole real neighborhood as soon as the coupling is nonzero. -/
theorem simple_off_axis (hd : Continuous d) (hB : B.IsHermitian) {c : ℝ} {i j : Fin D}
    (hc : crossing (d c) i j) (hij : B i j ≠ 0) :
    ∀ᶠ p in 𝓝 (c,(0:ℝ)), p.2 ≠ 0 → Function.Injective (ordered d hB p) := by
  have hs (l : Fin D) : ∀ᶠ p in 𝓝 (c,(0:ℝ)), p.2 ≠ 0 →
      ∀ m, ordered d hB p m = ordered d hB p l → m = l := by
    obtain ⟨a,b,h⟩ := pin_at_crossing hc hij (Tuple.sort (d c) l)
    have hn : (border (plane d B (c,0)) B (ordered d hB (c,0) l) a b).det ≠ 0 := by
      rw [ordered_axis]
      simp only [plane,Complex.ofReal_zero,zero_smul,add_zero]
      exact h
    filter_upwards [(continuous_border hd hB l a b).continuousAt.eventually_ne hn] with p hp hg m he
    let hA := plane_hermitian d hB p
    apply (Tuple.sort hA.eigenvalues).injective
    exact unique_of_border (Complex.ofReal_ne_zero.mpr hg) hA hp he rfl
  filter_upwards [eventually_all.mpr hs] with p hp hg m l he
  exact hp l hg m he

#print axioms simple_off_axis
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
