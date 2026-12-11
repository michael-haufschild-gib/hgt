import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FormFactor.ResidueClock
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FormFactor.ParityClock
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FormFactor.WeightedEntries

/-! # Exact conditional spectral form factor at every odd midpoint harmonic -/
open Filter MeasureTheory Set Topology Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
open SharpOccupation
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The two parity clocks have opposite pinned interference; their sum
agrees with the ordinary diagonal spectral form factor. -/
theorem pair_intensity_rate (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) (i j : I)
    (r : Icc (0:ℝ) (1/2)) (m : ℕ) :
    Tendsto (fun T : ℝ => (∑ t∈markedDates E i j r (forwardUnitArc r) T, intensity E m t)/T)
      atTop (𝓝 ((Fintype.card I:ℝ)*((r:ℝ)^(Fintype.card I-2)*(max 0 (E i-E j)/(2*Real.pi))))) := by
  by_cases he : E j<E i
  swap
  · simp [markedDates,he,max_eq_left (sub_nonpos.mpr (le_of_not_gt he))]
  let τ := 2*Real.pi/(E i-E j)
  let d := Fintype.card I-2
  let b := (1-(r:ℝ))*τ
  let t := pairDate E i j r
  let w (k : ℕ) := if pairFace (forwardUnitArc r) (fun l => E l/(2*Real.pi)) r (t k) i j then intensity E m (t k) else 0
  have hτ : 0<τ := div_pos (by positivity) (sub_pos.mpr he)
  have hw (a : Fin 2) : Tendsto (fun T : ℝ => (∑ k∈tickIndices (b+(a:ℕ)*τ) (2*τ) T,w (2*k+a))/T)
      atTop (𝓝 ((‖1+pinnedTerm r a m‖^2+d)*(r:ℝ)^d/(2*τ))) := parity_form_rate E hi i j he r m a
  have hh := tendsto_finsetSum Finset.univ fun a _ => hw a
  have hdim : (Fintype.card I:ℝ)=d+2 := by
    letI : Nontrivial I := ⟨⟨j,i,fun h => he.ne (congrArg E h)⟩⟩
    have := Fintype.one_lt_card (α:=I)
    exact_mod_cast (by dsimp only [d]; omega : Fintype.card I=d+2)
  have hrate : (∑ a : Fin 2,(‖1+pinnedTerm r a m‖^2+(d:ℝ))*(r:ℝ)^d/(2*τ))=
      (Fintype.card I:ℝ)*((r:ℝ)^d*(max 0 (E i-E j)/(2*Real.pi))) := by
    rw [←Finset.sum_div,←Finset.sum_mul,Finset.sum_add_distrib,pinned_variance,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hdim,max_eq_right (sub_pos.mpr he).le]
    dsimp only [τ]
    field_simp
    ring
  rw [hrate] at hh
  apply hh.congr
  intro T
  rw [←Finset.sum_div,←tick_odd_even_sum w b τ T hτ]
  have htin : Function.Injective t := by
    intro k l h
    change (1-(r:ℝ)+(k:ℝ))*τ=(1-(r:ℝ)+(l:ℝ))*τ at h
    exact_mod_cast (add_left_cancel (mul_right_cancel₀ hτ.ne' h) : (k:ℝ)=(l:ℝ))
  rw [markedDates,if_pos he,Finset.sum_image (fun k _ l _ h => htin h),Finset.sum_filter]

omit [DecidableEq I] in
private theorem intensity_le (E : I→ℝ) (m : ℕ) (t : ℝ) : intensity E m t∈Icc 0 ((Fintype.card I:ℝ)^2) := by
  refine ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  exact (norm_sum_le _ _).trans (by simp [norm_pow])

/-- Ordinary trace intensity, expressed in terms of the negative
Hamiltonian eigenvalues measured by the scalar clock. -/
theorem trace_intensity {K : ℕ} (H : selfAdjoint (Register K)) (m : ℕ) (t : ℝ) :
    ‖(unitaryEvolution H.val ((2*m+1:ℕ)*(t/2))).trace‖^2 =
      intensity (fun l => -H.2.isHermitian.eigenvalues l) m t := by
  let V := H.2.isHermitian.eigenvectorUnitary
  let p (l : Fin K→Bool) := anchorPhase H.2.isHermitian.eigenvalues l (((2*m+1:ℕ):ℝ)*(t/2))
  have hU : unitaryEvolution H.val ((2*m+1:ℕ)*(t/2))=V.val*diagonal p*star V.val :=
    unitaryEvolution_spectral H.2.isHermitian _
  rw [hU,Matrix.trace_mul_cycle,V.property.1,one_mul,Matrix.trace_diagonal,intensity]
  apply congrArg (fun z : ℂ => ‖z‖^2)
  apply Finset.sum_congr rfl
  intro l _
  rw [AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,←Complex.exp_nat_mul]
  apply congrArg Complex.exp
  push_cast
  field_simp

/-- On one frozen Gaussian chain, every prefix and every odd midpoint
harmonic has exact conditional mean normalized spectral form factor 1/D
over distinct positive scalar entries at every admissible tolerance. -/
theorem gaussian_entry_odd_form_factor :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k m : ℕ, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      let D : ℝ := 2^K
      ∀ η∈Ioo (0:ℝ) (Real.sqrt 2), let F := entryDates E (physicalArc η)
        Tendsto (fun T : ℝ => (∑ t∈F T, (‖(unitaryEvolution H.val ((2*m+1:ℕ)*(t/2))).trace‖/D)^2)/(F T).card)
          atTop (𝓝 (1/D)) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hspec k m
  intro K H E D η hη F
  let r := physicalArc η
  have h := (physicalArc_spec hη.1 hη.2).1
  have hi := maximallyProjectiveEnergy_neg (hspec k)
  have hd : (Fintype.card (Fin K→Bool):ℝ)=D := by simp [D]
  have hd' : 0<D := by dsimp only [D]; positivity
  have hw := merged_entry_mean E hi r h.1 h.2 (intensity E m) _ _ (intensity_le E m)
    (fun i j => pair_intensity_rate E hi i j ⟨r,h.1.le,h.2.le⟩ m)
  rw [hd] at hw
  have hl := hw.div_const (D^2)
  rw [show D/D^2=1/D by field_simp] at hl
  apply hl.congr
  intro T
  simp only [div_pow,trace_intensity,←Finset.sum_div]
  change ((∑ t∈F T, intensity E m t)/(F T).card)/D^2=_
  ring

#print axioms pair_intensity_rate
#print axioms gaussian_entry_odd_form_factor
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
