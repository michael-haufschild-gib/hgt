import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.IrrationalDates.PinnedTests

/-! # Absorbing closing-clock windings into the full energy-gap row -/

open Filter Set MeasureTheory
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
open AdaptiveSampling
noncomputable section

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]

/-- Every charge on the clock face is an integer combination of the full
projective gaps. Absorb a winding into the base-frequency row; independence
of its union with the observed row excludes every mixed resonance. -/
theorem free_of_combined_rank (f : I→ℝ) (u : L→ℝ) (g : J→ℝ) (τ : ℝ) (ht : τ≠0)
    (hr : RationallyIndependentFrequency (Sum.elim f g)) (hu : FreeAtStep u τ)
    (hc : ∀ l, ∃ c : I→ℤ, finiteTorusCharacterDetuning c f=u l)
    (hτ : ∃ c : I→ℤ, finiteTorusCharacterDetuning c f=2*Real.pi/τ) :
    FreeAtStep (Sum.elim u g) τ := by
  intro m k h
  let a := fun l : L => m (.inl l)
  let b := fun j : J => m (.inr j)
  choose c hd using hc
  obtain ⟨v,hv⟩ := hτ
  let C (i : I) := (∑ l, a l*c l i) - k*v i
  have he : finiteTorusCharacterDetuning C f =
      finiteTorusCharacterDetuning a u - (k:ℝ)*(2*Real.pi/τ) := by
    rw [←hv]
    simp only [finiteTorusCharacterDetuning,C,Int.cast_sub,Int.cast_sum,Int.cast_mul,sub_mul,
      Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by
      rw [←Finset.mul_sum]
      exact congrArg ((a l:ℝ)*·) (hd l)
  have hs : finiteTorusCharacterDetuning m (Sum.elim u g)=finiteTorusCharacterDetuning a u+
      finiteTorusCharacterDetuning b g := by simp [finiteTorusCharacterDetuning,Fintype.sum_sum_type,a,b]
  rw [hs] at h
  have hzero : finiteTorusCharacterDetuning (Sum.elim C b) (Sum.elim f g)=0 := by
    have hadd : finiteTorusCharacterDetuning (Sum.elim C b) (Sum.elim f g) =
        finiteTorusCharacterDetuning C f+finiteTorusCharacterDetuning b g := by
      simp [finiteTorusCharacterDetuning,Fintype.sum_sum_type]
    rw [hadd,he]
    field_simp
    linear_combination h
  have hz := hr _ hzero
  have hb : b=0 := funext fun j => congrFun hz (.inr j)
  rw [hb] at h
  simp only [finiteTorusCharacterDetuning,Pi.zero_apply,Int.cast_zero,zero_mul,Finset.sum_const_zero,add_zero] at h
  have ha := hu a k h
  funext p
  cases p with
  | inl l => exact congrFun ha l
  | inr j => exact congrFun hb j

private def labelCharge {d : ℕ} (a : Fin (d+1)) : Fin d→ℤ :=
  Fin.cases 0 (fun j i => if i=j then 1 else 0) a

omit [Fintype I] in
/-- Every physical gap is an integer test of the canonical relative frequencies,
including when neither of its endpoints is the canonical anchor. -/
theorem energy_gap_charge {d : ℕ} (E : I→ℝ) (e : I≃Fin (d+1)) (x y : I) :
    ∃ c : Fin d→ℤ, finiteTorusCharacterDetuning c
      (RHTower.zeroProjectiveFrequency (fun a => -E (e.symm a)))=E x-E y := by
  classical
  let f := RHTower.zeroProjectiveFrequency (fun a => -E (e.symm a))
  have h (a : Fin (d+1)) : finiteTorusCharacterDetuning (labelCharge a) f=E (e.symm a)-E (e.symm 0) := by
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [labelCharge,finiteTorusCharacterDetuning]
    · simp [labelCharge,finiteTorusCharacterDetuning,f,RHTower.zeroProjectiveFrequency,ite_mul]
      ring
  refine ⟨labelCharge (e x)-labelCharge (e y),?_⟩
  change finiteTorusCharacterDetuning _ f=_
  have he : finiteTorusCharacterDetuning (labelCharge (e x)-labelCharge (e y)) f =
      finiteTorusCharacterDetuning (labelCharge (e x)) f-finiteTorusCharacterDetuning (labelCharge (e y)) f := by
    simp [finiteTorusCharacterDetuning,sub_mul,Finset.sum_sub_distrib]
  rw [he,h,h,e.symm_apply_apply,e.symm_apply_apply]
  ring

/-- Full rank of the canonical physical gap row and the observation row
persists after conditioning on any particular inward closing clock. -/
theorem pair_step_free_of_joint [DecidableEq I] {d : ℕ} (E : I→ℝ) (hi : MaximallyProjectiveEnergy E)
    (e : I≃Fin (d+1)) (g : J→ℝ)
    (hr : RationallyIndependentFrequency (Sum.elim (RHTower.zeroProjectiveFrequency (fun a => -E (e.symm a))) g))
    (i j : I) (he : E j<E i) :
    FreeAtStep (Sum.elim (fun l : FaceLevels i j (fun eq => he.ne (congrArg E eq)) =>
      projectiveFrequency E i l.val) g) (2*Real.pi/(E i-E j)) := by
  let τ := 2*Real.pi/(E i-E j)
  let b : {l : I // l≠i} := ⟨j,fun eq => he.ne (congrArg E eq)⟩
  have ht : 0<τ := div_pos (by positivity) (sub_pos.mpr he)
  have hpin : τ*projectiveFrequency E i b=((-1:ℤ):ℝ)*(2*Real.pi) := by
    change 2*Real.pi/(E i-E j)*(E j-E i)=_
    push_cast; field_simp [(sub_pos.mpr he).ne']; ring
  apply free_of_combined_rank _ _ _ τ ht.ne' hr
    (free_when_pinned _ (maximallyProjectiveEnergy_projectiveFrequency_independent E hi i) b ht.ne' (-1) hpin)
  · exact fun l => energy_gap_charge E e l.val.val i
  · rw [show 2*Real.pi/τ=E i-E j by dsimp only [τ]; field_simp]
    exact energy_gap_charge E e i j

#print axioms pair_step_free_of_joint

end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
