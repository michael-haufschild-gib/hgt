import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.WindingClasses
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.GaussianMaximumQuantiles
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ClockSpectrum.AngularMetric

/-! # Spectral reflections halfway to genuine empty-circuit entries

For each closing pair, the parity of its contact index fixes the relative
sign of the endpoints. The remaining winding parities prescribe the other
signs. A sign separated from short circuits therefore gives a positive
fraction of genuine entries with an exponentially hard midpoint.
-/

open Matrix Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation ClockSpectrum

noncomputable section

private def relativeBit {I : Type*} (b : I → Bool) (i l : I) : Fin 2 :=
  if b l = b i then 0 else 1

private def contactParity {I : Type*} (b : I → Bool) (i j : I) : Fin 2 :=
  if b j = b i then 1 else 0

private def signValue (b : Bool) : ℂ := if b then -1 else 1

private def phase (u : UnitAddCircle) : ℂ := fourier 1 u

private theorem phase_lift (x : ℝ) : phase (x:UnitAddCircle) = expTurns x := by
  rw [phase,fourier_coe_apply,expTurns]
  congr 1
  push_cast
  ring

private theorem phase_add (u v : UnitAddCircle) : phase (u+v)=phase u*phase v :=
  fourier_one_add u v

private theorem phase_bit {I : Type*} (b : I → Bool) (i l : I) :
    phase (((((relativeBit b i l : ℕ):ℝ)/2):ℝ):UnitAddCircle) =
      signValue (b i)*signValue (b l) := by
  have half : phase (((1/2:ℝ):UnitAddCircle)) = -1 := by
    rw [phase,fourier_one]; exact coe_toCircle_half
  have zero : phase 0 = 1 := by simp [phase]
  cases hi : b i <;> cases hl : b l <;> norm_num [relativeBit,hi,hl,signValue,half,zero]

open private nat_turn from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.WindingClasses

private theorem midpoint_lifts {I : Type*} (E : I → ℝ) (b : I → Bool) (i j : I)
    (hg : E j < E i) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    let a := contactParity b i j
    let m := relativeBit b i
    let t := pairDate E i j r (2*k+a)
    windingClass E i j r 2 m t → ∀ l : I, ∃ y ∈ Icc (0:ℝ) (r/2),
      (((t/2*(E l-E i)/(2*Real.pi):ℝ):UnitAddCircle)) =
        ((((m l:ℕ):ℝ)/2:ℝ):UnitAddCircle)+(y:UnitAddCircle) := by
  intro a m t hw l
  by_cases hli : l=i
  · subst l; exact ⟨0,⟨le_rfl,div_nonneg hr (by norm_num)⟩,by simp [m,relativeBit]⟩
  by_cases hlj : l=j
  · subst l
    have ham : ((a:ℕ):ℝ)+((m j:ℕ):ℝ)=1 := by
      by_cases h : b j=b i <;> norm_num [a,m,contactParity,relativeBit,h]
    have he : t/2*(E j-E i)/(2*Real.pi) =
        ((m j:ℕ):ℝ)/2+r/2-((k+1:ℕ):ℝ) := by
      calc
        _ = (r-(2*(k:ℝ)+(a:ℕ)+1))/2 := by
          dsimp only [t,pairDate]; push_cast
          field_simp [(sub_pos.mpr hg).ne']; ring
        _ = _ := by push_cast; linarith only [ham]
    refine ⟨r/2,⟨div_nonneg hr (by norm_num),le_rfl⟩,?_⟩
    rw [he,AddCircle.coe_sub,nat_turn,sub_zero,AddCircle.coe_add]
  · obtain ⟨y,hy,he⟩ := hw l hli hlj
    refine ⟨y,⟨hy.1.le,hy.2.le⟩,?_⟩
    simpa only [Nat.cast_ofNat,add_comm] using (eq_add_of_sub_eq he.symm)

private theorem norm_sign (b : Bool) : ‖signValue b‖=1 := by cases b <;> simp [signValue]

/-- An entry with the specified parities shadows its energy-basis sign at
half time, with projective operator error at most π times the arc width. -/
private theorem midpoint_sign {K : ℕ} (H : selfAdjoint (Register K))
    (b : (Fin K → Bool) → Bool) (i j : Fin K → Bool) (k : ℕ) {r : ℝ} (hr : 0≤r) :
    let E := fun l => -H.2.isHermitian.eigenvalues l
    let V := H.2.isHermitian.eigenvectorUnitary
    let t := pairDate E i j r (2*k+contactParity b i j)
    E j < E i → windingClass E i j r 2 (relativeBit b i) t →
    ∃ z : ℂ, ‖z‖=1 ∧ ‖unitaryEvolution H.val (t/2) -
      z • (V.val*diagonal (fun l => signValue (b l))*star V.val)‖ ≤ Real.pi*r := by
  intro E V t hg hw
  let p (l : Fin K → Bool) : UnitAddCircle := ((t/2*E l/(2*Real.pi):ℝ):UnitAddCircle)
  let z := phase (p i)*signValue (b i)
  have hz : ‖z‖=1 := by simp [z,phase,norm_sign]
  have hspec : unitaryEvolution H.val (t/2) =
      V.val*diagonal (fun l => phase (p l))*star V.val := by
    rw [unitaryEvolution_spectral H.2.isHermitian]
    apply congrArg (fun f : (Fin K → Bool) → ℂ => V.val*diagonal f*star V.val)
    funext l
    rw [phase_lift,expTurns]
    apply congrArg Complex.exp
    dsimp only [E]; push_cast
    field_simp
  refine ⟨z,hz,?_⟩
  rw [hspec,←Matrix.smul_mul,←Matrix.mul_smul,←Matrix.diagonal_smul,←Matrix.sub_mul,
    ←Matrix.mul_sub,l2_opNorm_unitary_conj_eq V.property,Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg Real.pi_pos.le hr)).mpr
  intro l
  obtain ⟨y,hy,he⟩ := midpoint_lifts E b i j hg hr k hw l
  have hrel : p l-p i = ((t/2*(E l-E i)/(2*Real.pi):ℝ):UnitAddCircle) := by
    rw [←AddCircle.coe_sub]; congr 1; ring
  have hp : p l = p i+(((((relativeBit b i l:ℕ):ℝ)/2):ℝ):UnitAddCircle)+(y:UnitAddCircle) := by
    rw [add_assoc,←he,←hrel]; abel
  have hnorm : ‖z*signValue (b l)‖=1 := by rw [norm_mul,hz,norm_sign,mul_one]
  have h0 : expTurns 0=1 := by simp [expTurns]
  change ‖phase (p l) - z*signValue (b l)‖ ≤ _
  rw [hp,phase_add,phase_add,phase_bit,phase_lift y,←mul_assoc (phase (p i))]
  change ‖(z*signValue (b l))*expTurns y-z*signValue (b l)‖ ≤ _
  rw [←mul_sub_one,norm_mul,hnorm,one_mul,←h0]
  have h := expTurns_lip y 0
  rw [sub_zero,abs_of_nonneg hy.1] at h
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le])

private theorem rephase_norm {K : ℕ} (X Y : Register K) (z w : ℂ) (hz : ‖z‖=1) :
    ‖X-(z⁻¹*w) • Y‖=‖z • X-w • Y‖ := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  calc
    _ = ‖z • (X-(z⁻¹*w) • Y)‖ := by rw [norm_smul,hz,one_mul]
    _ = _ := by rw [smul_sub,smul_smul,←mul_assoc,mul_inv_cancel₀ hz0,one_mul]

/-- A single physical unitary cannot shadow two different anchored signs
at error one fifth, even with independent global phases. -/
theorem same_sign_of_common_midpoint {K d : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin K → Bool) ℂ) (U : Register K) (x y : Fin d → Bool)
    (z w : ℂ) (hz : ‖z‖=1) (hw : ‖w‖=1)
    (hx : ‖U-z • anchoredSpectralBooleanReflection e V x‖≤1/5)
    (hy : ‖U-w • anchoredSpectralBooleanReflection e V y‖≤1/5) : x=y := by
  by_contra hne
  have h := spectral_reflection_sqrt_two_separation e V hne (z⁻¹*w)
    (by rw [norm_mul,norm_inv,hz,hw,inv_one,mul_one])
  rw [rephase_norm _ _ z w hz] at h
  have ht := norm_sub_le_norm_sub_add_norm_sub (z • anchoredSpectralBooleanReflection e V x) U
    (w • anchoredSpectralBooleanReflection e V y)
  rw [norm_sub_rev U] at hx
  have hs : (1:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith only [h,hx,hy,ht,hs]

/-- Hardness at the separated sign transfers to its physical midpoint at
the prescribed circuit tolerance. -/
theorem hard_of_sign_shadow {K s : ℕ} (U R : Register K) {z : ℂ} (hz : ‖z‖=1)
    (hd : ‖U-z • R‖≤1/5) (hr : ProjectiveCircuitSeparated K (11/25) s R) :
    ∀ ε : ℝ, ε ≤ 6/25 → ¬ HasProjectiveCircuitApproximation K ε s U := by
  intro ε hε
  rintro ⟨c,hc,C,hC,hfit⟩
  have hfar := hr (z⁻¹*c) (by rw [norm_mul,norm_inv,hz,hc,inv_one,mul_one]) C hC
  rw [rephase_norm _ _ z c hz] at hfar
  have h := norm_sub_le_norm_sub_add_norm_sub (z • R) U (c • C.eval.val)
  rw [norm_sub_rev U] at hd
  linarith only [hfar,h,hd,hfit,hε]

/-- Every anchored sign occurs halfway to a family of genuine scalar
entries through any specified closing pair. Each family has the same
limiting share of entries through that pair. -/
theorem sign_entry_family {K d : ℕ} (H : selfAdjoint (Register K))
    (hi : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues)
    (e : (Fin K → Bool) ≃ Fin (d+1)) (i j : Fin K → Bool)
    (hg : -H.2.isHermitian.eigenvalues j < -H.2.isHermitian.eigenvalues i)
    (x : Fin d → Bool) :
    let E := fun l => -H.2.isHermitian.eigenvalues l
    let V := H.2.isHermitian.eigenvectorUnitary
    let F := markedDates E i j (physicalArc (1/10)) (forwardUnitArc (physicalArc (1/10)))
    ∃ A : ℝ → Finset ℝ, (∀ T, A T ⊆ F T) ∧
      (∀ T, ∀ t ∈ A T, ∃ z : ℂ, ‖z‖=1 ∧ ‖unitaryEvolution H.val (t/2) -
        z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/5) ∧
      Tendsto (fun T : ℝ => ((A T).card:ℝ)/((F T).card:ℝ)) atTop (𝓝 (1/(2:ℝ)^d)) := by
  classical
  intro E V F
  let r := physicalArc (1/10)
  let b (l : Fin K → Bool) : Bool := Fin.cases (motive := fun _ => Bool) false x (e l)
  have hb (l : Fin K → Bool) : signValue (b l)=anchoredBooleanPacket x (e l) := by
    dsimp only [b,anchoredBooleanPacket]
    generalize e l = h
    exact Fin.cases rfl (fun _ => rfl) h
  let a := contactParity b i j
  let m := relativeBit b i
  let date (l : ℕ) := pairDate E i j r (2*l+a)
  let τ := 2*Real.pi/(E i-E j)
  have hτ : 0 < τ := div_pos (by positivity) (sub_pos.mpr hg)
  have hdate (l : ℕ) : date l = (1-r+(a:ℕ))*τ + (l:ℝ)*(2*τ) := by
    dsimp only [date,pairDate,τ]; push_cast; ring
  have hinj : Function.Injective date := by
    intro l n h
    rw [hdate,hdate] at h
    exact_mod_cast mul_right_cancel₀ (mul_pos two_pos hτ).ne' (add_left_cancel h)
  let A (T : ℝ) := (branchTicks E i j r a m T).image date
  have he : (1/10:ℝ) ∈ Ioo 0 (Real.sqrt 2) := ⟨by norm_num,by
    rw [Real.lt_sqrt (by norm_num)]; norm_num⟩
  have hr := (physicalArc_spec he.1 he.2).1
  have hsmall := (ShortTimeProducts.physical_arc_bounds he.1 he.2).2
  have htol : Real.pi*r ≤ 1/5 := by
    change r ≤ _ at hsmall
    nlinarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hr.1.le,hsmall]
  refine ⟨A,?_,?_,?_⟩
  · intro T t ht
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨htick,hw⟩ := Finset.mem_filter.mp hl
    apply (mem_markedDates E i j hr.1.le (by linarith only [hr.2]) _ _ _).mpr
    refine ⟨?_,?_,face_of_windingClass E i j hg (by decide : 0<2) m (2*l+a) hw⟩
    · rw [hdate]
      have h₀ : 0 < 1-r+(a:ℕ) := by linarith only [hr.2,Nat.cast_nonneg (α:=ℝ) (a:ℕ)]
      exact add_pos_of_pos_of_nonneg (mul_pos h₀ hτ) (by positivity)
    · rw [hdate]
      exact (mem_tickIndices (a := (1-r+(a:ℕ))*τ) (mul_pos two_pos hτ) l).mp htick
  · intro T t ht
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨z,hz,hd⟩ := midpoint_sign H b i j l hr.1.le hg (Finset.mem_filter.mp hl).2
    simp only [hb] at hd
    exact ⟨z,hz,hd.trans htol⟩
  · have hc := Fintype.card_congr e
    rw [Fintype.card_fin] at hc
    have hf := branch_share E (maximallyProjectiveEnergy_neg hi) i j hg hr.1 hr.2
      (by decide : 0<2) a m
    simpa only [A,Finset.card_image_of_injective _ hinj,hc,Nat.add_sub_cancel,Nat.cast_ofNat,F,r] using hf

#print axioms sign_entry_family
#print axioms same_sign_of_common_midpoint
#print axioms hard_of_sign_shadow
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
