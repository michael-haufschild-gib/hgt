import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.GaussianLaw

/-! # Winding residues at scalar entries of a frozen Hamiltonian

Dividing an inward pair-contact date by q leaves q possible roots on each
relative phase. On a fixed residue class of the contact clock, the two
endpoint phases are pinned. Each choice of roots on the remaining levels
has the same entry frequency.
-/

open Filter MeasureTheory Set Topology
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
noncomputable section

/-- On the free levels the phase at t/q lies strictly inside the indicated
lift of the entry arc, measured relative to its left endpoint i. -/
def windingClass {I : Type*} (E : I → ℝ) (i j : I) (r : ℝ)
    (q : ℕ) (m : I → Fin q) (t : ℝ) : Prop :=
  ∀ l, l ≠ i → l ≠ j →
    (((t/q * (E l-E i)/(2*Real.pi) : ℝ) : UnitAddCircle) -
      (((m l : ℕ) : ℝ)/q : ℝ)) ∈ openArc (r/q)

private theorem nat_turn (m : ℕ) : (((m : ℝ) : UnitAddCircle)) = 0 := by
  apply (AddCircle.coe_eq_zero_iff 1).mpr
  exact ⟨(m : ℤ), by simp [zsmul_eq_mul]⟩

/-- Every point of a lifted box gives an actual inward entry at the full
date. Multiplication by q removes exactly the integer winding offsets. -/
theorem face_of_windingClass {I : Type*} (E : I → ℝ) (i j : I)
    (hg : E j < E i) {r : ℝ}
    {q : ℕ} (hq : 0 < q) (m : I → Fin q) (k : ℕ)
    (h : windingClass E i j r q m (pairDate E i j r k)) :
    pairFace (forwardUnitArc r) (fun l => E l/(2*Real.pi)) r (pairDate E i j r k) i j := by
  let t := pairDate E i j r k
  have hqr : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have phase (l : I) : flow (fun l => E l/(2*Real.pi)) t l -
      flow (fun l => E l/(2*Real.pi)) t i =
      ((t*(E l-E i)/(2*Real.pi) : ℝ) : UnitAddCircle) := by
    rw [flow,flow,←AddCircle.coe_sub]
    congr 1
    ring
  refine ⟨div_lt_div_of_pos_right hg (by positivity),?_,?_⟩
  · rw [phase,show t*(E j-E i)/(2*Real.pi) = r-((k+1:ℕ):ℝ) by
      dsimp only [t,pairDate]; push_cast; field_simp [(sub_pos.mpr hg).ne']; ring,
      AddCircle.coe_sub,nat_turn,sub_zero]
  · intro l hli hlj
    obtain ⟨y,hy,he⟩ := h l hli hlj
    have hz := congrArg (fun u : UnitAddCircle => q • u) he
    change q • (y:UnitAddCircle) = q • (_ - _) at hz
    rw [nsmul_sub,←AddCircle.coe_nsmul,←AddCircle.coe_nsmul,←AddCircle.coe_nsmul,
      nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at hz
    have h₁ : (q:ℝ)*(t/q*(E l-E i)/(2*Real.pi))=t*(E l-E i)/(2*Real.pi) := by
      field_simp
    have h₂ : (q:ℝ)*((m l : ℕ)/q : ℝ)=(m l : ℕ) := by field_simp
    change (((q*y : ℝ) : UnitAddCircle)) =
      (((q*(t/q*(E l-E i)/(2*Real.pi)) : ℝ) : UnitAddCircle)) -
      (((q*((m l : ℕ)/q) : ℝ) : UnitAddCircle)) at hz
    rw [h₁,h₂,nat_turn,sub_zero] at hz
    refine ⟨q*y,⟨mul_nonneg hqr.le hy.1.le,?_⟩,hz.trans (phase l).symm⟩
    exact le_of_lt (by simpa only [mul_comm] using (lt_div_iff₀ hqr).mp hy.2)

/-- Within one residue class of the contact index, the free phases on
divided dates sample every translated box of side r/q at its Haar mass. -/
theorem branch_frequency {I : Type*} [Fintype I] [DecidableEq I] (E : I → ℝ)
    (hi : MaximallyProjectiveEnergy E) (i j : I) (hg : E j < E i)
    (r : Icc (0:ℝ) (1/2)) {q : ℕ} (hq : 0 < q) (a : Fin q) (m : I → Fin q) :
    Tendsto (fun N : ℕ => (countTicks (fun k =>
      windingClass E i j r q m (pairDate E i j r (q*k+a))) (N+1):ℝ)/(N+1))
      atTop (𝓝 (((r:ℝ)/q)^(Fintype.card I-2))) := by
  let J := {l : I // l ≠ i}
  let b : J := ⟨j,fun he => hg.ne (congrArg E he)⟩
  let L := {l : J // l ≠ b}
  let ω := projectiveFrequency E i
  let τ := 2*Real.pi/(E i-E j)
  let A := (1-(r:ℝ)+(a:ℕ))*τ/q
  let v (k : ℕ) := finiteClockPhasePoint (fun l : L => ω l.val) (A+(k:ℝ)*τ)
  have hqr : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have ht : 0 < τ := div_pos (by positivity) (sub_pos.mpr hg)
  have hw : τ*ω b = ((-1:ℤ):ℝ)*(2*Real.pi) := by
    change 2*Real.pi/(E i-E j)*(E j-E i) = _
    push_cast
    field_simp [(sub_pos.mpr hg).ne']
    ring
  let d : Icc (0:ℝ) (1/2) := ⟨(r:ℝ)/q,div_nonneg r.2.1 hqr.le,
    (div_le_iff₀ hqr).mpr (by
      have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
      linarith only [hq1,r.2.2])⟩
  let s (l : L) : UnitAddCircle := ((((m l.val.val : ℕ):ℝ)/q : ℝ) : UnitAddCircle)
  let shift := Homeomorph.addRight (-s)
  let B := shift ⁻¹' openBox L d
  have ho : IsOpen (openBox L d) :=
    isOpen_set_pi finite_univ (fun _ _ => QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
  have hmp : MeasurePreserving shift volume volume := measurePreserving_add_right volume (-s)
  obtain ⟨hv,hf,_,_⟩ := box_volumes (I := L) d
  have hnull : volume (frontier B)=0 := by
    rw [show frontier B = shift ⁻¹' frontier (openBox L d) from (shift.preimage_frontier _).symm,
      hmp.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet,hf]
  have hfreq := pinned_continuity_set_frequency ω
    (maximallyProjectiveEnergy_projectiveFrequency_independent E hi i) b ht.ne'
    (-1) hw A B (ho.measurableSet.preimage shift.continuous.measurable) hnull
  have hdim : Fintype.card L = Fintype.card I-2 := by
    have hJ : Fintype.card J=Fintype.card I-1 := by simp [J,Fintype.card_subtype_compl]
    have hL : Fintype.card L=Fintype.card J-1 := by simp [L,Fintype.card_subtype_compl]
    omega
  have hmass : volume.real B = ((r:ℝ)/q)^(Fintype.card I-2) := by
    rw [Measure.real,hmp.measure_preimage ho.measurableSet.nullMeasurableSet,hv,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal d.2.1,hdim]
  have date (k : ℕ) : pairDate E i j r (q*k+a)/q = A+(k:ℝ)*τ := by
    dsimp only [A,pairDate,τ]
    push_cast
    field_simp
    ring
  have heq (k : ℕ) : windingClass E i j r q m (pairDate E i j r (q*k+a)) ↔ v k ∈ B := by
    change (∀ l, l ≠ i → l ≠ j → _ ∈ openArc _) ↔
      ∀ l : L, l ∈ (univ : Set L) → (v k l + -s l) ∈ openArc d
    simp only [←sub_eq_add_neg,date]
    constructor
    · intro h l _
      exact h l.val.val l.val.property (fun he => l.property (Subtype.ext he))
    · intro h l hli hlj
      let c : L := ⟨⟨l,hli⟩,fun he => hlj (congrArg Subtype.val he)⟩
      exact h c (mem_univ c)
  change Tendsto (fun N : ℕ => (countTicks (fun k => v k ∈ B) (N+1):ℝ)/(N+1)) _ _ at hfreq
  simpa only [heq,hmass] using hfreq

/-- Contact indices in one winding class whose full physical date is at
most T. Each such index gives a distinct scalar entry. -/
def branchTicks {I : Type*} (E : I → ℝ) (i j : I) (r : ℝ) {q : ℕ}
    (a : Fin q) (m : I → Fin q) (T : ℝ) : Finset ℕ := by
  classical
  let τ := 2*Real.pi/(E i-E j)
  exact (tickIndices ((1-r+(a:ℕ))*τ) (q*τ) T).filter
    (fun k => windingClass E i j r q m (pairDate E i j r (q*k+a)))

open private tick_rate from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.PhysicalClock

/-- Conditional on the actual closing pair, the contact-index residue and
all free winding residues together have the uniform law on q^(D−1) choices. -/
theorem branch_share {I : Type*} [Fintype I] [DecidableEq I] (E : I → ℝ)
    (hi : MaximallyProjectiveEnergy E) (i j : I) (hg : E j < E i)
    {r : ℝ} (hr : 0 < r) (hs : r < 1/2) {q : ℕ} (hq : 0 < q)
    (a : Fin q) (m : I → Fin q) :
    Tendsto (fun T : ℝ => ((branchTicks E i j r a m T).card:ℝ)/
      ((markedDates E i j r (forwardUnitArc r) T).card:ℝ)) atTop
      (𝓝 (1/(q:ℝ)^(Fintype.card I-1))) := by
  classical
  let τ := 2*Real.pi/(E i-E j)
  have hqr : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have ht : 0 < τ := div_pos (by positivity) (sub_pos.mpr hg)
  let d := Fintype.card I-2
  let R : Icc (0:ℝ) (1/2) := ⟨r,hr.le,hs.le⟩
  have hb := tick_rate _ ((1-r+(a:ℕ))*τ) ((q:ℝ)*τ) _
    (mul_pos hqr ht) (branch_frequency E hi i j hg R hq a m)
  change Tendsto (fun T : ℝ => ((branchTicks E i j r a m T).card:ℝ)/T) _
    (𝓝 ((r/q)^d/(q*τ))) at hb
  have hp := markedDates_rate E hi i j R (forwardUnitArc r) (Or.inr rfl)
  have hg' := sub_pos.mpr hg
  rw [max_eq_right hg'.le] at hp
  have hrate : r^d*((E i-E j)/(2*Real.pi)) = r^d/τ := by
    dsimp only [τ]; field_simp
  change Tendsto (fun T : ℝ => ((markedDates E i j r (forwardUnitArc r) T).card:ℝ)/T) _
    (𝓝 (r^d*((E i-E j)/(2*Real.pi)))) at hp
  rw [hrate] at hp
  have h := hb.div hp (div_pos (pow_pos hr _) ht).ne'
  have hd : Fintype.card I-1 = d+1 := by
    letI : Nontrivial I := ⟨⟨j,i,fun he => hg.ne (congrArg E he)⟩⟩
    have := Fintype.one_lt_card (α := I)
    dsimp only [d]; omega
  rw [show (r/q)^d/(q*τ)/(r^d/τ)=1/(q:ℝ)^(Fintype.card I-1) by
    rw [hd,pow_succ,div_pow]; field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact div_div_div_cancel_right₀ hT.ne' _ _

open SharpOccupation in
/-- On a single frozen Gaussian chain the winding law holds at every
prefix, simultaneously for all tolerances, closing pairs and subdivisions.
Its numerator counts genuine entries into the zero-gate set. -/
theorem gaussian_scalar_entry_branches :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let E := fun j => -H.2.isHermitian.eigenvalues j
      ∀ ε ∈ Ioo (0:ℝ) (Real.sqrt 2), ∀ i j, E j < E i →
        ∀ q : ℕ, 0 < q → ∀ (a : Fin q) (m : (Fin K → Bool) → Fin q),
          let r := physicalArc ε
          (∀ T : ℝ, ∀ l ∈ branchTicks E i j r a m T,
            let t := pairDate E i j r (q*l+a)
            t ≤ T ∧ t ∈ visitSet H 0 ε ∧ ∃ δ>0, ∀ u ∈ Ioo (t-δ) t, u ∉ visitSet H 0 ε) ∧
          Tendsto (fun T : ℝ => ((branchTicks E i j r a m T).card:ℝ)/
            ((markedDates E i j r (forwardUnitArc r) T).card:ℝ)) atTop
            (𝓝 (1/(q:ℝ)^(2^K-1))) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hω k
  intro K H E ε hε i j hg q hq a m r
  have hr := (physicalArc_spec hε.1 hε.2).1
  constructor
  · intro T l hl t
    classical
    obtain ⟨ht,hw⟩ := Finset.mem_filter.mp hl
    let τ := 2*Real.pi/(E i-E j)
    have hτ : 0 < τ := div_pos (by positivity) (sub_pos.mpr hg)
    have ht' := (mem_tickIndices (a := (1-r+(a:ℕ))*τ)
      (mul_pos (Nat.cast_pos.mpr hq) hτ) l).mp ht
    have he := (entry_iff_closed_face _ hr.1.le hr.2).mpr
      ⟨i,j,face_of_windingClass E i j hg hq m (q*l+a) hw⟩
    have hd : t=(1-r+(a:ℕ))*τ+(l:ℝ)*(q*τ) := by
      dsimp only [t,pairDate,τ]; push_cast; ring
    obtain ⟨hv,δ,hδ,hgap⟩ := he
    exact ⟨hd ▸ ht',(physical_visit H hε.1 hε.2 t).mp hv,δ,hδ,
      fun u hu hu' => hgap u hu ((physical_visit H hε.1 hε.2 u).mpr hu')⟩
  · simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
      branch_share E (maximallyProjectiveEnergy_neg (hω k)) i j hg hr.1 hr.2 hq a m

#print axioms gaussian_scalar_entry_branches
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
