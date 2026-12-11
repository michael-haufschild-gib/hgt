import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FormFactor.PhaseReading
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FormFactor.WeightedClock

/-! # Weighted spectral readings on each parity of inward contacts -/
open Filter MeasureTheory Set Topology
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
noncomputable section
open private relative_phase from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.PairFrequency
open private nat_turn from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.WindingClasses
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The scalar test at a contact is precisely the doubled box on free
midpoint phases. Both endpoints are already fixed by the contact clock. -/
theorem face_iff_doubleBox (E : I→ℝ) (i j : I) (he : E j<E i) (r : ℝ) (k : ℕ) :
    let h : j≠i := fun eq => he.ne (congrArg E eq)
    let t := pairDate E i j r k
    pairFace (forwardUnitArc r) (fun z => E z/(2*Real.pi)) r t i j ↔
      midPhases E i j h t∈doubleBox (Level h) r := by
  intro h t
  let φ := flow (fun z => E z/(2*Real.pi)) t
  have hb : φ j-φ i=(r:UnitAddCircle) := by
    rw [show φ j-φ i=finiteClockPhasePoint (projectiveFrequency E i) t ⟨j,h⟩ from relative_phase E i ⟨j,h⟩ t]
    change ((t*(E j-E i)/(2*Real.pi):ℝ):UnitAddCircle)=_
    have hx : t*(E j-E i)/(2*Real.pi)=r-((k+1:ℕ):ℝ) := by
      dsimp only [t,pairDate]; push_cast; field_simp [(sub_pos.mpr he).ne']; ring
    rw [hx,AddCircle.coe_sub,nat_turn,sub_zero]
  have hrel (l : Level h) : φ l.val.val - φ i=(2:ℤ) • midPhases E i j h t l := by
    rw [show φ l.val.val-φ i=finiteClockPhasePoint (projectiveFrequency E i) t l.val from relative_phase E i l.val t]
    change ((t*(E l.val.val-E i)/(2*Real.pi):ℝ):UnitAddCircle)=(2:ℤ) • ((_ : ℝ):UnitAddCircle)
    rw [←AddCircle.coe_zsmul,zsmul_eq_mul]
    congr 1
    push_cast
    ring
  constructor
  · intro hface l _
    change (2:ℤ) • midPhases E i j h t l∈forwardUnitArc r
    rw [←hrel l]
    exact hface.2.2 l.val.val l.val.property (fun eq => l.property (Subtype.ext eq))
  · intro ht
    refine ⟨div_lt_div_of_pos_right he (by positivity),hb,?_⟩
    intro l hli hlj
    let u : Level h := ⟨⟨l,hli⟩,fun eq => hlj (congrArg Subtype.val eq)⟩
    exact (hrel u).symm ▸ ht u (mem_univ _)

/-- The even and odd contact clocks have identical free-phase variance.
The pinned interference term records their opposite endpoint parities. -/
theorem parity_form_rate (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) (i j : I) (he : E j<E i)
    (r : Icc (0:ℝ) (1/2)) (m : ℕ) (a : Fin 2) :
    let τ := 2*Real.pi/(E i-E j)
    let test (t : ℝ) := pairFace (forwardUnitArc r) (fun z => E z/(2*Real.pi)) r t i j
    let date (k : ℕ) := pairDate E i j r (2*k+a)
    let d := Fintype.card I-2
    Tendsto (fun T : ℝ => (∑ k∈tickIndices ((1-r)*τ+(a:ℕ)*τ) (2*τ) T,
      if test (date k) then intensity E m (date k) else 0)/T) atTop
      (𝓝 ((‖1+pinnedTerm r a m‖^2+d)*((r:ℝ)^d)/(2*τ))) := by
  intro τ test date d
  let h : j≠i := fun eq => he.ne (congrArg E eq)
  let b : {l : I // l≠i} := ⟨j,h⟩
  let u (k : ℕ) := midPhases E i j h (date k)
  have hτ : 0<τ := div_pos (by positivity) (sub_pos.mpr he)
  let A := (1-(r:ℝ)+(a:ℕ))*τ/2
  let f := projectiveFrequency E i
  have hturn : τ*f b=((-1:ℤ):ℝ)*(2*Real.pi) := by
    dsimp only [τ,b,f,projectiveFrequency]
    push_cast
    field_simp [(sub_pos.mpr he).ne']
    ring
  have hu : Tendsto (integerClockPrefixLaw u) atTop (𝓝 (finiteTorusHaarProbabilityMeasure (Level h))) := by
    have hp := pinned_phase_law f (maximallyProjectiveEnergy_projectiveFrequency_independent E hi i) b hτ.ne' (-1) hturn A
    have hx : u=(fun k : ℕ => finiteClockPhasePoint (fun l : Level h => f l.val) (A+(k:ℝ)*τ)) := by
      funext k l
      change (((date k)/2*(E l.val.val-E i)/(2*Real.pi):ℝ):UnitAddCircle)=((_:ℝ):UnitAddCircle)
      congr 1
      dsimp only [date,pairDate,A,τ,f,projectiveFrequency]
      push_cast
      ring
    exact hx ▸ hp
  let c := 1+pinnedTerm r a m
  let g : C(UnitAddTorus (Level h),ℝ) := ⟨fun x => ‖c+∑ l, oddPhase m l x‖^2, by
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_const.add
    apply continuous_finsetSum
    intro l _
    exact (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply l))).pow _⟩
  obtain ⟨hc,hb,hm⟩ := doubleBox_spec (Level h) r
  have hd : Fintype.card (Level h)=d := by
    have h₁ : Fintype.card {l : I // l≠i}=Fintype.card I-1 := by simp [Fintype.card_subtype_compl]
    have h₂ : Fintype.card (Level h)=Fintype.card {l : I // l≠i}-1 := by simp [Level,Fintype.card_subtype_compl]
    dsimp only [d]; omega
  have hx := sharp_weighted_clock u _ hu _ hc.measurableSet
    (by rwa [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume]) g (fun _ => sq_nonneg _)
  rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume] at hx
  have hg : (∫ x in doubleBox (Level h) r, g x)=(‖c‖^2+d)*(r:ℝ)^d := by
    change (∫ x in doubleBox (Level h) r, ‖c+∑ l, oddPhase m l x‖^2)=_
    simpa only [Finset.card_univ,hd,hm] using doubleBox_odd_variance (L:=Level h) r m c Finset.univ
  rw [hg] at hx
  have hw := weighted_tick_rate _ ((1-r)*τ+(a:ℕ)*τ) (2*τ) _ (mul_pos (by norm_num) hτ) hx
  apply hw.congr
  intro T
  apply congrArg (·/T)
  apply Finset.sum_congr rfl
  intro k _
  change (if u k∈doubleBox (Level h) r then g (u k) else 0)=_
  have htest : test (date k) ↔ u k∈doubleBox (Level h) r := face_iff_doubleBox E i j he r (2*k+a)
  rw [htest]
  split
  · exact (pair_intensity E i j he r a k m).symm
  · rfl

#print axioms parity_form_rate
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
