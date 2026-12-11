import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.PairFrequency

/-! # The scalar fit of a packet with one repeated level -/
open Set MeasureTheory Filter Topology
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
noncomputable section
open private relativeUnitPhasePacket_of_sub from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ShortArcHaar
open private relative_phase from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.PairFrequency
open private pinned_test_frequency from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.BoxLaw

private theorem fits_iff {I : Type*} [Fintype I] (p : I→UnitAddCircle) {r : ℝ} (hr : 0≤r) :
    p∈enclosingUnitArc r ↔ ∃ i, ∀ j, p j-p i∈forwardUnitArc r := by
  simp only [enclosingUnitArc,mem_iUnion,anchoredUnitArc,mem_setOf_eq]
  apply exists_congr
  intro i
  refine ⟨fun h j => ?_,fun h j _ => h j⟩
  by_cases e : j=i
  · rw [e,sub_self]
    exact ⟨0,⟨le_rfl,hr⟩,AddCircle.coe_zero 1⟩
  · exact h j e

private theorem drop_duplicate {I : Type*} [Fintype I] (p : I→UnitAddCircle) (i j : I)
    (hne : j≠i) (h : p i=p j) {r : ℝ} (hr : 0≤r) :
    p∈enclosingUnitArc r ↔ (fun u : {k : I // k≠i} => p u)∈enclosingUnitArc r := by
  classical
  let J := {k : I // k≠i}
  let f (k : I) : J := if e : k=i then ⟨j,hne⟩ else ⟨k,e⟩
  have hf (k : I) : p (f k)=p k := by by_cases e : k=i <;> simp [f,e,h]
  rw [fits_iff _ hr,fits_iff _ hr]
  exact ⟨fun ⟨k,hk⟩ => ⟨f k,fun l => by simpa only [hf] using hk l.val⟩,
    fun ⟨k,hk⟩ => ⟨k.val,fun l => by simpa only [hf] using hk (f l)⟩⟩

/-- Among the successive positive turns of an ordered pair, scalar
affordability has exactly the equal-phase law of D−1 independent levels. -/
theorem turn_fit_frequency {I : Type*} [Fintype I] [DecidableEq I] (E : I→ℝ)
    (hi : MaximallyProjectiveEnergy E) (i j : I) (he : E j<E i) (r : Icc (0:ℝ) (1/2)) :
    let τ := 2*Real.pi/(E i-E j)
    let w := fun u => E u/(2*Real.pi)
    Tendsto (fun N : ℕ => (countTicks (fun k => flow w (τ+k*τ)∈enclosingUnitArc r) (N+1):ℝ)/(N+1))
      atTop (𝓝 (((Fintype.card I-1:ℕ):ℝ)*(r:ℝ)^(Fintype.card I-2))) := by
  intro τ w
  let h : j≠i := fun e => he.ne (congrArg E e)
  let J := {k : I // k≠i}
  let b : J := ⟨j,h⟩
  let f := projectiveFrequency E i
  have hτ : 0<τ := div_pos (by positivity) (sub_pos.mpr he)
  have hpin : τ*f b=((-1:ℤ):ℝ)*(2*Real.pi) := by
    dsimp only [τ,f,b,projectiveFrequency]; push_cast; field_simp [(sub_pos.mpr he).ne']; ring
  have hp := pinned_test_frequency f (maximallyProjectiveEnergy_projectiveFrequency_independent E hi i)
    b hτ.ne' (-1) hpin τ (relativeEnclosingUnitArc b r) (isClosed_relativeEnclosingUnitArc b r).measurableSet
    (volume_frontier_relativeEnclosingUnitArc b r)
  let y (k : ℕ) := finiteClockPhasePoint (fun l : {z : J // z≠b} => f l.val) (τ+(k:ℝ)*τ)
  have hdim : Fintype.card J=Fintype.card I-1 := by simp [J,Fintype.card_subtype_compl]
  have mass : volume.real (relativeEnclosingUnitArc b r)=((Fintype.card I-1:ℕ):ℝ)*(r:ℝ)^(Fintype.card I-2) := by
    rw [Measure.real,volume_relativeEnclosingUnitArc,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal r.2.1,hdim,Nat.sub_sub]
  have eqtest (k : ℕ) : y k∈relativeEnclosingUnitArc b r ↔ flow w (τ+(k:ℝ)*τ)∈enclosingUnitArc r := by
    let t := τ+(k:ℝ)*τ
    let p := flow w t
    have hb : p j=p i := by
      apply sub_eq_zero.mp
      rw [show p j-p i=finiteClockPhasePoint f t b from relative_phase E i b t]
      change ((t*(E j-E i)/(2*Real.pi):ℝ):UnitAddCircle)=0
      rw [show t*(E j-E i)/(2*Real.pi)=-((k+1:ℕ):ℝ) by
        dsimp only [t,τ]; push_cast; field_simp [(sub_pos.mpr he).ne']; ring,AddCircle.coe_neg]
      have hm : (((k+1:ℕ):ℝ):UnitAddCircle)=0 :=
        (AddCircle.coe_eq_zero_iff 1).mpr ⟨((k+1:ℕ):ℤ),by simp [zsmul_eq_mul]⟩
      rw [hm,neg_zero]
    have hrel : y k=(fun l : {z : J // z≠b} => p l.val.val-p b.val) := by
      funext l
      change finiteClockPhasePoint f t l.val=p l.val.val-p j
      rw [hb]
      exact (relative_phase E i l.val t).symm
    have hpacket (l : J) : relativeUnitPhasePacket b (y k) l=p l.val-p b.val := by
      rw [hrel]
      exact relativeUnitPhasePacket_of_sub b (fun z : J => p z.val) l
    rw [drop_duplicate p i j h hb.symm r.2.1]
    change (relativeUnitPhasePacket b (y k))∈enclosingUnitArc r ↔ _
    rw [fits_iff _ r.2.1,fits_iff _ r.2.1]
    simp only [hpacket,sub_sub_sub_cancel_right]
    rfl
  change Tendsto (fun N : ℕ => (countTicks (fun k => y k∈relativeEnclosingUnitArc b r) (N+1):ℝ)/(N+1)) _ _ at hp
  simpa only [eqtest,mass] using hp

#print axioms turn_fit_frequency
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
