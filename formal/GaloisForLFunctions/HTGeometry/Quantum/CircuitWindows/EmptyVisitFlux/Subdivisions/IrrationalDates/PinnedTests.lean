import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.IrrationalDates.JointClock
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.EntrySigns

/-! # Phase tests on a nonresonant closing clock -/

open Filter Topology MeasureTheory Set
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
open AdaptiveSampling
open private tick_rate from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.PhysicalClock
open private relative_phase from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.PairFrequency
open private nat_turn from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.WindingClasses
open private merge_records from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.EntrySigns
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Free levels of an ordered closing face, after fixing both endpoints. -/
abbrev FaceLevels (i j : I) (hne : j≠i) := {l : {k : I // k≠i} // l≠⟨j,hne⟩}

/-- Evaluate an independent observation on the physical dates selected by
the closing clock. The scalar box supplies the factor r^(D-2). -/
theorem pair_test_rate (E : I → ℝ) (i j : I) (g : J → ℝ) (α : ℝ)
    (hfree : ∀ he : E j<E i, FreeAtStep (Sum.elim
      (fun l : FaceLevels i j (fun eq => he.ne (congrArg E eq)) => projectiveFrequency E i l.val)
      (fun l => α*g l)) (2*Real.pi/(E i-E j))) (r : Icc (0:ℝ) (1/2)) (Y : Set (J → UnitAddCircle))
    (hY : MeasurableSet Y) (hy : volume (frontier Y)=0) :
    Tendsto (fun T : ℝ => (((markedDates E i j r (forwardUnitArc r) T).filter
        (fun t => finiteClockPhasePoint g (α*t)∈Y)).card:ℝ)/T) atTop
        (𝓝 (volume.real Y*((r:ℝ)^(Fintype.card I-2)*(max 0 (E i-E j)/(2*Real.pi))))) := by
  classical
  by_cases he : E j<E i
  swap
  · simp [markedDates,he,max_eq_left (sub_nonpos.mpr (le_of_not_gt he))]
  let U := {l : I // l≠i}
  let b : U := ⟨j,fun eq => he.ne (congrArg E eq)⟩
  let L := {l : U // l≠b}
  let ω := projectiveFrequency E i
  let f (l : L) := ω l.val
  let τ := 2*Real.pi/(E i-E j)
  have ht : 0<τ := div_pos (by positivity) (sub_pos.mpr he)
  let a := (1-(r:ℝ))*τ
  let date := pairDate E i j r
  have hdate (k : ℕ) : date k=a+(k:ℝ)*τ := by dsimp only [date,a,pairDate,τ]; ring
  have hb (k : ℕ) : flow (fun z => E z/(2*Real.pi)) (date k) j -
      flow (fun z => E z/(2*Real.pi)) (date k) i=((r:ℝ):UnitAddCircle) := by
    rw [relative_phase E i b]
    change ((date k*(E j-E i)/(2*Real.pi):ℝ):UnitAddCircle)=_
    rw [show date k*(E j-E i)/(2*Real.pi)=(r:ℝ)-((k+1:ℕ):ℝ) by
      dsimp only [date,pairDate]; push_cast; field_simp [(sub_pos.mpr he).ne']; ring,
      AddCircle.coe_sub,nat_turn,sub_zero]
  have hface (k : ℕ) : pairFace (forwardUnitArc r) (fun z => E z/(2*Real.pi)) r (date k) i j ↔
      finiteClockPhasePoint f (date k)∈closedBox L r := by
    have hphase (l : L) : flow (fun z => E z/(2*Real.pi)) (date k) l.val.val -
        flow (fun z => E z/(2*Real.pi)) (date k) i=finiteClockPhasePoint f (date k) l :=
      relative_phase E i l.val (date k)
    constructor
    · intro h l _
      exact (hphase l) ▸ h.2.2 l.val.val l.val.property (fun eq => l.property (Subtype.ext eq))
    · intro h
      refine ⟨div_lt_div_of_pos_right he (by positivity),hb k,?_⟩
      intro l hli hlj
      let z : L := ⟨⟨l,hli⟩,fun eq => hlj (congrArg Subtype.val eq)⟩
      exact (hphase z).symm ▸ h z (mem_univ z)
  have hdim : Fintype.card L=Fintype.card I-2 := by
    have hu : Fintype.card U=Fintype.card I-1 := by simp [U,Fintype.card_subtype_compl]
    have hl : Fintype.card L=Fintype.card U-1 := by simp [L,Fintype.card_subtype_compl]
    omega
  have hc : IsClosed (closedBox L r) := isClosed_set_pi fun _ _ => isClosed_forwardUnitArc _
  obtain ⟨_,_,hv,hb'⟩ := box_volumes (I:=L) r
  have hm : volume.real (closedBox L r)=(r:ℝ)^(Fintype.card I-2) := by
    rw [Measure.real,hv,ENNReal.toReal_pow,ENNReal.toReal_ofReal r.2.1,hdim]
  have h := joint_test_frequency f g τ α a (hfree he) _ _ hc.measurableSet hY hb' hy
  let test k := pairFace (forwardUnitArc r) (fun z => E z/(2*Real.pi)) r (date k) i j ∧
    finiteClockPhasePoint g (α*date k)∈Y
  have hticks : Tendsto (fun N : ℕ => (countTicks test (N+1):ℝ)/(N+1)) atTop
      (𝓝 ((r:ℝ)^(Fintype.card I-2)*volume.real Y)) := by
    simp only [test,hface]
    simpa only [hdate,hm] using h
  have hlim := tick_rate test a τ _ ht hticks
  have hinj : Function.Injective (pairDate E i j r) := by
    intro k l h
    change (1-(r:ℝ)+(k:ℝ))*τ=(1-(r:ℝ)+(l:ℝ))*τ at h
    exact_mod_cast (add_left_cancel (mul_right_cancel₀ ht.ne' h) : (k:ℝ)=(l:ℝ))
  rw [max_eq_right (sub_pos.mpr he).le,show volume.real Y*((r:ℝ)^(Fintype.card I-2)*
      ((E i-E j)/(2*Real.pi)))=((r:ℝ)^(Fintype.card I-2)*volume.real Y)/τ by dsimp only [τ]; field_simp]
  apply hlim.congr
  intro T
  simp only [markedDates,if_pos he,Finset.filter_image,Finset.card_image_of_injective _ hinj]
  apply congrArg (fun S : Finset ℕ => (S.card:ℝ)/T)
  ext k
  simp only [Finset.mem_filter,test,date,a,τ,and_assoc]

/-- Merging all closing labels preserves the test mass because excess
label multiplicity has vanishing density. -/
theorem entry_test_fraction [Nontrivial I] (E : I→ℝ) (hi : MaximallyProjectiveEnergy E)
    (r a : ℝ) (hr : 0<r) (hs : r<1/2) (test : ℝ→Prop)
    (hl : ∀ p : I×I, Tendsto (fun T : ℝ => (((markedDates E p.1 p.2 r (forwardUnitArc r) T).filter test).card:ℝ)/T)
      atTop (𝓝 (a*(r^(Fintype.card I-2)*(max 0 (E p.1-E p.2)/(2*Real.pi)))))) :
    Tendsto (fun T : ℝ => (((entryDates E r T).filter test).card:ℝ)/(entryDates E r T).card)
      atTop (𝓝 a) := by
  classical
  let R : Icc (0:ℝ) (1/2) := ⟨r,hr.le,hs.le⟩
  let rate (p : I×I) := r^(Fintype.card I-2)*(max 0 (E p.1-E p.2)/(2*Real.pi))
  let F (p : I×I) := markedDates E p.1 p.2 r (forwardUnitArc r)
  let A (p : I×I) (T : ℝ) := (F p T).filter test
  let v := r^(Fintype.card I-2)*pairTurnRate E
  have hv : 0<v := mul_pos (pow_pos hr _) (pair_rate_pos E hi)
  have hvsum : ∑ p, rate p=v := by dsimp only [rate,v,pairTurnRate]; rw [Finset.mul_sum]
  have hfull : Tendsto (fun T : ℝ => ((entryDates E r T).card:ℝ)/T) atTop (𝓝 v) :=
    entry_count_rate E hi hr hs
  have hF : Tendsto (fun T : ℝ => (∑ p, ((F p T).card:ℝ))/T) atTop (𝓝 v) := by
    simp_rw [Finset.sum_div,←hvsum]
    exact tendsto_finsetSum _ fun p _ => markedDates_rate E hi p.1 p.2 R _ (Or.inr rfl)
  have hA : Tendsto (fun T : ℝ => (∑ p, ((A p T).card:ℝ))/T) atTop (𝓝 (a*v)) := by
    simp_rw [Finset.sum_div,←hvsum,Finset.mul_sum]
    exact tendsto_finsetSum _ fun p _ => hl p
  have h := (merge_records F A (fun _ _ => Finset.filter_subset ..) v _ hfull hF hA).div hfull hv.ne'
  rw [mul_div_cancel_right₀ _ hv.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have heq : Finset.univ.biUnion (fun p => A p T) = (entryDates E r T).filter test := by
    ext t
    simp only [entryDates,Finset.mem_filter,Finset.mem_biUnion,A,F,Finset.mem_univ,true_and]
    exact ⟨fun ⟨p,hp,ht⟩ => ⟨⟨p,hp⟩,ht⟩,fun ⟨⟨p,hp⟩,ht⟩ => ⟨p,hp,ht⟩⟩
  change (((Finset.univ.biUnion (fun p => A p T)).card:ℝ)/T)/(((entryDates E r T).card:ℝ)/T)=_
  rw [heq]
  exact div_div_div_cancel_right₀ hT.ne' _ _

#print axioms pair_test_rate
#print axioms entry_test_fraction
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
