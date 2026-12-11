import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.Maximum.PairClosure
import GaloisForLFunctions.RHTower.ProjectiveWeightedTargetVolumeLower
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ClockSpectrum.AngularMetric

/-! # A nearby spectral phase coincidence from circle packing -/
open Filter MeasureTheory Set Topology Matrix Metric
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
noncomputable section

/-- Once D equal balls have total length greater than one, some phase pair
can be merged at their common point, moving each by less than the radius. -/
private theorem shared_center {I : Type*} [Fintype I] (p : I→UnitAddCircle) {r : ℝ}
    (hr : 0<r) (hs : r≤1/2) (hm : 1<(Fintype.card I:ℝ)*(2*r)) :
    ∃ i j c, i≠j ∧ dist c (p i)<r ∧ dist c (p j)<r := by
  by_contra hn
  have hd : Pairwise (fun i j => Disjoint (ball (p i) r) (ball (p j) r)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun c hi hj => hn ⟨i,j,c,hij,hi,hj⟩
  have hmass (i : I) : volume.real (ball (p i) r)=2*r := by
    rw [Measure.real,volume_eq_haarAddCircle,haarAddCircle_ball _ hs,ENNReal.toReal_ofReal (by positivity)]
  have h := measureReal_mono (μ:=volume) (subset_univ (⋃ i, ball (p i) r)) (measure_ne_top _ _)
  rw [measureReal_iUnion_fintype hd (fun _ => measurableSet_ball) (fun _ => measure_ne_top _ _)] at h
  have hone : volume.real (univ : Set UnitAddCircle)=1 := by
    rw [Measure.real,UnitAddCircle.measure_univ,ENNReal.toReal_one]
  rw [hone] at h
  simp only [hmass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact hm.not_ge h

/-- Any spectral unitary lies within 2πr of a packet with a repeated
phase whenever 2Dr>1. The operator bound has no dimension penalty. -/
theorem near_collision {K : ℕ} (V : unitaryGroup (Fin K→Bool) ℂ) (p : (Fin K→Bool)→UnitAddCircle)
    {r : ℝ} (hr : 0<r) (hs : r≤1/2) (hm : 1<(2:ℝ)^K*(2*r)) :
    ∃ q : (Fin K→Bool)→UnitAddCircle, ∃ i j, i≠j ∧ q i=q j ∧
      ‖packet V p-packet V q‖≤2*Real.pi*r := by
  have hm' : 1<(Fintype.card (Fin K→Bool):ℝ)*(2*r) := by simpa using hm
  obtain ⟨i,j,c,hij,hi,hj⟩ := shared_center p hr hs hm'
  let q := fun l => if l=i ∨ l=j then c else p l
  refine ⟨q,i,j,hij,by simp [q],?_⟩
  rw [packet,packet,←Matrix.sub_mul,←Matrix.mul_sub,Matrix.diagonal_sub,
    l2_opNorm_unitary_conj_eq V.2,Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonempty]
  intro l
  change ‖fourier 1 (p l)-fourier 1 (q l)‖≤_
  by_cases hl : l=i ∨ l=j
  · rw [show q l=c from if_pos hl,←norm_fourier_one_sub_sub_one]
    apply (RHTower.norm_fourier_one_sub_one_le_two_pi_mul_norm _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←dist_eq_norm,dist_comm]
    exact hl.elim (fun e => e ▸ hi.le) (fun e => e ▸ hj.le)
  · rw [show q l=p l from if_neg hl,sub_self,norm_zero]
    positivity

/-- The regular D-gon is at least 2/D from every repeated-phase packet.
Thus no uniform operator approximation can improve the order 1/D. -/
theorem regular_packet_separation {K : ℕ} (V : unitaryGroup (Fin K→Bool) ℂ) :
    ∃ p : (Fin K→Bool)→UnitAddCircle, ∀ (q : (Fin K→Bool)→UnitAddCircle),
      ¬Function.Injective q → 2/(2:ℝ)^K ≤ ‖packet V p-packet V q‖ := by
  let e := qubitConfigFin K
  let D := (2:ℕ)^K
  let p := fun l => ((((e l).val:ℝ)/(D:ℝ):ℝ):UnitAddCircle)
  have hex (t : ℝ) : fourier 1 (t:UnitAddCircle)=ClockSpectrum.expTurns t := by
    rw [fourier_coe_apply,ClockSpectrum.expTurns]
    apply congrArg Complex.exp
    push_cast
    ring
  refine ⟨p,?_⟩
  intro q hq
  obtain ⟨i,j,hij,he⟩ := Function.not_injective_iff.mp hq
  have hd := ClockSpectrum.root_separation (e i) (e j) (e.injective.ne he)
  have hpair : 4/(D:ℝ)≤‖fourier 1 (p i)-fourier 1 (p j)‖ := by simpa only [p,hex] using hd
  have bound (l) : ‖fourier 1 (p l)-fourier 1 (q l)‖≤‖packet V p-packet V q‖ := by
    rw [packet,packet,←Matrix.sub_mul,←Matrix.mul_sub,Matrix.diagonal_sub,
      l2_opNorm_unitary_conj_eq V.2,Matrix.l2_opNorm_diagonal]
    exact norm_le_pi_norm (fun z => fourier 1 (p z)-fourier 1 (q z)) l
  have ht := norm_sub_le_norm_sub_add_norm_sub (fourier 1 (p i)) (fourier 1 (q i)) (fourier 1 (p j))
  rw [norm_sub_rev (fourier 1 (q i)) (fourier 1 (p j)),hij] at ht
  have h₁ := bound i
  rw [hij] at h₁
  have hD : (D:ℝ)=(2:ℝ)^K := by simp [D]
  rw [hD] at hpair
  have h := hpair.trans (ht.trans (add_le_add h₁ (bound j)))
  calc
    2/(2:ℝ)^K=(4/(2:ℝ)^K)/2 := by ring
    _ ≤ (‖packet V p-packet V q‖+‖packet V p-packet V q‖)/2 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

#print axioms regular_packet_separation
#print axioms near_collision
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
