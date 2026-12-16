import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Reading
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Dimers.Physical
import GaloisForLFunctions.HTGeometry.RealPolynomialZeroMeasure
import GaloisForLFunctions.HTGeometry.PauliChainPlateauLaw
import GaloisForLFunctions.HTGeometry.SpectralActionPhase
import GaloisForLFunctions.HTGeometry.ChainPauliFinFamily
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.Physical
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.HiddenRotatedMatchgateTube
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.FreeAxis.QubitFrame
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.FreeAxis.PathConjugation

/-! # Two independent energy responses on each physical support

If A is a product of two commuting chain terms C and D, the
Hamiltonian B+C+D has trace derivatives in directions A and B
distinguished by its second and third moments. Simplicity can be
restored by a small displacement before using monodromy. -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SingleDirection
noncomputable section
open MeasureTheory Filter Topology
open PrescribedTimes PathMonodromy SpectralJets SpectralJets.IsospectralFrames
variable {k n : ℕ}
open SpectralJets.MomentResponse
abbrev Index (n : ℕ) := Fin (Fintype.card (ChainLabel (n+2)))

def idx (p : PathLabel n) : Index n := (pathCoeffEquiv n).symm p

def P (a : Index n) := chainPauliFin (n+2) a

def S (x : X n) := spectralEnsembleMatrix (chainPauliFin (n+2)) x

def witness (a b : Index n) (x : X n) : ℂ :=
  trace (S x*P a)*trace ((S x)^2*P b)-trace (S x*P b)*trace ((S x)^2*P a)

private theorem tr0 (a : Index n) : trace (P a) = 0 := by
  rw [P,chainPauliFin,trace_reindex_qubitConfigFin]
  exact finitePauliMatrix_trace_eq_zero_of_ne_identity _
    ((Fintype.equivFin (ChainLabel (n+2))).symm a).2.2

private theorem tr2 (a b : Index n) :
    trace (P a*P b) = if a=b then (2:ℂ)^(n+2) else 0 := by
  simp only [P,trace_chainPauliFin_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]

private theorem involution (a : Index n) : P a*P a=1 := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (qubitConfigFin (n+2))
  let w := ((Fintype.equivFin (ChainLabel (n+2))).symm a).val
  change e (finitePauliMatrix w)*e (finitePauliMatrix w)=1
  rw [←map_mul,finitePauliMatrix_mul_self,map_one]

private theorem square_mixed {a b c d : Index n}
    (hb : b ≠ d) (he : P c*P a=P d) :
    trace (P b*P c*P a) = 0 := by
  rw [mul_assoc,he,tr2,if_neg hb]

private theorem tr3 {a b c d : Index n} (hbc : b ≠ c) (hbd : b ≠ d)
    (he : P c*P d=P a) (he' : P d*P c=P a) :
    trace ((P b+P c+P d)^2*P a) = 2*(2:ℂ)^(n+2) := by
  have hc : P c*P a=P d := by rw [←he,←mul_assoc,involution,one_mul]
  have hd : P d*P a=P c := by rw [←he',←mul_assoc,involution,one_mul]
  have h₁ := square_mixed hbd hc
  have h₂ := square_mixed hbc hd
  have h₃ : trace (P c*P b*P a)=0 := by
    rw [trace_mul_cycle,show P a*P c=P d by rw [←he',mul_assoc,involution,mul_one],
      tr2,if_neg hbd.symm]
  have h₄ : trace (P d*P b*P a)=0 := by
    rw [trace_mul_cycle,show P a*P d=P c by rw [←he,mul_assoc,involution,mul_one],
      tr2,if_neg hbc.symm]
  simp only [pow_two,add_mul,mul_add,trace_add,involution,one_mul,tr0,h₁,h₂,h₃,h₄,
    he,he',Matrix.trace_one,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  ring

private theorem exists_witness {a b c d : Index n} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (he : P c*P d=P a) (he' : P d*P c=P a) :
    ∃ x : X n, witness a b x ≠ 0 := by
  let M := Submodule.span ℝ (Set.range (chainPauliFin (n+2)))
  have hm (i : Index n) : P i ∈ M := Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨x,hx⟩ := mem_range_spectralEnsembleMatrix_of_mem_span
    (M.add_mem (M.add_mem (hm b) (hm c)) (hm d))
  change S x=P b+P c+P d at hx
  refine ⟨x,?_⟩
  rw [witness,hx,tr3 hbc hbd he he']
  simp only [add_mul,trace_add,tr2,if_true,if_neg hab.symm,if_neg hac.symm,if_neg had.symm,
    if_neg hbc.symm,if_neg hbd.symm,add_zero,zero_add,zero_mul,zero_sub,ne_eq,neg_eq_zero,mul_eq_zero]
  norm_num

private theorem simple_witness {a b : Index (k+1)} (hw : ∃ x, witness a b x ≠ 0) :
    ∃ x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)), witness a b x ≠ 0 := by
  have hc : Continuous (S (n:=k+1)) := continuous_spectralEnsembleMatrix _
  have ht (q : ℕ) (i : Index (k+1)) :
      Continuous (fun x => trace ((S x)^q*P i)) :=
    ((hc.pow q).mul continuous_const).matrix_trace
  have h : Continuous (witness a b) := by
    simpa only [pow_one,witness] using ((ht 1 a).mul (ht 2 b)).sub ((ht 1 b).mul (ht 2 a))
  have hp := realMvPolynomial_zero_set_volume_fin _ _ (spectralDiscriminantPoly_chainPauliFin_succ_ne_zero k)
  have hn := (isOpen_ne_fun h (continuous_const (y:=(0:ℂ)))).measure_ne_zero volume hw
  obtain ⟨x,hx,hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn
    (ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hp))
  exact ⟨x,(injective_eigenvalues_iff_eval_spectralDiscriminantPoly_ne_zero _ _).mpr hs,hx⟩

def axes (a b : Index n) : Fin 2 → Index n := Fin.cons a (Fin.cons b Fin.elim0)

private theorem zero_of_moments {A B C D u v : ℂ} (h : A*D-B*C ≠ 0)
    (h₁ : u*A+v*B=0) (h₂ : u*C+v*D=0) : u=0 ∧ v=0 := by
  constructor
  · apply (mul_eq_zero.mp (show u*(A*D-B*C)=0 by
      linear_combination D*h₁-B*h₂)).resolve_right h
  · apply (mul_eq_zero.mp (show v*(A*D-B*C)=0 by
      linear_combination A*h₂-C*h₁)).resolve_right h

private theorem response_witness {a b : Index n} (x : X n)
    (hs : x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (n+2)))
    (hw : witness a b x ≠ 0) :
    independentModConstants (pathResponse (n+2) x (fun i => [axes a b i])) := by
  intro u hh
  let V := chainPauliFin_isHermitian (n+2)
  let E := sortedEnsembleSpectrum V x
  let R := slope V x
  let z := (u 0:ℂ)*R 0 a+(u 1:ℂ)*R 0 b
  have he (j) : (u 0:ℂ)*R j a+(u 1:ℂ)*R j b=z := by
    have h := congrArg Complex.ofReal (hh j 0)
    simp only [combine,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      axes,Fin.cons_zero,Fin.cons_succ,Complex.ofReal_add,Complex.ofReal_mul] at h
    exact h
  have hm (q : ℕ) : (u 0:ℂ)*trace (S x ^ q * P a)+(u 1:ℂ)*trace (S x ^ q * P b) =
      ∑ j, (E j:ℂ)^q*z := by
    rw [S,P,P,trace_slope V x hs,trace_slope V x hs,Finset.mul_sum,Finset.mul_sum,
      ←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [←he j]
    dsimp only [R,E]
    ring
  have hz := hm 0
  simp only [pow_zero,one_mul,tr0,mul_zero,zero_add,Finset.sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hz
  have hz' : z=0 := (mul_eq_zero.mp hz.symm).resolve_left (by norm_num)
  have h₁ := hm 1
  have h₂ := hm 2
  simp only [pow_one,hz',mul_zero,sum_const_zero] at h₁ h₂
  obtain ⟨ha,hb⟩ := zero_of_moments (A:=trace (S x * P a)) (B:=trace (S x * P b))
    (C:=trace (S x ^ 2 * P a)) (D:=trace (S x ^ 2 * P b)) hw h₁ h₂
  funext i
  fin_cases i
  · exact Complex.ofReal_injective (ha.trans Complex.ofReal_zero.symm)
  · exact Complex.ofReal_injective (hb.trans Complex.ofReal_zero.symm)

def Detectable (a b : PathLabel (k+1)) :=
  ∃ x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)),
    independentModConstants (pathResponse (k+3) x (fun i => [axes (idx a) (idx b) i]))

private theorem detectable {a b c d : PathLabel (k+1)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (he : P (idx c)*P (idx d)=P (idx a)) (he' : P (idx d)*P (idx c)=P (idx a)) :
    Detectable a b := by
  have ht : Function.Injective (idx (n:=k+1)) := (pathCoeffEquiv (k+1)).symm.injective
  obtain ⟨x,hx,hw⟩ := simple_witness
    (exists_witness (ht.ne hab) (ht.ne hac) (ht.ne had) (ht.ne hbc) (ht.ne hbd) he he')
  exact ⟨x,hx,response_witness x hx hw⟩

private theorem numbered (a : PathLabel n) :
    P (idx a)=Matrix.reindex (qubitConfigFin (n+2)) (qubitConfigFin (n+2))
      (finitePauliMatrix (pathWord a)) := by
  have he : ((Fintype.equivFin (ChainLabel (n+2))).symm (idx a)).val=pathWord a := by
    simp only [idx,pathCoeffEquiv,Equiv.symm_trans_apply,Equiv.symm_symm,
      Equiv.symm_apply_apply,pathLabelEquiv_val]
  rw [P,chainPauliFin,he]

private theorem product_eq (e : Fin (n+1)) (a b : Fin 3) :
    P (idx (.inl (e.castSucc,a)))*P (idx (.inl (e.succ,b)))=P (idx (.inr (e,a,b))) := by
  rw [numbered,numbered,numbered,reindex_qubitConfigFin_mul,pathWord,pathWord,pathWord,
    Dimers.pair_product]
  rfl

private theorem reverse_eq {a b c : Index n} (h : P a*P b=P c) : P b*P a=P c := by
  have he (i : Index n) : star (P i)=P i := (chainPauliFin_isHermitian (n+2) i).isSelfAdjoint
  have hh := congrArg star h
  rwa [star_mul,he,he,he] at hh

abbrev site (i : Fin (n+2)) (a : Fin 3) : PathLabel n := .inl (i,a)
abbrev bond (e : Fin (n+1)) (a b : Fin 3) : PathLabel n := .inr (e,a,b)

theorem bond_pair (e : Fin (k+2)) : Detectable (bond e 0 0) (bond e 2 2) :=
  detectable (by simp [bond]) (by simp [bond]) (by simp [bond]) (by simp [bond])
    (by simp [bond]) (product_eq e 0 0) (reverse_eq (product_eq e 0 0))

theorem site_pair (i : Fin (k+3)) : Detectable (site i 0) (site i 2) := by
  cases i using Fin.lastCases with
  | cast j =>
    have h := product_eq j 0 2
    have he : P (idx (bond j 0 2))*P (idx (site j.succ 2))=P (idx (site j.castSucc 0)) := by
      rw [←h,mul_assoc,involution,mul_one]
    apply detectable _ _ _ _ _ he (reverse_eq he) <;>
      simp [site,bond,j.castSucc_lt_succ.ne]
  | last =>
    let j := Fin.last (k+1)
    change Detectable (site j.succ 0) (site j.succ 2)
    have h := product_eq j 2 0
    have he : P (idx (site j.castSucc 2))*P (idx (bond j 2 0))=P (idx (site j.succ 0)) := by
      rw [←h,←mul_assoc,involution,one_mul]
    apply detectable _ _ _ _ _ he (reverse_eq he) <;>
      simp [site,bond,j.castSucc_lt_succ.ne.symm]

#print axioms bond_pair
#print axioms site_pair
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SingleDirection

/-! ## Independent laboratory axes and locally invisible directions

The distance to each budget is unchanged by rotating every spin
separately. Analytic continuation in the rotation angle makes the
space of locally invisible directions invariant under a full rotation. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SingleDirection
noncomputable section
open MeasureTheory Filter Topology
open PrescribedTimes PathMonodromy SpectralJets SpectralJets.IsospectralFrames
variable {k n : ℕ}
open PrecisionReturns AccuracyScales.TenthPlateau DiagonalSynthesis
open Dephasing.GappedSpin.CentralCut.FreeAxis
open private rotation spinor spinor_unitary rotation_orthogonal spinor_conjugates from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.FreeAxis.QubitFrame
open private sum4_comm' from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.HiddenRotatedMatchgateTube
open private crossingTimes from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.CrossingOrigin

abbrev Site (n : ℕ) := Fin (n+2)
abbrev Tri := Matrix (Fin 3) (Fin 3) ℝ
abbrev Frames (n : ℕ) := Site n → Tri

def row (R : Frames n) (x : X n) : PathLabel n → ℝ
  | .inl (i,a) => ∑ b, R i a b * x (idx (site i b))
  | .inr (e,a,b) => ∑ c, ∑ d, R e.castSucc a c * R e.succ b d * x (idx (bond e c d))

def turn (R : Frames n) (x : X n) (a : Index n) := row R x (pathCoeffEquiv n a)

theorem turn_idx (R : Frames n) (x : X n) (p : PathLabel n) :
    turn R x (idx p)=row R x p := by rw [turn,idx,Equiv.apply_symm_apply]

private theorem idx_surj (n) : Function.Surjective (idx (n:=n)) :=
  (pathCoeffEquiv n).symm.surjective

private theorem turn_unit (x : X n) : turn (fun _ => 1) x=x := by
  funext i
  obtain ⟨p,rfl⟩ := idx_surj n i
  rw [turn_idx]
  rcases p with ⟨v,a⟩|⟨e,a,b⟩ <;>
    simp [row,Matrix.one_apply,ite_mul,site,bond]

private theorem turn_mul (R S : Frames n) (x : X n) :
    turn R (turn S x) = turn (fun i => R i*S i) x := by
  funext i
  obtain ⟨p,rfl⟩ := idx_surj n i
  rw [turn_idx,turn_idx]
  rcases p with ⟨v,a⟩|⟨e,a,b⟩
  · simp only [row,turn_idx,site,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  simp only [row,turn_idx,bond,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  rw [sum4_comm']
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

private theorem turn_line (R : Frames n) (x y : X n) (z : ℝ) :
    turn R (x+z • y)=turn R x+z • turn R y := by
  funext i
  obtain ⟨p,rfl⟩ := idx_surj n i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,turn_idx,turn_idx,turn_idx]
  rcases p with ⟨v,a⟩|⟨e,a,b⟩ <;>
    simp only [row,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum,mul_left_comm z]

private theorem axes_generator (F : Site n → SpinFrame) (x : X n) :
    let U := prodLocalMatrix (fun i => (F i).U)
    U*numberedGenerator n x*star U=numberedGenerator n (turn (fun i => (F i).R) x) := by
  let u : PathShell n := WithLp.toLp 2 (fun i => x (idx i))
  let v : PathShell n := WithLp.toLp 2 (row (fun i => (F i).R) x)
  have hx : numberedGenerator n x=pathHamiltonian u := by
    simpa only [u,idx,WithLp.ofLp_toLp,Equiv.symm_apply_apply] using numberedGenerator_shell n u
  intro U
  rw [hx,show numberedGenerator n (turn (fun i => (F i).R) x)=pathHamiltonian v from
    numberedGenerator_shell n v]
  exact prodLocalMatrix_conj_pathHamiltonian (fun i => (F i).U) (fun i => (F i).R)
    (fun i => (F i).unitary.2) (fun i => (F i).conjugates) u v
    (fun _ _ => rfl) (fun _ _ _ => rfl)

private theorem rotated_fit {s : ℕ} {r : ℝ} {M : DiagonalSynthesis.Register (n+2)}
    (U : Site n → Matrix Bool Bool ℂ) (hu : ∀ i, star (U i)*U i=1 ∧ U i*star (U i)=1)
    (h : HasProjectiveCircuitApproximation (n+2) r s M) :
    HasProjectiveCircuitApproximation (n+2) r s (prodLocalMatrix U*M*star (prodLocalMatrix U)) := by
  obtain ⟨z,hz,C,hC,he⟩ := h
  obtain ⟨w,hw,D,hD,h'⟩ := realizes_conj_prodLocalMatrix U hu
    (show Realizes s (z • C.eval.val) from ⟨z,hz,C,hC,rfl⟩)
  refine ⟨w,hw,D,hD,?_⟩
  rw [←h',←Matrix.sub_mul,←Matrix.mul_sub,
    l2_opNorm_unitary_conj_eq (prodLocalMatrix_mem_unitary U hu)]
  exact he

theorem gate_distance (F : Site n → SpinFrame) (x : X n) (s : ℕ) (t : ℝ) :
    pathGateDistance n s (turn (fun i => (F i).R) x) t=pathGateDistance n s x t := by
  let U := fun i => (F i).U
  let W := prodLocalMatrix U
  have hu := fun i => (F i).unitary
  have hw : W ∈ unitary _ := prodLocalMatrix_mem_unitary U hu
  let V : Matrix.unitaryGroup (Site n → Bool) ℂ := ⟨W,hw⟩
  have hev := unitaryEvolution_conj W (numberedGenerator n x) (Unitary.isUnit_coe (U:=V)) t
  rw [inv_eq_star_of_mem_unitary hw] at hev
  have hH : W*numberedGenerator n x*star W=numberedGenerator n (turn (fun i => (F i).R) x) :=
    axes_generator F x
  rw [hH] at hev
  unfold pathGateDistance
  rw [hev]
  apply le_antisymm
  · apply (hasProjectiveCircuitApproximation_iff_infDist ..).mp
    exact rotated_fit U hu ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr le_rfl)
  apply (hasProjectiveCircuitApproximation_iff_infDist ..).mp
  have hu' (i) : star (star (U i))*star (U i)=1 ∧ star (U i)*star (star (U i))=1 := by
    rw [star_star]
    exact ⟨(hu i).2,(hu i).1⟩
  let M := W*unitaryEvolution (numberedGenerator n x) t*star W
  have h := rotated_fit (fun i => star (U i)) hu'
    ((hasProjectiveCircuitApproximation_iff_infDist M s _).mpr le_rfl)
  rw [←prodLocalMatrix_star,star_star] at h
  have hM : star W*M*W=unitaryEvolution (numberedGenerator n x) t := by
    unfold M
    rw [mul_assoc (star W) _ W,mul_assoc _ (star W),hw.1,mul_one,←mul_assoc,hw.1,one_mul]
  change HasProjectiveCircuitApproximation (n+2)
    (Metric.infDist M (phaseCircuitMatrixImageAtMost (n+2) s)) s (star W*M*W) at h
  rwa [hM] at h

def Invariant (f : X n → ℝ) := ∀ (F : Site n → SpinFrame) x,
  f (turn (fun i => (F i).R) x)=f x

theorem invariant_crossing (n) : Invariant (initial n) := by
  intro F x
  unfold initial crossingOrigin
  apply congrArg sInf
  ext t
  simp only [crossingTimes,Set.mem_setOf_eq,gate_distance]

theorem invariant_visit (n s) : Invariant (absolute n s) := by
  intro F x
  rw [absolute,absolute,invariant_crossing n F x]
  unfold visit firstVisit
  apply congrArg sInf
  ext t
  simp only [visitSet,Set.mem_setOf_eq,hasProjectiveCircuitApproximation_iff_infDist]
  exact and_congr_right fun _ => congrArg (fun z => z≤(1:ℝ)/10) (gate_distance F x s t)

#print axioms gate_distance
#print axioms invariant_crossing
#print axioms invariant_visit

/-! ## Analytic rotations -/

inductive Move where
  | still | flipX | flipY | mix

def direction : Move → ℝ × ℝ × ℝ
  | .still => (1,0,0)
  | .flipX => (0,0,1)
  | .flipY => (0,1,0)
  | .mix => (2,1,1)

def coords (q : Move) (t : ℝ) :=
  (1+t*((direction q).1-1),t*(direction q).2.1,t*(direction q).2.2)

def weight (p : ℝ × ℝ × ℝ) := p.1^2+p.2.1^2+p.2.2^2

private theorem positive (q : Move) (t : ℝ) : 0 < weight (coords q t) := by
  by_cases ht : t=0
  · subst t; norm_num [coords,weight]
  have hs := sq_pos_of_ne_zero ht
  cases q <;> simp only [coords,direction,weight] <;> nlinarith only
    [hs,sq_nonneg (1-t),sq_nonneg (1+t)]

def rotate (q : Move) (t : ℝ) : Tri :=
  fun i j => rotation (coords q t).1 (coords q t).2.1 (coords q t).2.2 i j /
    weight (coords q t)

private theorem realizable (q : Move) (t : ℝ) : ∃ F : SpinFrame, F.R=rotate q t := by
  let a := (coords q t).1
  let b := (coords q t).2.1
  let c := (coords q t).2.2
  let w := Real.sqrt (weight (coords q t))
  have hw : 0<w := Real.sqrt_pos.mpr (positive q t)
  have he : w^2=weight (coords q t) := Real.sq_sqrt (positive q t).le
  have hn : (a/w)^2+(b/w)^2+(c/w)^2=1 := by
    simp only [div_pow,←add_div]
    rw [div_eq_one_iff_eq (pow_ne_zero _ hw.ne'),he]
    rfl
  refine ⟨⟨spinor (a/w) (b/w) (c/w), rotation (a/w) (b/w) (c/w),spinor_unitary _ _ _ hn,
    rotation_orthogonal _ _ _ hn,spinor_conjugates _ _ _⟩,?_⟩
  ext i j
  change rotation (a/w) (b/w) (c/w) i j = rotation a b c i j / weight (coords q t)
  rw [←he]
  fin_cases i <;> fin_cases j <;> simp only [rotation] <;> field_simp

private theorem rotate_zero (q : Move) : rotate q 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotate,coords,rotation,weight,Matrix.one_apply]

private theorem analytic_rotate (q : Move) (i j : Fin 3) (t : ℝ) :
    AnalyticAt ℝ (fun u => rotate q u i j) t := by
  change AnalyticAt ℝ ((fun u => rotation (coords q u).1 (coords q u).2.1
    (coords q u).2.2 i j) / (fun u => weight (coords q u))) t
  refine AnalyticAt.div ?_ ?_ (positive q t).ne'
  · fin_cases i <;> fin_cases j <;> simp only [rotation,coords] <;> fun_prop
  · unfold weight coords
    fun_prop

private theorem analytic_turn {R : ℝ → Frames n} (x : X n) (t : ℝ)
    (ha : ∀ i a b, AnalyticAt ℝ (fun u => R u i a b) t) :
    AnalyticAt ℝ (fun u => turn (R u) x) t := by
  rw [analyticAt_pi_iff]
  intro i
  obtain ⟨p,rfl⟩ := idx_surj n i
  simp only [turn_idx]
  rcases p with ⟨v,a⟩|⟨e,a,b⟩
  · exact Finset.analyticAt_fun_sum _ fun c _ => (ha v a c).mul analyticAt_const
  exact Finset.analyticAt_fun_sum _ fun c _ => Finset.analyticAt_fun_sum _ fun d _ =>
    ((ha e.castSucc a c).mul (ha e.succ b d)).mul analyticAt_const

/-- Directions killed throughout an open neighborhood. -/
def silent (f : X n → ℝ) (p : X n) : Submodule ℝ (X n) where
  carrier := {v | ∀ᶠ y in 𝓝 p, fderiv ℝ f y v=0}
  zero_mem' := .of_forall fun _ => map_zero _
  add_mem' := by
    intro u v hu hv
    filter_upwards [hu,hv] with y hy hy' using (map_add _ u v).trans (by rw [hy,hy',add_zero])
  smul_mem' := by
    intro r u hu
    filter_upwards [hu] with y hy using (map_smul _ r u).trans (by rw [hy,smul_zero])

variable {f : X n → ℝ} {p v : X n}

private theorem consistency (hf : Invariant f) (q : Site n → Move) (t : ℝ) (x : X n) :
    f (turn (fun i => rotate (q i) t) x)=f x ∧
    turn (fun i => rotate (q i) t) (turn (fun i => (rotate (q i) t)ᵀ) x)=x := by
  choose F hF using fun i => realizable (q i) t
  have he : (fun i => (F i).R)=(fun i => rotate (q i) t) := funext hF
  refine ⟨he ▸ hf F x,?_⟩
  have ho (i) : rotate (q i) t*(rotate (q i) t)ᵀ=1 := by
    rw [←hF i]
    exact Matrix.mul_eq_one_comm.mp (F i).orthogonal
  rw [turn_mul]
  simp only [ho,turn_unit]

private theorem line_derivative {x : X n} (ha : AnalyticAt ℝ f x) (u : X n) :
    HasDerivAt (fun t : ℝ => f (x+t • u)) (fderiv ℝ f x u) 0 := by
  have hd := ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  rw [one_smul] at hd
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)

/-- A local loss of sensitivity propagates around a spin orbit. -/
theorem silent_turn (hf : Invariant f) (ha : AnalyticAt ℝ f p) (hv : v ∈ silent f p)
    (q : Site n → Move) : turn (fun i => rotate (q i) 1) v ∈ silent f p := by
  change ∀ᶠ y in 𝓝 p, fderiv ℝ f y v=0 at hv
  change ∀ᶠ y in 𝓝 p, _
  let R (t : ℝ) (i) := rotate (q i) t
  let B (t : ℝ) (i) := (rotate (q i) t)ᵀ
  have hh := ha.eventually_analyticAt.and hv
  filter_upwards [eventually_eventually_nhds.mpr hh] with y hy
  let L := fderiv ℝ f y
  have hu (t : ℝ) : AnalyticAt ℝ (fun r => turn (R r) v) t :=
    analytic_turn v t (fun i a b => analytic_rotate (q i) a b t)
  have hh' : AnalyticOnNhd ℝ (fun r => L (turn (R r) v)) Set.univ :=
    fun t _ => (L.analyticAt _).comp (hu t)
  have hx : Tendsto (fun t => turn (B t) y) (𝓝 0) (𝓝 y) := by
    have h := (analytic_turn (R:=B) y 0
      (fun i a b => analytic_rotate (q i) b a 0)).continuousAt.tendsto
    simpa only [B,rotate_zero,Matrix.transpose_one,turn_unit] using h
  have he : (fun r => L (turn (R r) v)) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [hx.eventually hy] with r hr
    have h := line_derivative hy.self_of_nhds.1 (turn (R r) v)
    have h' := line_derivative hr.1 v
    have hfun : (fun z : ℝ => f (y+z • turn (R r) v))=(fun z : ℝ => f (turn (B r) y+z • v)) := by
      funext z
      have heq := (consistency hf q r (turn (B r) y+z • v)).1
      rw [turn_line,(consistency hf q r y).2] at heq
      exact heq
    rw [hfun] at h
    exact (h.unique h').trans hr.2
  exact congrFun (hh'.eq_of_eventuallyEq (fun _ _ => analyticAt_const) he) 1

#print axioms silent_turn
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SingleDirection

/-! ## A missing direction loses a whole one-site or bond support

Two half turns at a site distinguish all four Pauli symbols.
Project successively with these signs, then use a rotation with
every coefficient nonzero. -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SingleDirection
noncomputable section
open MeasureTheory Filter Topology
open PrescribedTimes PathMonodromy SpectralJets SpectralJets.IsospectralFrames
variable {k n : ℕ}

private def mark (b : Bool) : Option (Fin 3) → ℝ
  | none => 1
  | some q => if q=(if b then 1 else 0) then 1 else -1

private theorem different {u v : Option (Fin 3)} (h : u≠v) :
    ∃ b : Bool, mark b u≠mark b v := by
  cases u with
  | none =>
    cases v with
    | none => exact (h rfl).elim
    | some j => fin_cases j <;> first | (solve | exact ⟨false,by norm_num [mark]⟩)
                                      | exact ⟨true,by norm_num [mark]⟩
  | some i =>
    cases v with
    | none => fin_cases i <;> first | (solve | exact ⟨false,by norm_num [mark]⟩)
                                    | exact ⟨true,by norm_num [mark]⟩
    | some j =>
      fin_cases i <;> fin_cases j <;>
        first | (solve | exact (h rfl).elim)
              | (solve | exact ⟨false,by norm_num [mark]⟩)
              | exact ⟨true,by norm_num [mark]⟩

private def flip (i : Site n) (b : Bool) (j : Site n) :=
  if j=i then (if b then Move.flipY else Move.flipX) else Move.still

private theorem flip_entry (i j : Site n) (b : Bool) (a c : Fin 3) :
    rotate (flip i b j) 1 a c =
      if a=c then mark b (onsiteWord j a i) else 0 := by
  by_cases h : j=i
  · subst j
    cases b <;> fin_cases a <;> fin_cases c <;>
      norm_num [flip,rotate,coords,direction,rotation,weight,mark,onsiteWord]
  simp only [flip,if_neg h,onsiteWord,if_neg h.symm,mark]
  fin_cases a <;> fin_cases c <;>
    norm_num [rotate,coords,direction,rotation,weight]

private theorem sign_bond (e : Fin (n+1)) (a c : Fin 3) (i : Site n) (b : Bool) :
    mark b (onsiteWord e.castSucc a i)*mark b (onsiteWord e.succ c i)=
      mark b (couplingWord e (a,c) i) := by
  by_cases h : i=e.castSucc
  · subst i; simp [onsiteWord,couplingWord,e.castSucc_lt_succ.ne,mark]
  by_cases h' : i=e.succ
  · subst i; simp [onsiteWord,couplingWord,h,mark]
  simp [onsiteWord,couplingWord,h,h',mark]

private theorem signed (i : Site n) (b : Bool) (v : X n) (p : PathLabel n) :
    turn (fun j => rotate (flip i b j) 1) v (idx p)=mark b (pathWord p i)*v (idx p) := by
  rw [turn_idx]
  rcases p with ⟨j,a⟩|⟨e,a,c⟩
  · simp [row,flip_entry,ite_mul,site,pathWord]
  simp [row,flip_entry,ite_mul,mul_ite,sign_bond,bond,pathWord]

variable {f : X n → ℝ} {x v : X n}

private theorem isolate_aux (hf : Invariant f) (ha : AnalyticAt ℝ f x)
    (hv : v ∈ silent f x) {p : PathLabel n} (hp : v (idx p)≠0) (s : Finset (PathLabel n)) :
    ∃ w ∈ silent f x, w (idx p)≠0 ∧ ∀ q ∈ s, q ≠ p → w (idx q)=0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v,hv,hp,by simp⟩
  | @insert q s _ ih =>
    obtain ⟨w,hw,hw',hs⟩ := ih
    by_cases h : q=p
    · refine ⟨w,hw,hw',fun r hr hne => hs _ ?_ hne⟩
      exact (mem_insert.mp hr).resolve_left (fun e => hne (e.trans h))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (pathWord_injective.ne h.symm)
    obtain ⟨b,hb⟩ := different hi
    let c := mark b (pathWord q i)
    let z := turn (fun j => rotate (flip i b j) 1) w - c • w
    have hz : z ∈ silent f x :=
      (silent f x).sub_mem (silent_turn hf ha hw (flip i b)) ((silent f x).smul_mem c hw)
    have val (r : PathLabel n) : z (idx r)=(mark b (pathWord r i)-c)*w (idx r) := by
      simp only [z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,signed,sub_mul]
    refine ⟨z,hz,by rw [val]; exact mul_ne_zero (sub_ne_zero.mpr hb) hw',?_⟩
    intro r hr hne
    rw [val]
    rcases mem_insert.mp hr with rfl|h'
    · rw [show mark b (pathWord r i)=c from rfl,sub_self,zero_mul]
    rw [hs r h' hne,mul_zero]

def unit (p : PathLabel n) : X n := Pi.single (idx p) 1

theorem isolate (hf : Invariant f) (ha : AnalyticAt ℝ f x)
    (hv : v ∈ silent f x) {p : PathLabel n} (hp : v (idx p)≠0) : unit p ∈ silent f x := by
  obtain ⟨w,hw,hw',hs⟩ := isolate_aux hf ha hv hp univ
  have hu : unit p = (w (idx p))⁻¹ • w := by
    funext j
    obtain ⟨q,rfl⟩ := (pathCoeffEquiv n).symm.surjective j
    change unit p (idx q)=((w (idx p))⁻¹ • w) (idx q)
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases h : q=p
    · subst q; rw [unit,Pi.single_eq_same,inv_mul_cancel₀ hw']
    have he : idx q≠idx p := (pathCoeffEquiv n).symm.injective.ne h
    rw [unit,Pi.single_eq_of_ne he,hs q (mem_univ q) h,mul_zero]
  rw [hu]
  exact (silent f x).smul_mem _ hw

private theorem full_entry (a b : Fin 3) : rotate Move.mix 1 a b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [rotate,coords,direction,rotation,weight]

private theorem single (p q : PathLabel n) : unit p (idx q) = if q=p then 1 else 0 := by
  simp only [unit,Pi.single_apply,idx,(pathCoeffEquiv n).symm.injective.eq_iff]

private theorem all_site (hf : Invariant f) (ha : AnalyticAt ℝ f x)
    {i : Site n} {a : Fin 3} (hv : unit (site i a) ∈ silent f x) (c : Fin 3) :
    unit (site i c) ∈ silent f x := by
  apply isolate hf ha (silent_turn hf ha hv (fun _ => Move.mix))
  rw [turn_idx]
  simpa [row,site,single,mul_ite] using full_entry c a

private theorem all_bond (hf : Invariant f) (ha : AnalyticAt ℝ f x)
    {e : Fin (n+1)} {a b : Fin 3} (hv : unit (bond e a b) ∈ silent f x) (c d : Fin 3) :
    unit (bond e c d) ∈ silent f x := by
  apply isolate hf ha (silent_turn hf ha hv (fun _ => Move.mix))
  rw [turn_idx]
  simpa [row,bond,single,mul_ite,ite_and] using mul_ne_zero (full_entry c a) (full_entry d b)

/-- If a measurement is invisible to a germ, two independent
energy probes on one active support are invisible to the same germ. -/
theorem two_silent {x v : X (k+1)} {f : X (k+1) → ℝ}
    (hf : Invariant f) (ha : AnalyticAt ℝ f x) (hv : v ∈ silent f x) (hn : v≠0) :
    ∃ a b : PathLabel (k+1), Detectable a b ∧ unit a ∈ silent f x ∧ unit b ∈ silent f x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨p,rfl⟩ := (pathCoeffEquiv _).symm.surjective i
  have ht := isolate hf ha hv (p:=p) hi
  rcases p with ⟨i,a⟩|⟨e,a,b⟩
  · exact ⟨_,_,site_pair i,all_site hf ha ht 0,all_site hf ha ht 2⟩
  exact ⟨_,_,bond_pair e,all_bond hf ha ht 0 0,all_bond hf ha ht 2 2⟩

#print axioms two_silent
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SingleDirection
