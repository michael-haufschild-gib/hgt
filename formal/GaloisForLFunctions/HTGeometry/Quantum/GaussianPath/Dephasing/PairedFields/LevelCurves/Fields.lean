import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.LevelCurves.Rays
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.OrderedResponse.Frame
import GaloisForLFunctions.HTGeometry.SortedEigenbranchAnalytic
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.LevelCurves.Derivative
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.OrderedResponse.Physical
import GaloisForLFunctions.HTGeometry.FiniteQubitPauliBasisLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.UniformResponse.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.CenteredProbability

/-! # Ordered branches of a Hermitian pencil

Reindex once to use the analytic root theorem. The projection
at a rank can then be read in the original physical basis. -/

namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal
variable {I : Type} [Fintype I] [DecidableEq I]
variable {H : ℝ → SA I} {a b : ℝ → ℝ} {t : ℝ}
open OrderedResponse

private def numbered (A : SA I) :=
  Matrix.reindex (Fintype.equivFin I) (Fintype.equivFin I) A.val

private theorem hermitian (A : SA I) : (numbered A).IsHermitian :=
  A.2.isHermitian.reindex _

private theorem sorted (A : SA I) :
    sortedTuple (hermitian A).eigenvalues = ranked (E A) :=
  sortedTuple_eigenvalues_reindex (Fintype.equivFin I) A.2.isHermitian

theorem continuous_ranks {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {A : X → SA I} (hc : Continuous fun x => (A x).val) :
    Continuous (fun x => ranked (E (A x))) := by
  let e := Fintype.equivFin I
  have hg : Continuous (fun x => numbered (A x)) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp hc)
  simp_rw [←sorted]
  exact continuous_sortedTuple_eigenvalues hg _

private def column (x : ℝ) (i : Fin 2) : ℝ := if i=0 then 1 else x

private def directions (A B : SA I) (i : Fin 2) := if i=0 then numbered A else numbered B

private theorem hermitian_directions (A B : SA I) (i : Fin 2) :
    (directions A B i).IsHermitian := by
  unfold directions
  split <;> exact hermitian _

private theorem compare (A B : SA I) (he : ∀ u, (H u).val = A.val + (u:ℂ) • B.val) (u : ℝ) :
    spectralEnsembleMatrix (directions A B) (column u) = numbered (H u) := by
  simp only [spectralEnsembleMatrix,Fin.sum_univ_two,directions,column,if_true,
    one_ne_zero,if_false,Complex.ofReal_one,one_smul]
  unfold numbered
  rw [he]
  rfl

omit [DecidableEq I] in
private theorem same {M N : Mat (Place I)} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (h : M=N) : hM.eigenvalues=hN.eigenvalues := by
  subst N
  rfl

theorem rank_root (A B : SA I) (he : ∀ u, (H u).val = A.val + (u:ℂ) • B.val)
    (hs : Function.Injective (E (H t))) (i : Place I) :
    Root H (fun u => ranked (E (H u)) i) t := by
  refine ⟨?_,fun u => ⟨numbering (E (H u)) i,rfl⟩,hs⟩
  have hcol : AnalyticAt ℝ column t := by
    apply AnalyticAt.pi
    intro j
    by_cases h : j=0
    · simp only [column,if_pos h]; exact analyticAt_const
    simp only [column,if_neg h]
    exact analyticAt_id
  have hq : Function.Injective
      (isHermitian_spectralEnsembleMatrix (hermitian_directions A B) (column t)).eigenvalues := by
    rw [same _ (hermitian (H t)) (compare A B he t)]
    exact (injective_eigenvalues_reindex_iff (Fintype.equivFin I) (H t).2.isHermitian).mpr hs
  have hh := (analyticAt_sortedEnsembleSpectrum (hermitian_directions A B) hq i).comp hcol
  have hr (u) : sortedEnsembleSpectrum (hermitian_directions A B) (column u) = ranked (E (H u)) := by
    rw [←sorted]
    unfold sortedEnsembleSpectrum
    rw [same _ (hermitian (H u)) (compare A B he u)]
  exact hh.congr (Eventually.of_forall fun u => congrFun (hr u) i)
end

/-! ## Moving one physical coupling

Ranks, signed projector tests and the simple locus are observable
without choosing phases of eigenvectors. On every field line they
give the height and slope data of the pencil. -/

noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator
open OrderedResponse Repulsion
variable {n : ℕ}
open UniformResponse (along)

def axisAt (j : PathLabel n) (x : Coeff n) (t : ℝ) : Coeff n :=
  fun i => if i=j then t else x i

def vary (j : PathLabel n) (x : Coeff n) (t : ℝ) := along x j t
def term (j : PathLabel n) : SA (Index n) :=
  ⟨finitePauliMatrix (pathWord j),(finitePauliMatrix_isHermitian _).isSelfAdjoint⟩

def field (j : PathLabel n) (x : Coeff n) (t : ℝ) := generator (axisAt j x t)
def branch (j : PathLabel n) (x : Coeff n) (i : Rank n) (t : ℝ) := level (axisAt j x t) i
def pick (x : Coeff n) := numbering (energies x)
def regular (n : ℕ) := {x : Coeff n | Function.Injective (energies x)}

theorem axis_continuous (j : PathLabel n) (x : Coeff n) : Continuous (axisAt j x) := by
  apply continuous_pi
  intro i
  by_cases hi : i=j <;> simp only [axisAt,hi,↓reduceIte] <;> fun_prop

theorem axis_self (j : PathLabel n) (x : Coeff n) : axisAt j x (x j)=x := by
  funext i
  by_cases hi : i=j <;> simp [axisAt,hi]

theorem vary_measurable (j : PathLabel n) (t : ℝ) : Measurable fun x => vary j x t :=
  (continuous_pi fun i => (continuous_apply i).add continuous_const).measurable

theorem vary_eq (j : PathLabel n) (x : Coeff n) (t u : ℝ) :
    vary j (axisAt j x t) u = axisAt j x (t+u) := by
  funext i
  by_cases hi : i=j <;> simp [vary,along,axisAt,hi]

theorem linear (j : PathLabel n) (x : Coeff n) (t : ℝ) :
    (field j x t).val = (field j x 0).val + (t:ℂ) • (term j).val := by
  simp only [field,generator,pathHamiltonian_eq_sum]
  rw [←add_sum_erase _ _ (mem_univ j),←add_sum_erase _ _ (mem_univ j)]
  have he : (∑ i ∈ univ.erase j, ((axisAt j x t i):ℂ) • finitePauliMatrix (pathWord i)) =
      ∑ i ∈ univ.erase j, ((axisAt j x 0 i):ℂ) • finitePauliMatrix (pathWord i) :=
    sum_congr rfl fun i hi => by simp only [axisAt,if_neg (mem_erase.mp hi).1]
  simp only [he,term,show axisAt j x t j=t by simp [axisAt],
    show axisAt j x 0 j=0 by simp [axisAt],Complex.ofReal_zero,zero_smul,zero_add,add_comm]

theorem field_pencil (j : PathLabel n) (x : Coeff n) :
    Pencil (fun t => (field j x t).val) := ⟨_,_,linear j x⟩

theorem field_deriv (j : PathLabel n) (x : Coeff n) (t : ℝ) (i k : Index n) :
    HasDerivAt (fun u => (field j x u).val i k) ((term j).val i k) t := by
  have he (u) : (field j x u).val i k =
      (field j x 0).val i k+(u:ℂ)*(term j).val i k := by
    rw [linear j x u,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have hd := (((hasDerivAt_id' t).ofReal_comp.mul_const ((term j).val i k)).const_add
    ((field j x 0).val i k))
  simp only [Complex.ofReal_one,one_mul] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall he)

theorem branch_root (j : PathLabel n) (x : Coeff n) (i : Rank n) (t : ℝ)
    (h : axisAt j x t ∈ regular n) : Root (field j x) (branch j x i) t :=
  rank_root (field j x 0) (term j) (linear j x) h i

theorem branch_injective (j : PathLabel n) (x : Coeff n) (t : ℝ)
    (h : axisAt j x t ∈ regular n) : Function.Injective fun i => branch j x i t :=
  fun _ _ he => (pick (axisAt j x t)).injective
    ((show Function.Injective (energies (axisAt j x t)) from h) he)

theorem field_continuous (n : ℕ) : Continuous (fun x : Coeff n => (generator x).val) := by
  simp only [generator,pathHamiltonian_eq_sum]
  fun_prop

theorem regular_set (n : ℕ) : MeasurableSet (regular n) := by
  have h := isClosed_repeatedSpectrum (field_continuous n) (fun x => (generator x).2.isHermitian)
  simpa only [regular,energies,Set.compl_setOf,not_not] using h.measurableSet.compl

theorem level_continuous (n : ℕ) : Continuous (level (n:=n)) :=
  continuous_ranks (A:=generator) (field_continuous n)

def read (S : Finset ℕ) (i : Rank n) (x : Coeff n) :=
  test S (line (generator x) (level x i))

theorem read_measurable (S : Finset ℕ) (i : Rank n) : Measurable (read S i) := by
  let M x := (shift (generator x).val (level x i)).adjugate
  have hm : Continuous M := by
    change Continuous (fun x : Coeff n => (shift (generator x).val (level x i)).adjugate)
    apply Continuous.matrix_adjugate
    apply Continuous.sub _ (field_continuous n)
    apply continuous_pi
    intro p
    apply continuous_pi
    intro q
    change Continuous fun x : Coeff n =>
      Matrix.diagonal (fun _ : Index n => (level x i:ℂ)) p q
    simp only [Matrix.diagonal_apply]
    by_cases hp : p=q
    · simp only [if_pos hp]
      exact Complex.continuous_ofReal.comp ((continuous_apply i).comp (level_continuous n))
    simp only [if_neg hp]
    exact continuous_const
  have he (p q) : Measurable fun x => line (generator x) (level x i) p q := by
    simp only [line,Matrix.smul_apply,smul_eq_mul]
    exact hm.matrix_trace.measurable.inv.mul
      (((continuous_apply q).comp ((continuous_apply p).comp hm)).measurable)
  unfold read test readSign
  apply Finset.measurable_fun_sum
  intro l _
  apply Measurable.const_mul
  by_cases hl : l.2.2 = true
  · simp only [entries,if_pos hl]
    exact Complex.continuous_re.measurable.comp (he _ _)
  simp only [entries,if_neg hl]
  exact Complex.continuous_im.measurable.comp (he _ _)
end

/-! ## Gaussian slicing for variation costs

A fresh sample at one site has density bounded by one. Thus the
mean of a nonnegative cost is bounded by its largest line integral. -/

noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator
open OrderedResponse Repulsion
variable {n : ℕ}
open ProbabilityTheory SpectralEdge
open private resample resample_law from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Linear
open private pack pack_law from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.CenteredProbability
open private normal_le from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.UniformResponse.Physical

theorem line_mean (j : PathLabel n) {f : Coeff n → ℝ} (hm : Measurable f) {c : ℝ≥0∞}
    (hb : ∀ x, (∫⁻ t, ENNReal.ofReal (f (axisAt j x t))) ≤ c) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂fieldLaw n) ≤ c := by
  let r := resample j ∘ pack
  have h : MeasurePreserving r ((fieldLaw n).prod (fieldLaw n)) (fieldLaw n) :=
    (resample_law j).comp (pack_law n)
  have hn : Measurable (fun a => ENNReal.ofReal (f (r a))) :=
    (hm.comp h.measurable).ennreal_ofReal
  rw [←h.lintegral_comp hm.ennreal_ofReal,lintegral_prod _ hn.aemeasurable]
  have hc : (∫⁻ _ : Coeff n, c ∂fieldLaw n) = c := by simp
  refine le_trans (lintegral_mono fun x => ?_) hc.le
  let g t := ENNReal.ofReal (f (axisAt j x t))
  have he (y : Coeff n) : r (x,y) = axisAt j x (y j) := by
    funext i
    by_cases hi : i=j <;> simp [r,resample,pack,axisAt,hi]
  simp_rw [he]
  have hg : Measurable g := (hm.comp (axis_continuous j x).measurable).ennreal_ofReal
  have hev := measurePreserving_eval (fun _ : PathLabel n => gaussianReal 0 1) j
  apply (hev.lintegral_comp hg).le.trans
  exact (lintegral_mono' (show gaussianReal 0 1 ≤ volume from normal_le)
    (le_refl g)).trans (hb x)

theorem sum_mean {I : Type} (S : Finset I) {f : I → Coeff n → ℝ}
    (hm : ∀ i, Measurable (f i)) (hn : ∀ i x, 0 ≤ f i x) {c : ℝ≥0∞}
    (hb : ∀ i, (∫⁻ x, ENNReal.ofReal (f i x) ∂fieldLaw n) ≤ c) :
    (∫⁻ x, ENNReal.ofReal (∑ i ∈ S, f i x) ∂fieldLaw n) ≤ S.card*c := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i _)]
  rw [lintegral_finsetSum _ (fun i _ => (hm i).ennreal_ofReal)]
  apply (sum_le_sum (fun i _ => hb i)).trans_eq
  rw [sum_const,nsmul_eq_mul]

theorem markov {f : Coeff n → ℝ} (hm : Measurable f) {c r : ℝ} (hc : 0 < c)
    (hr : 0 < r) (h : (∫⁻ x, ENNReal.ofReal (f x) ∂fieldLaw n) ≤ ENNReal.ofReal c) :
    fieldLaw n {x | c*r ≤ f x} ≤ ENNReal.ofReal (1/r) := by
  have ht := mul_pos hc hr
  rw [show 1/r=c/(c*r) by field_simp,ENNReal.ofReal_div_of_pos ht]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  apply le_trans _ ((mul_meas_ge_le_lintegral (μ:=fieldLaw n)
    hm.ennreal_ofReal (ENNReal.ofReal (c*r))).trans h)
  exact mul_le_mul_of_nonneg_left (measure_mono fun _ hx => ENNReal.ofReal_le_ofReal hx) bot_le
end

#print axioms rank_root
#print axioms field_pencil
#print axioms branch_root
#print axioms read_measurable
#print axioms line_mean
#print axioms sum_mean
#print axioms markov
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
