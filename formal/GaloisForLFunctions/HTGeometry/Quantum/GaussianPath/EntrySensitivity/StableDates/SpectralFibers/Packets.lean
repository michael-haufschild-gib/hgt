import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Charts
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicTimes.CoefficientField
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Detuning.PhaseClock
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.SeparatingEnds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.FirstContact

/-! # Integer charges in an equation for a circuit contact

Each pair of phase monomials gives a balanced integral row.
The field of constants on a plane can include its offset,
directions and all coefficients of the retained readings. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
noncomputable section
open Set MeasureTheory Filter Topology
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
variable {n r : ℕ}
open AlgebraicTimes AlgebraicCurves.ExcursionResonances PathMonodromy ExactContacts
variable {k : ℕ}

abbrev Plane (k r : ℕ) := Fields (r+1) →L[ℝ] Couplings k
abbrev ListOf (k r : ℕ) := Fin r → Levels k → ℝ
abbrev observe (c : ListOf k r) := readings (chainPauliFin_isHermitian (k+3)) c

theorem analytic_observe (c : ListOf k r) {p : Couplings k}
    (hs : p ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3))) :
    AnalyticAt ℝ (observe c) p := by
  apply AnalyticAt.pi
  intro i
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    (analyticAt_sortedEnsembleSpectrum _ hs j).mul analyticAt_const

private theorem polynomial_mem {F : Type} [Field F] [Algebra F ℂ]
    (K : IntermediateField F ℂ) (x : Fields n) (hx : ∀ i, (x i:ℂ) ∈ K)
    (p : Parameters n) : ((parameterEval x p:ℝ):ℂ) ∈ K := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    simp only [parameterEval,MvPolynomial.eval₂Hom_C,Rat.coe_castHom,Complex.ofReal_ratCast]
    exact SubfieldClass.ratCast_mem K _
  | add p q hp hq =>
    rw [map_add,Complex.ofReal_add]
    exact K.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,Complex.ofReal_mul]
    exact K.mul_mem hp (by simpa only [parameterEval,MvPolynomial.eval₂Hom_X'] using hx i)

private theorem energy_mem {F : Type} [Field F] [Algebra F ℂ] {p : Couplings k}
    (hi : Complex.I ∈ algebraicClosure F ℂ)
    (hx : ∀ i, (p i:ℂ) ∈ algebraicClosure F ℂ) (j : Levels k) :
    (sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3)) p j:ℂ) ∈ algebraicClosure F ℂ := by
  apply mem_algebraicClosure_iff.mpr
  exact algebraic_matrix_root _ (fun i l => mem_algebraicClosure_iff.mp
    (pauli_entries_mem _ hi _ p hx i l))
    (matrixCharpolyRelation_sortedEnsembleSpectrum (chainPauliFin_isHermitian _) p j)

private def constants (p : Couplings k) (B : Plane k r) (c : ListOf k r) : Set ℂ :=
  insert Complex.I ((range fun i => (p i:ℂ)) ∪
    (range fun ij : Fin (r+1) × Fin (Fintype.card (ChainLabel (k+3))) =>
      (B (Pi.single ij.1 1) ij.2:ℂ)) ∪
    (range fun ij : Fin r × Levels k => (c ij.1 ij.2:ℂ)))

private theorem plane_mem (p : Couplings k) (B : Plane k r) (c : ListOf k r)
    {F : Type} [Field F] [Algebra F ℂ] (K : IntermediateField F ℂ)
    (hc : ∀ z ∈ constants p B c, z ∈ K) (v : Fields (r+1))
    (hv : ∀ i, (v i:ℂ) ∈ K) (i) : ((p+B v) i:ℂ) ∈ K := by
  have he : v = ∑ j, v j • (Pi.single j 1 : Fields (r+1)) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum,Pi.add_apply,Finset.sum_apply,Complex.ofReal_add,Complex.ofReal_sum]
  apply K.add_mem (hc _ (Or.inr (Or.inl (Or.inl ⟨i,rfl⟩))))
  apply K.sum_mem
  intro j _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  exact K.mul_mem (hv j) (hc _ (Or.inr (Or.inl (Or.inr ⟨(j,i),rfl⟩))))

theorem algebraic_plane (p : Couplings k) (B : Plane k r) (c : ListOf k r) :
    ∃ F : Subfield ℂ, Countable F ∧
      (∀ m : Levels k → ℤ, AlgebraicOn F p B (rowValue m)) ∧
      (∀ i, AlgebraicOn F p B (fun x => observe c x i)) ∧
      (∀ q, AlgebraicOn F p B (fun x => parameterEval x q)) := by
  let F := Subfield.closure (constants p B c)
  have hc : Countable F := GaloisForLFunctions.countable_subfield_closure
    ((((countable_range _).union (countable_range _)).union (countable_range _)).insert _)
  let K (v : Fields (r+1)) := algebraicClosure (sampledField F v) ℂ
  have hF (v) (z) (hz : z ∈ constants p B c) : z ∈ K v := (K v).algebraMap_mem
    ⟨_,(sampledField F v).algebraMap_mem (⟨z,Subfield.subset_closure hz⟩ : F)⟩
  have hx (v : Fields (r+1)) := plane_mem p B c (K v) (hF v) v
    (fun i => (K v).algebraMap_mem ⟨_,IntermediateField.subset_adjoin F _ (mem_range_self i)⟩)
  have hE (v : Fields (r+1)) := energy_mem (k:=k) (p:=p+B v)
    (hF v Complex.I (Or.inl rfl)) (hx v)
  refine ⟨F,hc,?_,?_,fun q v => mem_algebraicClosure_iff.mp (polynomial_mem (K v) _ (hx v) q)⟩
  · intro m v
    apply mem_algebraicClosure_iff.mp
    simp only [rowValue,AlgebraicCurves.ExcursionResonances.reading,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
    exact (K v).sum_mem fun j _ => (K v).mul_mem ((K v).intCast_mem _) (hE v j)
  · intro i v
    apply mem_algebraicClosure_iff.mp
    simp only [observe,readings,Complex.ofReal_sum,Complex.ofReal_mul]
    exact (K v).sum_mem fun j _ => (K v).mul_mem (hE v j)
      (hF v _ (Or.inr (Or.inr ⟨(i,j),rfl⟩)))

/-- Every integral direction gives the missing coordinate. -/
def Detects (B : Plane k r) (p : Couplings k) (c : ListOf k r) :=
  ∀ m : Levels k → ℤ, m ≠ 0 → (∑ j, m j)=0 →
    Regular B (pack (rowValue m) (observe c)) p

abbrev Other (l : Levels k) := {i : Levels k // i ≠ l}
abbrev Term (l : Levels k) := Other l →₀ ℕ

def charge (l : Levels k) (m : Term l) := extendRow l (fun i => (m i:ℤ))

theorem charge_injective (l : Levels k) : Function.Injective (charge l) := by
  intro a b h
  ext i
  have e := congrFun h i.val
  rw [charge,charge,extendRow_off,extendRow_off] at e
  exact_mod_cast e

theorem row_diff (m q : Levels k → ℤ) :
    (fun x => rowValue m x-rowValue q x) = rowValue (m-q) := by
  funext x
  simp only [rowValue,AlgebraicCurves.ExcursionResonances.reading,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

private theorem some_charge (k : ℕ) :
    ∃ m : Levels k → ℤ, m ≠ 0 ∧ (∑ j, m j)=0 := by
  have hD : 1<2^(k+3) := Nat.one_lt_pow (by omega) (by norm_num)
  let a : Levels k := ⟨0,by omega⟩
  let b : Levels k := ⟨1,hD⟩
  have hab : b ≠ a := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  refine ⟨extendRow a (fun _ => 1),extendRow_ne _ _ ?_,extendRow_sum _ _⟩
  exact fun h => one_ne_zero (congrFun h ⟨b,hab⟩)

abbrev Test (l : Levels k) := MvPolynomial (Other l) (Parameters (Fintype.card (ChainLabel (k+3))))

def amp {l : Levels k} (q : Test l) (i : ↥q.support) (x : Couplings k) :=
  parameterEval x (q.coeff i.val)

def rate {l : Levels k} (q : Test l) (i : ↥q.support) := rowValue (charge l i.val)

theorem detect_packet {p : Couplings k} {B : Plane k r} {c : ListOf k r}
    (hs : p ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3))) (hd : Detects B p c)
    {f : Couplings k → ℝ} (hf : AnalyticAt ℝ f p) (hf₀ : f p ≠ 0)
    {l : Levels k} {q : Test l} (hn : ∃ i, amp q i p ≠ 0)
    (hc : ∀ᶠ x in 𝓝 p, Contact (amp q) (rate q) f x) :
    ∃ᶠ x in 𝓝 p, Regular B (pack f (observe c)) x := by
  obtain ⟨m,hm,hm'⟩ := some_charge k
  obtain ⟨F,hF,hrow,hobs,hpoly⟩ := algebraic_plane p B c
  letI : Countable F := hF
  refine nonsingular_near F (row_analytic m hs) (analytic_observe c hs) hf hf₀
    (hd m hm hm') hc (fun _ => analytic_parameterEval _ _) (fun _ => row_analytic _ hs)
    hn ?_ ?_ (fun _ => hpoly _) (fun _ => hrow _)
  · intro i j hij
    unfold rate
    rw [row_diff]
    apply hd
    · exact sub_ne_zero.mpr ((charge_injective l).ne (Subtype.val_injective.ne hij))
    · rw [Finset.sum_sub_distrib]
      simp only [charge,extendRow_sum,sub_self]
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [pack,Fin.cons_zero] using hrow m
    | succ i => simpa only [pack,Fin.cons_succ] using hobs i

#print axioms detect_packet
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers

/-! ## Density of an absolute contact under energy measurements

Any analytic date supporting an algebraic relation among the relative
phases has full joint density with the retained readings wherever no
balanced integer charge is stationary on the fiber. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
noncomputable section
open Set MeasureTheory Filter Topology
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
variable {n r : ℕ}
open AlgebraicTimes AlgebraicCurves.ExcursionResonances PathMonodromy ExactContacts
variable {k : ℕ}
open SpectralJets.IsospectralFrames
open private phase_expansion from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicTimes.PolynomialPhases

def phases (l : Levels k) (x : Couplings k) (t : ℝ) (i : Other l) :=
  energyPhase (levels (k+3) x i.val-levels (k+3) x l) t

def Equation (x : Couplings k) (t : ℝ) :=
  ∃ l, ¬AlgebraicIndependent (complexParameterField x) (phases (k:=k) l x t)

private theorem contact_iff {l : Levels k} (q : Test l) (f : Couplings k → ℝ)
    (x : Couplings k) :
    Contact (amp q) (rate q) f x ↔
      q.eval₂ (complexParameterEval x) (phases l x (f x))=0 := by
  let h (i : Other l) := levels (k+3) x i.val-levels (k+3) x l
  have he (d : ↥q.support) : rate q d x=monomialFrequency h d.val := by
    rw [rate,rowValue,charge,extendRow_value,monomialFrequency]
    simp only [h,levels,Int.cast_natCast]
  unfold Contact
  change _ ↔ q.eval₂ _ (fun i => energyPhase (h i) (f x))=0
  rw [phase_expansion]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [he,show -Complex.I*(f x:ℂ)*(monomialFrequency h i.val:ℂ) =
      -Complex.I*(monomialFrequency h i.val:ℂ)*(f x:ℂ) by ring]
  rfl

private theorem ae_packet (f : Couplings k → ℝ) (l : Levels k) (q : Test l) :
    ∀ᵐ x ∂volume, x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)) →
      AnalyticAt ℝ f x → Contact (amp q) (rate q) f x →
        ∀ᶠ y in 𝓝 x, Contact (amp q) (rate q) f y := by
  let G (x : Couplings k) := ∑ i, (amp q i x:ℂ)*
    Complex.exp ((-Complex.I*(f x:ℂ))*(rate q i x:ℂ))
  filter_upwards [complex_germ G] with x hx hs hf
  apply hx
  apply Finset.analyticAt_fun_sum
  intro i _
  have ha : AnalyticAt ℝ (amp q i) x := analytic_parameterEval _ x
  have hb : AnalyticAt ℝ (rate q i) x := row_analytic _ hs
  exact ((Complex.ofRealCLM.analyticAt _).comp ha).mul
    (((analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp hf)).mul
      ((Complex.ofRealCLM.analyticAt _).comp hb)).cexp)

theorem ae_full_rank (B : Plane k r) (c : ListOf k r) (f : Couplings k → ℝ) :
    ∀ᵐ x ∂volume, x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)) →
      Detects B x c → AnalyticAt ℝ f x → f x ≠ 0 → Equation x (f x) →
        Regular B (pack f (observe c)) x := by
  letI : Countable (Parameters (Fintype.card (ChainLabel (k+3)))) :=
    AddMonoidAlgebra.coeff_injective.countable
  letI (l : Levels k) : Countable (Test l) := AddMonoidAlgebra.coeff_injective.countable
  have ha := ae_all_iff.mpr fun l : Levels k => ae_all_iff.mpr (ae_packet f l)
  filter_upwards [ha,ae_regular_or_absent B (pack f (observe c))] with x hh hr hs hd hf hf₀ h
  obtain ⟨l,hl⟩ := h
  obtain ⟨q,⟨i,hi,hne⟩,hz⟩ : ∃ q : Test l,
      (∃ i ∈ q.support, complexParameterEval x (q.coeff i) ≠ 0) ∧
      q.eval₂ (complexParameterEval x) (phases l x (f x))=0 := by
    by_contra! hn
    exact hl (independent_of_parameter_polynomials _ _ hn)
  have hn : ∃ i, amp q i x ≠ 0 := by
    refine ⟨⟨i,hi⟩,?_⟩
    exact fun h' => hne ((congrArg Complex.ofReal h').trans Complex.ofReal_zero)
  have hc := hh l q hs hf ((contact_iff q f x).mpr hz)
  by_contra hreg
  exact detect_packet hs hd hf hf₀ hn hc (hr (analytic_pack hf (analytic_observe c hs)) hreg)

def Passed (B : Plane k r) (c : ListOf k r)
    (N : Set (Couplings k × Fields (r+1))) (x : Couplings k) (t : ℝ) :=
  ∀ᵐ v : Fields (r+1) ∂volume, (x+B v,Fin.cons t (observe c x)) ∉ N

theorem ae_passed (B : Plane k r) (c : ListOf k r) (f : Couplings k → ℝ)
    {N : Set (Couplings k × Fields (r+1))} (hN : volume N=0) :
    ∀ᵐ x ∂volume, x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)) →
      Detects B x c → AnalyticAt ℝ f x → f x ≠ 0 → Equation x (f x) →
        Passed B c N x (f x) := by
  filter_upwards [ae_full_rank B c f,ae_regular_test B (pack f (observe c)) hN]
    with x hx h hs hd hf hv he
  exact h (analytic_pack hf (analytic_observe c hs)) (hx hs hd hf hv he)

open PrescribedTimes PrecisionReturns PhaseBoundary.FiniteCertificates
open scoped Matrix.Norms.L2Operator

theorem contact_equations :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let x := sample k ω
      Equation x (initial (k+1) x) ∧
        ∀ s ≤ nearHilbertContinuousCircuitBudget (k+3), Equation x (absolute (k+1) s x) := by
  filter_upwards [gaussian_first_contact_phase_rank,
    gaussian_path_all_prefixes_maximally_projective] with ω hw hs
  filter_upwards [hw] with k hk
  let x := sample k ω
  let G := pathPauliDisorderShell ω (k+1)
  let H : selfAdjoint (Register (k+3)) := ⟨pathHamiltonian G,isSelfAdjoint_pathHamiltonian G⟩
  let P := nearHilbertContinuousCircuitBudget (k+3)
  obtain ⟨σ,hσ,he,hpre,hρ,hτ⟩ := hk
  have hn : numberedGenerator (k+1) x=pathHamiltonian G := numberedGenerator_shell _
  have heq : initial (k+1) x=σ := by
    refine crossingOrigin_eq_of_first hσ.le ?_ ?_
    · rw [pathGateDistance,hn]
      exact he
    intro t ht
    rw [pathGateDistance,hn]
    exact hpre t ht
  have hH : prefixGenerator (k+1) x=H := Subtype.ext hn
  obtain ⟨e,hev⟩ := SpectralJets.physical_sorted_order k ω (hs k).injective
  let E := H.2.isHermitian.eigenvalues
  change ∀ j, E j=levels (k+3) x (e j) at hev
  have transfer (t : ℝ) (b : Fin (k+3) → Bool) (hb :
      ¬AlgebraicIndependent (sampledField ℚ x)
        (fun j : {i // i≠b} => anchorPhase E j.val t/anchorPhase E b t)) : Equation x t := by
    refine ⟨e b,fun hi => hb ?_⟩
    let f (j : {i // i≠b}) : Other (k:=k) (e b) := ⟨e j.val,e.injective.ne j.property⟩
    have hin : Function.Injective f := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
    convert hi.comp f hin using 1
    funext i
    change anchorPhase E i.val t/anchorPhase E b t = phases (e b) x t (f i)
    rw [anchorPhase,anchorPhase,←Complex.exp_sub,phases,energyPhase,hev,hev]
    simp only [f,Complex.ofReal_sub]
    congr 1
    ring
  change Equation x (initial (k+1) x) ∧ ∀ s ≤ P, Equation x (absolute (k+1) s x)
  constructor
  · rw [heq]
    obtain ⟨b,_,hb⟩ := hρ
    exact transfer σ b hb
  intro s hsp
  obtain ⟨b,_,hb⟩ := hτ s hsp
  rw [absolute,visit,hH,heq]
  exact transfer _ b hb

#print axioms ae_full_rank
#print axioms contact_equations
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
