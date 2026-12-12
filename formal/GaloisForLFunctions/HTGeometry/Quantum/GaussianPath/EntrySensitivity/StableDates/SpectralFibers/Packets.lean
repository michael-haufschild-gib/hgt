import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Charts
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.SeparatingEnds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Gaussian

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
    simp only [rowValue,reading,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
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
  simp only [rowValue,reading,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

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
