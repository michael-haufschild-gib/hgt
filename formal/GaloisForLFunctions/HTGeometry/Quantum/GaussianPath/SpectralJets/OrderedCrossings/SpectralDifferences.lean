import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.TieRanks
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.PencilRanks
import GaloisForLFunctions.HTGeometry.FintypeSortedSpectrum
import GaloisForLFunctions.HTGeometry.ChainPauliFinFamily

/-! # Polynomially separated witnesses for every adjacent ordered energy -/

open Finset Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

/-- The increasingly ordered energy levels, counting multiplicity. -/
def orderedLevels {n : ℕ} (u : PathShell n) : Fin (2^(n+2))→ℝ :=
  sortedTuple ((isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues ∘ (qubitConfigFin (n+2)).symm)

private theorem sorted_sub_const {N : ℕ} (x : Fin N→ℝ) (c : ℝ) :
    sortedTuple (fun i => x i-c)=fun i => sortedTuple x i-c := by
  apply ((Tuple.comp_sort_eq_comp_iff_monotone (f:=fun i => x i-c) (σ:=Tuple.sort x)).mpr ?_).symm
  exact fun i j hij => sub_le_sub_right (Tuple.monotone_sort x hij) _

/-- The sorted energies of a diagonal generator can be read in any
enumeration of its computational basis, including at multiple eigenvalues. -/
theorem ordered_diagonal {n : ℕ} (u : PathShell n) (d : (Fin (n+2)→Bool)→ℝ)
    (hu : pathHamiltonian u=diagonal (fun x => (d x:ℂ))) (e : Fin (2^(n+2)) ≃ (Fin (n+2)→Bool)) :
    orderedLevels u=sortedTuple (d ∘ e) := by
  apply eq_of_monotone_of_sum_pow_eq (monotone_sortedTuple _) (monotone_sortedTuple _)
  intro p
  let E := (isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues
  let q := (qubitConfigFin (n+2)).symm
  rw [sum_pow_sortedTuple,sum_pow_sortedTuple]
  change ∑ i,(E (q i))^p=∑ i,(d (e i))^p
  rw [Equiv.sum_comp q (fun i => (E i)^p),Equiv.sum_comp e (fun i => (d i)^p)]
  change ∑ i,((isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues i)^p=_
  rw [sum_pow_eigenvalues_eq_trace_pow_re',hu,Matrix.diagonal_pow,Matrix.trace_diagonal,Complex.re_sum]
  simp only [Pi.pow_apply,←Complex.ofReal_pow,Complex.ofReal_re]

private theorem ordered_pencil {n : ℕ} (h : Fin (n+1)→ℝ) (t u : ℝ) (e : Fin (2^(n+2)) ≃ Config n) :
    orderedLevels (pencil n h t u)=fun i =>
      sortedTuple (fun j => level h t u (e j).1 (e j).2) i-(u+(n+1:ℕ)*t)/2 := by
  rw [←sorted_sub_const,ordered_diagonal _ _ (diagonal_pencil n h t u) (e.trans (spinEquiv (n+1)))]
  apply congrArg sortedTuple
  funext i
  exact congrArg (fun x : Config n => level h t u x.1 x.2-(u+(n+1:ℕ)*t)/2)
    ((spinEquiv (n+1)).symm_apply_apply (e i))

/-- A common physical Ising plane supplies all ordered adjacent differences.
Changing one field by ±η has a second finite difference supported exactly on
the chosen two ranks, with height η=1/(4(K−1)²). -/
theorem adjacent_witnesses (n : ℕ) :
    ∃ h : Fin (n+1)→ℕ, (∀ i, 0<h i ∧ h i≤(2^(n+1))^2) ∧ ∀ l : ℕ, l+2≤2^(n+2) →
      ∃ t : ℝ, |t|≤(n+1:ℕ)*(2^(n+1):ℝ)^2+1 ∧
        let η := 1/(4*((n+1:ℕ):ℝ)^2)
        let L u := orderedLevels (pencil n (fun i => (h i:ℝ)) t u)
        ∀ i, L η i+L (-η) i-2*L 0 i=(if i.val=l+1 then η else 0)-(if i.val=l then η else 0) := by
  classical
  obtain ⟨h,hh,hr⟩ := pencil_ranks n
  refine ⟨h,hh,fun l hl => ?_⟩
  obtain ⟨t,ht,hr⟩ := hr l hl
  let η := 1/(4*((n+1:ℕ):ℝ)^2)
  let v (x : Config n) := level (fun i => (h i:ℝ)) t 0 x.1 x.2
  let d (x : Config n) := η*bit x.2
  obtain ⟨hcount,hz₀,hz₁,hgap⟩ := hr
  have hη : 0<η := by dsimp only [η]; positivity
  have hη' : 2*η=1/(2*((n+1:ℕ):ℝ)^2) := by dsimp only [η]; ring
  let e₀ := (qubitConfigFin (n+2)).symm.trans (spinEquiv (n+1)).symm
  obtain ⟨e,hm,hs⟩ := tie_ranks e₀ v d (a:=(∅,false)) (b:=(∅,true)) (by simp) hη hz₀ hz₁
    (by simp [d,bit]) (by simp [d,bit]) (fun x => by cases hb : x.2 <;> simp [d,bit,hb,hη.le])
    (fun i j hne => hη'.symm ▸ hgap i j hne)
  have hm' : sortedTuple (v ∘ e)=v ∘ e :=
    ((Tuple.comp_sort_eq_comp_iff_monotone (f:=v ∘ e) (σ:=Equiv.refl _)).mpr hm).symm
  have hplus (i) : level (fun j => (h j:ℝ)) t η (e i).1 (e i).2=v (e i)+d (e i) := by
    simp [v,d,level]
  have hminus (i) : level (fun j => (h j:ℝ)) t (-η) (e i).1 (e i).2=v (e i)-d (e i) := by
    simp [v,d,level,sub_eq_add_neg]
  refine ⟨t,ht,fun i => ?_⟩
  let fields := fun j => (h j:ℝ)
  change orderedLevels (pencil n fields t η) i+orderedLevels (pencil n fields t (-η)) i-
    2*orderedLevels (pencil n fields t 0) i=(if i.val=l+1 then η else 0)-(if i.val=l then η else 0)
  rw [ordered_pencil fields t η e,ordered_pencil fields t (-η) e,ordered_pencil fields t 0 e]
  change (sortedTuple (fun j => level fields t η (e j).1 (e j).2) i-(η+_)/2)+
    (sortedTuple (fun j => level fields t (-η) (e j).1 (e j).2) i-(-η+_)/2)-
    2*(sortedTuple (v ∘ e) i-(0+_)/2)=_
  rw [funext hplus,funext hminus,hm']
  have hc := hs i
  change (univ.filter (fun i => v i<0)).card=l at hcount
  dsimp only at hc
  rw [hcount] at hc
  dsimp only [sortedTuple,Function.comp_apply] at hc ⊢
  linarith only [hc]

#print axioms adjacent_witnesses
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
