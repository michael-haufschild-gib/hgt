import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.SpinPlateau.SignTorus
import GaloisForLFunctions.HTGeometry.Quantum.DyadicCircuitCapture

/-! # Conditional capture probability of one transported observable -/
open Matrix MeasureTheory Finset Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
open CircuitSynthesis.PauliAverages.Interpolation
open private double_preserves double_sign_translate from GaloisForLFunctions.HTGeometry.Quantum.DyadicCircuitCapture
noncomputable section
private abbrev Reg (n : ℕ) := Matrix (Fin n→Bool) (Fin n→Bool) ℂ
private abbrev Tor (d : ℕ) := Fin d→UnitAddCircle

private theorem larger_side {I : Type} [Fintype I] (g : I→Bool) :
    ∃ s : Bool, Fintype.card I≤2*(univ.filter fun i => g i=s).card := by
  classical
  have h := univ.card_filter_add_card_filter_not (fun i => g i=true)
  simp only [Bool.not_eq_true,card_univ] at h
  by_cases hc : (univ.filter fun i => g i=false).card≤(univ.filter fun i => g i=true).card
  · exact ⟨true,by omega⟩
  · exact ⟨false,by omega⟩

/-- A measurable target whose half-period lifts recover the signs on
either side of a fixed cut occupies at most one of the lifts on the
larger side, conditionally on every doubled-phase event. -/
theorem conditional_cut_target {n d : ℕ} (e : (Fin n→Bool)≃Fin (d+1))
    (c : (Fin n→Bool)→Bool) (T : Set (Tor d)) (hT : MeasurableSet T)
    (hrecover : ∀ θ (x y : Fin d→Bool) (s : Bool),
      θ+anchoredBooleanProjectivePhase x∈T → θ+anchoredBooleanProjectivePhase y∈T →
      (∀ i, c i≠s → Fin.cons false x (e i)=Fin.cons false y (e i)) →
      Fin.cons false x ∘ e=Fin.cons false y ∘ e)
    (F : Set (Tor d)) (hF : MeasurableSet F) :
    (2:ℝ)^((d+1)/2)*volume.real (T ∩ doubleSpectralPhase ⁻¹' F)≤volume.real F := by
  classical
  obtain ⟨s,hs⟩ := larger_side fun i : Fin d => c (e.symm i.succ)
  let J := univ.filter fun i : Fin d => c (e.symm i.succ)=s
  let lift (x : J→Bool) (i : Fin d) := if hi : i∈J then x ⟨i,hi⟩ else false
  let z (x : J→Bool) := anchoredBooleanProjectivePhase (lift x)
  let K := T ∩ doubleSpectralPhase ⁻¹' F
  let B (x : J→Bool) := (fun θ : Tor d => θ+z x) ⁻¹' K
  have hm : MeasurableSet K := hT.inter (hF.preimage double_preserves.measurable)
  have hv (x : J→Bool) : volume.real (B x)=volume.real K :=
    (measurePreserving_add_right volume _).measureReal_preimage hm.nullMeasurableSet
  have hd : Pairwise (fun x y => Disjoint (B x) (B y)) := by
    intro x y hne
    rw [Set.disjoint_left]
    rintro θ hx hy
    let bits (x : J→Bool) := Fin.cons false (lift x) ∘ e
    have hout (i : Fin n→Bool) (hi : c i≠s) : bits x i=bits y i := by
      let j := e i
      have hn : c (e.symm j)≠s := by simpa [j] using hi
      change Fin.cons (α:=fun _ => Bool) false (lift x) j=Fin.cons (α:=fun _ => Bool) false (lift y) j
      generalize j=k at hn ⊢
      revert hn
      refine Fin.cases (motive:=fun l => c (e.symm l)≠s →
        Fin.cons (α:=fun _ => Bool) false (lift x) l=Fin.cons (α:=fun _ => Bool) false (lift y) l)
        (fun _ => rfl) (fun l hl => ?_) k
      have hk' : l∉J := fun h => hl (mem_filter.mp h).2
      simp only [Fin.cons_succ,lift,dif_neg hk']
    have he := hrecover θ (lift x) (lift y) s hx.1 hy.1 hout
    apply hne
    funext i
    have hh := congrFun he (e.symm i.val.succ)
    simpa only [bits,Function.comp_apply,Equiv.apply_symm_apply,Fin.cons_succ,lift,dif_pos i.2] using hh
  have sub : (⋃ x, B x) ⊆ doubleSpectralPhase ⁻¹' F := by
    intro θ h
    obtain ⟨x,hx⟩ := mem_iUnion.mp h
    have hh : doubleSpectralPhase (θ+anchoredBooleanProjectivePhase (lift x))∈F := hx.2
    rwa [double_sign_translate] at hh
  change (2:ℝ)^((d+1)/2)*volume.real K≤_
  have hcard : (d+1)/2≤J.card := by
    have hh : d≤2*J.card := by simpa only [Fintype.card_fin,J] using hs
    omega
  calc
    _ ≤ (2:ℝ)^J.card*volume.real K := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hcard) measureReal_nonneg
    _ = ∑ x : J→Bool, volume.real (B x) := by simp [hv]
    _ = volume.real (⋃ x, B x) := (measureReal_iUnion_fintype hd
      (fun x => hm.preimage (measurable_id.add_const _))).symm
    _ ≤ volume.real (doubleSpectralPhase ⁻¹' F) := measureReal_mono sub
    _ = _ := double_preserves.measureReal_preimage hF.nullMeasurableSet

/-- After revealing any measurable event at the doubled date, a fixed
readout tube captures at most one of 2^ceil(d/2) independent sign lifts. -/
theorem conditional_spin_tube {n d : ℕ} (e : (Fin n→Bool)≃Fin (d+1))
    (V : unitary (Reg n)) (A : Reg n) (hA : A.IsHermitian) (hu : A∈unitary (Reg n))
    (δ r : ℝ) (hdiag : ∀ i, ‖A i i‖≤δ) (hgap : 2*r^2<1-δ^2)
    (W : Reg n) (F : Set (Tor d)) (hF : MeasurableSet F) :
    (2:ℝ)^((d+1)/2)*volume.real ({θ | ‖spinOrbit e V A θ-W‖≤r} ∩ doubleSpectralPhase ⁻¹' F) ≤
      volume.real F := by
  classical
  obtain ⟨c,hc⟩ := observable_cut A hA hu δ r hdiag hgap
  apply conditional_cut_target e c _ (isClosed_le ((continuous_spinOrbit e V A).sub continuous_const).norm
    continuous_const).measurableSet _ F hF
  intro θ x y s hx hy hout
  have ht := norm_sub_le_norm_sub_add_norm_sub (spinOrbit e V A (θ+anchoredBooleanProjectivePhase x)) W (spinOrbit e V A (θ+anchoredBooleanProjectivePhase y))
  rw [norm_sub_rev W] at ht
  have hb : ‖spinOrbit e V A (θ+anchoredBooleanProjectivePhase x)-spinOrbit e V A (θ+anchoredBooleanProjectivePhase y)‖≤2*r := by
    linarith only [ht,show ‖spinOrbit e V A (θ+anchoredBooleanProjectivePhase x)-W‖≤r from hx,
      show ‖spinOrbit e V A (θ+anchoredBooleanProjectivePhase y)-W‖≤r from hy]
  have heq : ‖signConjugate A (Fin.cons false x ∘ e)-signConjugate A (Fin.cons false y ∘ e)‖≤2*r := by
    rw [spinOrbit_add_sign,spinOrbit_add_sign,inBasis_sub,inBasis,
      l2_opNorm_unitary_conj_eq (projectiveSpectralUnitary e V θ*V).2] at hb
    exact hb
  exact sign_eq_of_close A c s r _ _ hc hout heq

#print axioms conditional_cut_target
#print axioms conditional_spin_tube
end
end GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
