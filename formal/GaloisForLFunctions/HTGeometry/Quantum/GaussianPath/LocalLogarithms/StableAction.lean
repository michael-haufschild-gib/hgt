import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalLogarithms.SpectralRoots
import GaloisForLFunctions.HTGeometry.JointHardEventMeasurability

/-! # Uniform recovery of the least local action at vanishing error -/
open Matrix MeasureTheory Metric Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.LocalLogarithms
noncomputable section

private theorem compact_positive {X : Type*} [TopologicalSpace X] (S : Set X)
    (hs : IsCompact S) (f : X→ℝ) (hf : Continuous f) (hp : ∀ x∈S, 0<f x) :
    ∃ δ>0, ∀ x∈S, δ<f x := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨x,hx,hm⟩ := hs.exists_isMinOn h hf.continuousOn
  exact ⟨f x/2,half_pos (hp x hx),fun y hy => (half_lt_self (hp x hx)).trans_le (hm hy)⟩

/-- Every bounded-time family of nonzero observations has a positive
precision that recovers the integrated couplings uniformly among all
bounded-action candidates and all global phases. -/
theorem gaussian_uniform_local_recovery :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, 2≤k →
      let u := pathPauliDisorderShell ω (k+1)
      ∀ a T B η : ℝ, 0<a → 0<η → ∃ δ>0,
        ∀ t∈Icc a T, ∀ v : PathShell (k+1), ‖v‖≤B → ∀ z : ℂ, ‖z‖=1 →
          ‖unitaryEvolution (pathHamiltonian v) 1-z • unitaryEvolution (pathHamiltonian u) t‖≤δ →
            ‖v-t • u‖<η := by
  filter_upwards [gaussian_unique_local_logarithm] with ω hid k hk
  intro u a T B η ha hη
  let X := ℝ × (PathShell (k+1) × ℂ)
  let U (v : PathShell (k+1)) (t : ℝ) := unitaryEvolution (pathHamiltonian v) t
  let f (x : X) := ‖U x.2.1 1-x.2.2 • U u x.1‖
  let g (x : X) := ‖x.2.1-x.1 • u‖
  let S : Set X := (Icc a T ×ˢ (closedBall 0 B ×ˢ sphere 0 1)) ∩ {x | η≤g x}
  have hv : Continuous (fun v : PathShell (k+1) => pathHamiltonian v) :=
    (pathHamiltonianLM _).continuous_of_finiteDimensional
  have hU : Continuous (fun x : X => U x.2.1 1) :=
    continuous_unitaryEvolution.comp ((hv.comp (continuous_fst.comp continuous_snd)).prodMk continuous_const)
  have hV : Continuous (fun x : X => U u x.1) :=
    continuous_unitaryEvolution.comp (continuous_const.prodMk continuous_fst)
  have hf : Continuous f := (hU.sub ((continuous_snd.comp continuous_snd).smul hV)).norm
  have hg : Continuous g := ((continuous_fst.comp continuous_snd).sub (continuous_fst.smul continuous_const)).norm
  have hs : IsCompact S := (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    (isCompact_sphere _ _))).inter_right (isClosed_le continuous_const hg)
  have hpos (x : X) (hx : x∈S) : 0<f x := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro hz
    have he := sub_eq_zero.mp (norm_eq_zero.mp hz.symm)
    have htime : x.1≠0 := (ha.trans_le hx.1.1.1).ne'
    have hphase : ‖x.2.2‖=1 := by simpa only [mem_sphere,dist_zero_right] using hx.1.2.2
    have eqv := hid k hk x.1 htime x.2.1 x.2.2 hphase he
    have hg₀ : g x=0 := by rw [show g x=‖x.2.1-x.1 • u‖ from rfl,eqv,sub_self,norm_zero]
    exact hη.not_ge (hx.2.trans hg₀.le)
  obtain ⟨δ,hδ,hl⟩ := compact_positive S hs f hf hpos
  refine ⟨δ,hδ,?_⟩
  intro t ht v hb z hz he
  apply lt_of_not_ge
  intro hn
  have hx : (t,v,z)∈S := ⟨⟨ht,by simpa only [mem_closedBall,dist_zero_right] using hb,
    by simpa only [mem_sphere,dist_zero_right] using hz⟩,hn⟩
  exact (hl _ hx).not_ge he

/-- Without a bound on competing generators, every sufficiently precise
fit still pays the physical action to within any prescribed additive loss. -/
theorem gaussian_minimum_local_action :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, 2≤k →
      let u := pathPauliDisorderShell ω (k+1)
      ∀ a T η : ℝ, 0<a → 0<η → ∃ δ>0,
        ∀ t∈Icc a T, ∀ v : PathShell (k+1), ∀ z : ℂ, ‖z‖=1 →
          ‖unitaryEvolution (pathHamiltonian v) 1-z • unitaryEvolution (pathHamiltonian u) t‖≤δ →
            t*‖u‖<‖v‖+η := by
  filter_upwards [gaussian_uniform_local_recovery] with ω hr k hk
  intro u a T η ha hη
  obtain ⟨δ,hδ,h⟩ := hr k hk a T (T*‖u‖) η ha hη
  refine ⟨δ,hδ,?_⟩
  intro t ht v z hz hf
  by_cases hb : ‖v‖≤T*‖u‖
  · have hclose := h t ht v hb z hz hf
    have hn := norm_sub_le_norm_sub_add_norm_sub (t • u) v 0
    rw [sub_zero,sub_zero,norm_sub_rev (t • u),norm_smul,Real.norm_eq_abs,abs_of_pos (ha.trans_le ht.1)] at hn
    linarith only [hn,hclose]
  · exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt ((lt_of_not_ge hb).trans (lt_add_of_pos_right _ hη))

#print axioms gaussian_minimum_local_action
end
end GaloisForLFunctions.HTGeometry.LocalLogarithms
