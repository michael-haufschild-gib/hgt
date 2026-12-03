import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.Compact
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.Residue

/-! # One observable from factor composition and from the partition trace -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge
open Filter Topology MeasureTheory

theorem zero_edge_vacuum (μ : Law) (h : edge μ = 0) : μ = single vacuum := by
  have same : id =ᵐ[(μ : Measure Level)] fun _ => vacuum := by
    filter_upwards [ae_le_edge μ] with r hr
    rw [h] at hr
    exact Subtype.ext (le_antisymm hr r.property.1)
  apply Subtype.ext
  have eqn := Measure.map_congr (mβ := inferInstanceAs (MeasurableSpace Level)) same
  rwa [Measure.map_id,Measure.map_const,measure_univ,one_smul] at eqn

private theorem compact_of_zero_distance (T : Gas →L[ℂ] PairGas)
    (h : IsLeast {v : ℝ | ∃ K : Gas →L[ℂ] PairGas, IsCompactOperator K ∧ ‖T-K‖=v} 0) :
    IsCompactOperator T := by
  obtain ⟨K,hK,eqn⟩ := h.1
  rwa [sub_eq_zero.mp (norm_eq_zero.mp eqn)]

/-- Strictly inside the bounded half-plane the entire splitting operator is compact. -/
theorem interior_compact (μ : Law) (s : ℂ) (h : edge μ * scale (1/2-s.re) < 1) :
    ∃ T : Gas →L[ℂ] PairGas, (∀ f x, T f x=wave μ s f x) ∧ IsCompactOperator T := by
  obtain ⟨T,hT⟩ := (bounded_iff μ s).mpr h.le
  exact ⟨T,hT,compact_of_zero_distance T (compact_distance μ s h.le (interior_limit μ s h) T hT)⟩

/-- A compact split on the boundary exists exactly when the top level has no atom. -/
theorem compact_boundary_iff (μ : Law) (s : ℂ) (h : edge μ * scale (1/2-s.re) = 1) :
    (∃ T : Gas →L[ℂ] PairGas, (∀ f x, T f x = wave μ s f x) ∧ IsCompactOperator T) ↔ atom μ=0 := by
  constructor
  · rintro ⟨T,hT,cT⟩
    have least := compact_distance μ s h.le (boundary_limit μ s h) T hT
    exact le_antisymm (least.2 (show (0:ℝ) ∈ _ from ⟨T,cT,by rw [sub_self,norm_zero]⟩)) (atom_nonneg μ)
  · intro hz
    obtain ⟨T,hT,dist⟩ := boundary_essential_norm μ s h
    exact ⟨T,hT,compact_of_zero_distance T (hz ▸ dist)⟩

/-- At the vacuum edge the partition is one and the split has only the (1,1) output. -/
theorem zero_edge_system (μ : Law) (h : edge μ=0) (s : ℂ) :
    ∃ hd : traceDomain μ s, ContinuousLinearMap.opTrace (gibbs μ s hd) = 1 ∧
      ∃ T : Gas →L[ℂ] PairGas, IsCompactOperator T ∧ (∀ f x, T f x=wave μ s f x) ∧
        (∀ f, T f (1,1)=f 1) ∧
        ∀ f (x : ℕ+ × ℕ+), x.1*x.2 ≠ 1 → T f x=0 := by
  obtain ⟨T,hT,cT⟩ := interior_compact μ s (by rw [h,zero_mul]; exact zero_lt_one)
  have eqn := zero_edge_vacuum μ h
  subst μ
  refine ⟨vacuum_domain s,(vacuum_partition s).2,T,cT,hT,fun f => ?_,fun f x hx => ?_⟩
  · rw [hT,wave,joint]
    simp [vacuum_weight,channel,heat,energy]
  · rw [hT,wave,joint,vacuum_weight,if_neg hx,Complex.ofReal_zero,zero_mul,zero_mul]

/-- The least operator-norm distance to a compact split and the one-sided real partition residue
at the translated pole are the same mass. -/
theorem composition_trace_edge (μ : Law) (hr : 0 < edge μ) (s : ℂ) (hs : s.re=splitBoundary μ) :
    ∃ T : Gas →L[ℂ] PairGas, (∀ f x, T f x=wave μ s f x) ∧
      IsLeast {v : ℝ | ∃ K : Gas →L[ℂ] PairGas, IsCompactOperator K ∧ ‖T-K‖=v} (atom μ) ∧
      Tendsto (fun h => h*realTrace μ (traceBoundary μ+h)) (𝓝[>] (0:ℝ)) (𝓝 (atom μ)) := by
  obtain ⟨T,hT,least⟩ := boundary_essential_norm μ s (by rw [hs]; exact edge_product μ hr)
  exact ⟨T,hT,least,trace_residue μ hr⟩

/-- Apart from pure vacuum, the partition convergence boundary lies exactly one half above the
boundedness boundary of factor splitting, for every temperature law. -/
theorem half_separation (μ : Law) :
    μ = single vacuum ∨ ∃ a : ℝ,
      (∀ s : ℂ, (∃ T : Gas →L[ℂ] PairGas, ∀ f x, T f x=wave μ s f x) ↔ a ≤ s.re) ∧
      (∀ s : ℂ, a + 1/2 < s.re → traceDomain μ s) ∧
      (∀ s : ℂ, s.re < a + 1/2 → ¬ traceDomain μ s) := by
  rcases (edge_mem μ).1.eq_or_lt with hz | hr
  · exact Or.inl (zero_edge_vacuum μ hz.symm)
  · exact Or.inr ⟨splitBoundary μ,bounded_half_plane μ hr,trace_above μ hr,trace_below μ hr⟩

#print axioms zero_edge_system
#print axioms compact_boundary_iff
#print axioms composition_trace_edge
#print axioms half_separation
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge
