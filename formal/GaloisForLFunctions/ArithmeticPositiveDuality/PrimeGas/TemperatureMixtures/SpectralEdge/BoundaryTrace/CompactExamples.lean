import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.CompositionAndTrace
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundaryTrace.PowerFamily

/-! # Compact critical splits with opposite boundary trace behavior -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries

open Filter Topology MeasureTheory

private theorem family_trace_line (a : Shape) : traceBoundary (family a)=1 := by
  rw [traceBoundary,splitBoundary,family_edge,Real.log_one,zero_div,add_zero]
  norm_num

/-- Throughout the power family the split is compact on the ordinary critical line and the
real residue vanishes. The boundary partition is finite exactly for shapes below one. -/
theorem family_observables (a : Shape) :
    (∀ s : ℂ, s.re=1/2 → ∃ T : Gas →L[ℂ] PairGas,
      (∀ f x, T f x=wave (family a) s f x) ∧ IsCompactOperator T) ∧
    Tendsto (fun h => h*realTrace (family a) (1+h)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    (∀ z : ℂ, z.re=1 → (traceDomain (family a) z ↔ a.val<1)) := by
  have residue := trace_residue (family a) (show 0 < edge (family a) by rw [family_edge]; exact zero_lt_one)
  rw [family_trace_line,family_atom] at residue
  refine ⟨fun s hs => ?_,residue,fun z hz => family_domain a z (hz.trans (family_trace_line a).symm)⟩
  apply (compact_boundary_iff _ _ ?_).mpr (family_atom a)
  rw [family_edge,hs,sub_self,scale,zero_mul,Real.exp_zero,mul_one]

/-- Both trace behaviors occur among atom-free laws with compact critical splitting. -/
theorem opposite_boundary_traces :
    ∃ μ ν : Law, (∀ r : Level, (μ : Measure Level) {r}=0 ∧ (ν : Measure Level) {r}=0) ∧
      (∀ s : ℂ, s.re=1/2 → ∀ ρ ∈ ({μ,ν} : Set Law), ∃ T : Gas →L[ℂ] PairGas,
        (∀ f x, T f x=wave ρ s f x) ∧ IsCompactOperator T) ∧
      (∀ z : ℂ, z.re=1 → traceDomain μ z ∧ ¬traceDomain ν z) := by
  let a : Shape := ⟨1/2,show (0:ℝ)<1/2 by norm_num⟩
  let b : Shape := ⟨1,show (0:ℝ)<1 from zero_lt_one⟩
  have ha : a.val < 1 := by norm_num [a]
  refine ⟨family a,family b,fun r => ⟨no_atoms a r,no_atoms b r⟩,?_,?_⟩
  · intro s hs ρ hρ
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hρ
    rcases hρ with rfl | rfl
    · exact (family_observables a).1 s hs
    · exact (family_observables b).1 s hs
  · intro z hz
    exact ⟨((family_observables a).2.2 z hz).mpr ha,
      fun h => (lt_irrefl (1:ℝ)) (((family_observables b).2.2 z hz).mp h)⟩

#print axioms family_observables
#print axioms opposite_boundary_traces
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries
