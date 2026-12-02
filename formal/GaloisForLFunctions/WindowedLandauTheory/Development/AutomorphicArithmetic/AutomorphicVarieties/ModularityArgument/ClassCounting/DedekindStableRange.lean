import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.GeneralLinearDirectedStabilization
import GaloisForLFunctions.HTGeometry.DedekindStableRange
import Mathlib.RingTheory.Ideal.Operations

/-! Over a Dedekind domain every unimodular row shortens to its first coordinates in stable range two. -/

namespace UpperTheory.V.KL

theorem dedekindSR (R : Type) [CommRing R] [IsDedekindDomain R] : StableRangeLe R 2 := by
  intro n hn r hr
  have hone : (1 : R) ∈ Ideal.span (Set.range r) := by
    rw [show Ideal.span (Set.range r) = ⊤ from hr]
    exact Submodule.mem_top
  obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp hone
  rw [Fin.sum_univ_castSucc] at hu
  obtain ⟨x, p, hp⟩ := GaloisForLFunctions.HTGeometry.exists_stableRange_vector
    n hn (fun i => r i.castSucc) (r (Fin.last n))
    ⟨fun i => u i.castSucc, u (Fin.last n), hu⟩
  refine ⟨x, (Ideal.eq_top_iff_one _).2 ?_⟩
  exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨p, hp⟩

end UpperTheory.V.KL

#print axioms UpperTheory.V.KL.dedekindSR
