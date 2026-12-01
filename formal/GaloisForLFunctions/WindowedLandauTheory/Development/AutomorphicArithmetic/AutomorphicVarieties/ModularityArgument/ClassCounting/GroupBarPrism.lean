import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.HomogeneousPrismHomotopy

/-! The conjugation prism is a bar chain homotopy from the identity to inner conjugation. -/

namespace UpperTheory.V.ZK

theorem sPrism : SPrism := by
  intro A _ G _ k m z
  obtain ⟨y, rfl⟩ := toInh_surjective A (m + 1) z
  rw [prism_toInh, bd_toInh, bd_toInh, prism_toInh, conj_toInh, ← map_add, ← map_sub, hbd_hprism]

end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.sPrism
