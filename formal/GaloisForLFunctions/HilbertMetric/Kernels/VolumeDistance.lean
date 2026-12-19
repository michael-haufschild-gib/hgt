import GaloisForLFunctions.HilbertMetric.Kernels.DeletionUltrametric
import GaloisForLFunctions.HilbertMetric.Kernels.SensorFromVolumes

/-!
# The directed metric from two volume measurements

If one outside record agrees, the delay for replacing one source by
another can be measured by adding the two sources and comparing
determinants. At equal volume order the resulting distance obeys
the strong triangle inequality.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

open Deletion
variable [Fintype ι] [DecidableEq ι] {G H F : Path ι} {L M U : Family ι} {i : ι} {n : ℕ}

def volumeDelay (G H : Path ι) := defect G - defect (G+H)

theorem Model.defect_sum (a : Model G N L) (b : Model H n M)
    (p : Entries G) (q : Entries H) (g : Nonnegative G) (h : Nonnegative H)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) :
    defect (G+H) = loss (L ⊔ M) := by
  rw [defect,a.volume_sum b p q g h u,ENat.toNat_coe,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem Model.volume_delay (a : Model G N L) (b : Model H N M)
    (p : Entries G) (q : Entries H) (g : Nonnegative G) (h : Nonnegative H)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (e : outside i L = outside i M) :
    volumeDelay G H = lag L M := by
  rw [volumeDelay,a.defect_eq p g u,a.defect_sum b p q g h u]
  have := distance a.1 b.1 e
  omega

theorem Model.delay_test (a : Model G N L) (b : Model H N M)
    (p : Entries G) (q : Entries H) (g : Nonnegative G) (h : Nonnegative H)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (e : outside i L = outside i M) (m : ℕ) :
    Dominated (shift m H) G ↔ defect G ≤ m + defect (G+H) := by
  rw [a.delay b,a.defect_eq p g u,a.defect_sum b p q g h u]
  have := distance a.1 b.1 e
  omega

theorem Model.strong_triangle (a : Model G N L) (b : Model H N M) (c : Model F N U)
    (p : Entries G) (q : Entries H) (r : Entries F)
    (g : Nonnegative G) (h : Nonnegative H) (f : Nonnegative F)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (v : ∃ᶠ t in 𝓝 (0:ℝ), (H t).det ≠ 0)
    (e : outside i L = outside i M) (j : outside i M = outside i U) (he : defect G = defect H) :
    volumeDelay G F ≤ max (volumeDelay G H) (volumeDelay H F) := by
  rw [a.volume_delay c p r g f u (e.trans j),a.volume_delay b p q g h u e,
    b.volume_delay c q r h f v j]
  rw [a.defect_eq p g u,b.defect_eq q h v] at he
  exact Deletion.strong_triangle a.1 b.1 c.1 e j he
end LocalGram

end
end HilbertMetric.PolynomialFrame
