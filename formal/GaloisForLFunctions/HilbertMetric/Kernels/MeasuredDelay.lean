import GaloisForLFunctions.HilbertMetric.Kernels.VolumeDistance

/-!
# Distance from analytic data alone

The experimenter can check agreement of two outside records by
comparing their principal submatrices. Once one record agrees, the
power needed for comparison is computed by two determinants.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

open Deletion
variable [Fintype ι] [DecidableEq ι] {G H F : Path ι} {L M U : Family ι} {i : ι} {n : ℕ}

def Equivalent (G H : Path ι) := Dominated G H ∧ Dominated H G

theorem Model.enlarge (a : Model G N L) (hn : N ≤ n) : Model G n L := by
  have k : Depth n L := by
    refine ⟨a.1.1,fun v => ?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm,pow_add,mul_smul]
    exact a.1.1 _ _ (a.1.2 _)
  have e : frame n L = frame N L := (based_frame n L).eq_columns (based_frame N L)
    ((frame_columns k).trans (frame_columns a.1).symm)
  refine ⟨k,?_⟩
  rw [metric,e]
  exact a.2

theorem Model.same_image (a : Model G N L) (b : Model H n M) :
    Equivalent G H ↔ L = M := by
  rw [Equivalent,b.order a,a.order b]
  exact ⟨fun e => le_antisymm e.1 e.2,fun e => ⟨e.le,e.ge⟩⟩

theorem Model.same_outside (a : Model G N L) (b : Model H n M)
    (p : Entries G) (q : Entries H) (g : Nonnegative G) (h : Nonnegative H)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (v : ∃ᶠ t in 𝓝 (0:ℝ), (H t).det ≠ 0)
    (i : ι) :
    Equivalent (retain G (Memory.apart i)) (retain H (Memory.apart i)) ↔
      outside i L = outside i M := by
  obtain ⟨_,e⟩ := (a.part p g u (Memory.apart i)).1
  obtain ⟨_,f⟩ := (b.part q h v (Memory.apart i)).1
  exact e.same_image f

/-- One deletion and two scalar volume orders decide every comparison delay. -/
theorem observed_delay (p : Entries G) (q : Entries H) (g : Nonnegative G) (h : Nonnegative H)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (v : ∃ᶠ t in 𝓝 (0:ℝ), (H t).det ≠ 0)
    (e : Equivalent (retain G (Memory.apart i)) (retain H (Memory.apart i))) (m : ℕ) :
    Dominated (shift m H) G ↔ defect G ≤ m + defect (G+H) := by
  obtain ⟨A,⟨a,_⟩,_⟩ := normal_form p g u
  obtain ⟨B,⟨b,_⟩,_⟩ := normal_form q h v
  have x := (a.same_outside b p q g h u v i).mp e
  let r := a.enlarge (le_max_left (loss A) (loss B))
  let s := b.enlarge (le_max_right (loss A) (loss B))
  exact r.delay_test s p q g h u x m

end LocalGram

end
end HilbertMetric.PolynomialFrame
