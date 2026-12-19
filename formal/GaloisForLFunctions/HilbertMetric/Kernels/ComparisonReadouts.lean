import GaloisForLFunctions.HilbertMetric.Kernels.MeasuredDelay
import GaloisForLFunctions.HilbertMetric.Kernels.HeightAndVisibility

/-!
# One comparison visible in three experiments

With every one-site deletion equivalent, the drop in optimal
scalar rank on adding a second source is the comparison delay
times the number of remaining sites. At fixed full volume order
this delay obeys the strong triangle inequality.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

open Deletion
variable [Fintype ι] [DecidableEq ι] {G H F : Path ι} {L M U : Family ι} {i : ι} {n : ℕ}

theorem Model.best_sum (a : Model G N L) (b : Model H n M)
    (p : Entries G) (q : Entries H) (g : Nonnegative G) (h : Nonnegative H)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) :
    bestRank (G+H) = Memory.relationCount (L ⊔ M) := by
  have pu := p.plus q
  have gu := g.plus h
  have un := nonsingular_sum p g h u
  obtain ⟨A,⟨c,_⟩,_⟩ := normal_form pu gu un
  rw [c.best_rank pu gu un,a.join b c g h]

theorem measured_rank_drop (p : Entries G) (q : Entries H) (g : Nonnegative G) (h : Nonnegative H)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (v : ∃ᶠ t in 𝓝 (0:ℝ), (H t).det ≠ 0)
    (e : ∀ i, Equivalent (retain G (Memory.apart i)) (retain H (Memory.apart i)))
    {d : ℕ} (hn : Fintype.card ι = d+1) :
    bestRank G = bestRank (G+H) + d * volumeDelay G H := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨A,⟨a,_⟩,_⟩ := normal_form p g u
  obtain ⟨B,⟨b,_⟩,_⟩ := normal_form q h v
  have hs : Same A B := fun i => (a.same_outside b p q g h u v i).mp (e i)
  have r := a.enlarge (le_max_left (loss A) (loss B))
  have s := b.enlarge (le_max_right (loss A) (loss B))
  rw [a.best_rank p g u,a.best_sum b p q g h u,
    r.volume_delay s p q g h u (hs (Classical.arbitrary ι))]
  exact along_edge r.1 s.1 hs hn

theorem measured_triangle (p : Entries G) (q : Entries H) (r : Entries F)
    (g : Nonnegative G) (h : Nonnegative H) (f : Nonnegative F)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (v : ∃ᶠ t in 𝓝 (0:ℝ), (H t).det ≠ 0)
    (w : ∃ᶠ t in 𝓝 (0:ℝ), (F t).det ≠ 0)
    (e : Equivalent (retain G (Memory.apart i)) (retain H (Memory.apart i)))
    (j : Equivalent (retain H (Memory.apart i)) (retain F (Memory.apart i)))
    (he : defect G = defect H) :
    volumeDelay G F ≤ max (volumeDelay G H) (volumeDelay H F) := by
  obtain ⟨A,⟨a,_⟩,_⟩ := normal_form p g u
  obtain ⟨B,⟨b,_⟩,_⟩ := normal_form q h v
  obtain ⟨C,⟨c,_⟩,_⟩ := normal_form r f w
  let m := loss A + loss B + loss C
  have a' := a.enlarge (show loss A ≤ m by unfold m;omega)
  have b' := b.enlarge (show loss B ≤ m by unfold m;omega)
  have c' := c.enlarge (show loss C ≤ m by unfold m;omega)
  exact a'.strong_triangle b' c' p q r g h f u v
    ((a.same_outside b p q g h u v i).mp e) ((b.same_outside c q r h f v w i).mp j) he
end LocalGram

end
end HilbertMetric.PolynomialFrame
