import GaloisForLFunctions.HilbertMetric.Kernels.PrincipalExperiments

/-!
# Analytic volume orders on every subset

The bounded polynomial readings of a principal submatrix are
exactly the projections of the original readings. Thus half its
determinant order measures the dimension of the restricted state.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] [DecidableEq ι] {G H : Path ι}

variable {L : Family ι} {n : ℕ}

theorem Model.image (a : Model G N L) (g : Nonnegative G) (S : Finset ι)
    {U : Family S} (b : Model (retain G S) n U) : U = onSites L S := by
  apply le_antisymm
  · have d := own (onSites_depth a.1 S)
    apply (d.order b).mp
    refine (a.2.1.retain g (nonnegative_metric N L) S).trans ?_
    exact (d.columns (selected (frame N L) S)).mpr
      (fun j => ⟨(frame N L).col j,cols_mem (represents a.1) j,rfl⟩)
  rintro _ ⟨v,hv,rfl⟩
  apply (b.channel _).mp
  exact ((a.channel v).mpr hv).retain (channel_nonnegative v) g S

theorem Model.part (a : Model G N L) (p : Entries G) (g : Nonnegative G)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (S : Finset ι) :
    (∃ n, Model (retain G S) n (onSites L S)) ∧
      detOrder (retain G S) = ↑(2 * loss (onSites L S)) := by
  obtain ⟨U,⟨b,he,_⟩,_⟩ := normal_form (p.retain S) (g.retain S) (regular_part p g u S)
  have hu := a.image g S b
  subst U
  exact ⟨⟨_,b⟩,he⟩

/-- Half the order of volume in all applications to regular analytic Gram paths. -/
def defect (G : Path ι) : ℕ := (detOrder G).toNat / 2

theorem Model.defect_eq (a : Model G N L) (p : Entries G) (g : Nonnegative G)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) :
    defect G = loss L := by
  obtain ⟨U,⟨b,he,_⟩,_⟩ := normal_form p g u
  rw [a.unique b] at he
  rw [defect,he,ENat.toNat_coe,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem Model.defect_part (a : Model G N L) (p : Entries G) (g : Nonnegative G)
    (u : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (S : Finset ι) :
    defect (retain G S) = loss (onSites L S) := by
  rw [defect,(a.part p g u S).2,ENat.toNat_coe,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

end LocalGram

end
end HilbertMetric.PolynomialFrame
