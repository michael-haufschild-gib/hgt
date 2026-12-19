import GaloisForLFunctions.HilbertMetric.Kernels.LocalProducts
import GaloisForLFunctions.HilbertMetric.Kernels.LocalEnergy
import GaloisForLFunctions.HilbertMetric.Kernels.SingleReading

/-!
# Sums, joins and individual channels

Under bounded comparison, adding two independent sources realizes the sum
of their polynomial families. Adding one signal gives its cyclic extension.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] [DecidableEq ι] {G H : Path ι}

variable {L M U : Family ι} {m n : ℕ}

theorem own (a : Depth N L) : Model (evals (metric N L)) N L :=
  ⟨a,Dominated.refl _,Dominated.refl _⟩

omit [Fintype ι] [DecidableEq ι] in
theorem joined (a : Depth N L) (b : Depth n M) : Depth N (L ⊔ M) := by
  refine ⟨fun p _ hv => ?_,fun v => le_sup_left (a := L) (a.2 v)⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [smul_add]
  exact Submodule.mem_sup.mpr ⟨_,a.1 p _ hx,_,b.1 p _ hy,rfl⟩

theorem Model.channel (a : Model G N L) (b : VectorPolys ι) :
    Dominated (LocalGram.channel b) G ↔ b ∈ L := by
  rw [a.signal b]
  simp only [Dominated,channel_form]

theorem Model.join (a : Model G N L) (b : Model H n M) (u : Model (G+H) m U)
    (g : Nonnegative G) (h : Nonnegative H) : U = L ⊔ M := by
  have e := own (joined a.1 b.1)
  apply le_antisymm
  · exact (e.order u).mp (((e.order a).mpr le_sup_left).plus ((e.order b).mpr le_sup_right))
  · exact sup_le ((u.order a).mp (sum_left _ h)) ((u.order b).mp (sum_right _ g))

theorem Model.extend (a : Model G N L) (b : VectorPolys ι)
    (u : Model (G+LocalGram.channel b) m U) (g : Nonnegative G) :
    U = extendBy L b := by
  have d := extend_depth a.1 b
  have e := own d
  obtain ⟨hl,hb⟩ := (extend_le d L b).mp le_rfl
  apply le_antisymm
  · exact (e.order u).mp (((e.order a).mpr hl).plus ((e.channel b).mpr hb))
  · exact (extend_le u.1 L b).mpr
      ⟨(u.order a).mp (sum_left _ (channel_nonnegative b)),
       (u.channel b).mp (sum_right _ g)⟩

theorem Model.cost (a : Model G N L) (g : Nonnegative G)
    (u : ∀ᶠ t in 𝓝[≠] (0:ℝ), (G t).det ≠ 0) (b : VectorPolys ι) :
    b ∈ L ↔ ∃ c : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℝ), energy (G t) (readAt t b) ≤ c^2 :=
  (a.channel b).symm.trans (channel_energy g u b)

theorem Model.scaled_cost (a : Model G N L) (g : Nonnegative G)
    (u : ∀ᶠ t in 𝓝[≠] (0:ℝ), (G t).det ≠ 0) (b : VectorPolys ι) (k : ℕ) :
    lateness L b ≤ k ↔ ∃ c : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℝ),
      t^(2*k) * energy (G t) (readAt t b) ≤ c^2 := by
  rw [lateness_iff a.1,a.cost g u]
  have he (t : ℝ) : readAt t ((X:ℝ[X])^k • b) = t^k • readAt t b := by
    funext i
    change eval t (X^k * b i) = t^k * eval t (b i)
    rw [eval_mul,eval_pow,eval_X]
  simp only [he,energy,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    two_mul,pow_add,mul_assoc]

end LocalGram

end
end HilbertMetric.PolynomialFrame
