import GaloisForLFunctions.HilbertMetric.Kernels.SiteInputs

/-!
# The space of relations among the cyclic input spaces

Split a history into single-site histories. Its class vanishes precisely
when their state vectors sum to zero. The relations have dimension
the sum of the local delays minus the dimension of the state space.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [DecidableEq ι] {L : Family ι}

abbrev Parts (L : Family ι) := ∀ i : ι, plane L i

def separate (L : Family ι) : VectorPolys ι →ₗ[ℝ] Parts L where
  toFun x i := ⟨L.mkQ (x i • mark i),x i,rfl⟩
  map_add' x y := by
    funext i
    apply Subtype.ext
    change L.mkQ ((x i+y i) • mark i) = L.mkQ (x i • mark i) + L.mkQ (y i • mark i)
    rw [add_smul,map_add]
  map_smul' r x := by
    funext i
    apply Subtype.ext
    change L.mkQ ((r • x i) • mark i) = r • L.mkQ (x i • mark i)
    rw [smul_assoc,map_smul L.mkQ r]

theorem separate_onto (L : Family ι) : Function.Surjective (separate L) := by
  intro x
  have he (i : ι) : ∃ p : ℝ[X], L.mkQ (p • mark i) = (x i).val := (x i).property
  choose p hp using he
  exact ⟨p,funext fun i => Subtype.ext (hp i)⟩

variable [Fintype ι]

def collect (L : Family ι) : Parts L →ₗ[ℝ] State L where
  toFun x := ∑ i, (x i).val
  map_add' x y := by
    change ∑ i, ((x i).val + (y i).val) = ∑ i, (x i).val + ∑ i, (y i).val
    rw [Finset.sum_add_distrib]
  map_smul' r x := by
    change ∑ i, r • (x i).val = r • ∑ i, (x i).val
    rw [Finset.smul_sum]

theorem collect_separate (L : Family ι) (x : VectorPolys ι) :
    collect L (separate L x) = L.mkQ x := by
  change ∑ i, L.mkQ (x i • mark i) = _
  rw [← map_sum,split_sites]

theorem collect_onto (L : Family ι) : Function.Surjective (collect L) := by
  intro x
  obtain ⟨v,rfl⟩ := L.mkQ_surjective x
  exact ⟨_,collect_separate L v⟩
/-- Attainable histories give exactly the relations, including their labels. -/
theorem relations (L : Family ι) :
    LinearMap.range ((separate L).comp L.subtype) = LinearMap.ker (collect L) := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.comp_apply,collect_separate,← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact v.property
  intro hz
  obtain ⟨v,rfl⟩ := separate_onto L z
  rw [LinearMap.mem_ker,collect_separate,← LinearMap.mem_ker,Submodule.ker_mkQ] at hz
  exact ⟨⟨v,hz⟩,rfl⟩

def relationCount (L : Family ι) := finrank ℝ (LinearMap.ker (collect L))

theorem state_balance (h : Depth N L) :
    loss L + relationCount L = ∑ i, lateness L (mark i) := by
  letI := h.finite
  have e := (collect L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (collect_onto L),finrank_top] at e
  exact e.trans ((finrank_pi_fintype ℝ (M := fun i => ↥(plane L i))).trans
    (Finset.sum_congr rfl fun i _ => plane_size h i))

end Memory

end
end HilbertMetric.PolynomialFrame
