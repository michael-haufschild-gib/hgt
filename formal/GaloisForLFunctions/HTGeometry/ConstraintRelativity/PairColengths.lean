import GaloisForLFunctions.HTGeometry.ConstraintRelativity.PolynomialContacts
import GaloisForLFunctions.HilbertMetric.Kernels.AllDeletions
import GaloisForLFunctions.HilbertMetric.Kernels.ProductMetric

/-!
# Principal colengths on three polynomial branches

A projected pair of contact X^m loses m scalar coordinates. This
depends only on the prescribed pair image.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

open Polynomial HilbertMetric.PolynomialFrame HilbertMetric.PolynomialFrame.Memory
namespace Contacts
variable {N k h t : ℕ} {r s : ℝ[X]} {I J : Ideal ℝ[X]}

open HilbertMetric.PolynomialFrame.Deletion
variable {S : Finset (Fin 3)} {i j : Fin 3}
theorem algebra (g : good N k I r) : AlgebraMetric (metric (N+k+N) (family g)) :=
  (algebra_metric (depth g)).mpr ⟨(law g).one_mem,fun _ hx _ hy => (law g).mul_mem hx hy⟩

def edge (S : Finset (Fin 3)) (i j : S) : VectorPolys S →ₗ[ℝ] ℝ[X] where
  toFun x := x j - x i
  map_add' x y := by simp only [Pi.add_apply];abel
  map_smul' a x := by rw [Pi.smul_apply,Pi.smul_apply,smul_sub];rfl

theorem edge_onto {i j : S} (h : i ≠ j) : Function.Surjective (edge S i j) := by
  intro p
  refine ⟨fun l => if l = j then p else 0,?_⟩
  change (if j = j then p else 0) - (if i = j then p else 0) = p
  rw [if_pos rfl,if_neg h,sub_zero]

def contact (S : Finset (Fin 3)) (i j : S) (N : ℕ) :=
  (AdjoinRoot.mkₐ (X^N:ℝ[X])).toLinearMap.comp (edge S i j)

theorem pair_image (g : good N k I r) (hi : i ∈ S) (hj : j ∈ S)
    (hs : ∀ l ∈ S, l = i ∨ l = j)
    (hp : ∀ x y, projected (law g) i j x y ↔ X^t ∣ y-x) :
    onSites (family g) S = LinearMap.ker (contact S ⟨i,hi⟩ ⟨j,hj⟩ t) := by
  ext x
  rw [LinearMap.mem_ker]
  change _ ↔ AdjoinRoot.mk _ (x ⟨j,hj⟩ - x ⟨i,hi⟩) = 0
  rw [AdjoinRoot.mk_eq_zero,← hp]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,rfl,rfl⟩
  rintro ⟨y,hy,he,hf⟩
  refine ⟨y,hy,?_⟩
  funext l
  rcases l with ⟨l,hl⟩
  rcases hs l hl with rfl|rfl
  · exact he
  exact hf

theorem pair_size {i j : S} (h : i ≠ j) (t : ℕ) :
    loss (LinearMap.ker (contact S i j t)) = t := by
  have ht : Function.Surjective (contact S i j t) :=
    AdjoinRoot.mk_surjective.comp (edge_onto h)
  rw [loss,((contact S i j t).quotKerEquivOfSurjective ht).finrank_eq]
  exact jet_size t

theorem first_two (g : good N k I r) :
    outside 2 (family g) = LinearMap.ker (contact (apart 2) ⟨0,by decide⟩ ⟨1,by decide⟩ N) :=
  pair_image g _ _ (by decide) (pair_first g)

theorem ends (g : good N k I r) :
    outside 1 (family g) = LinearMap.ker (contact (apart 1) ⟨0,by decide⟩ ⟨2,by decide⟩ N) :=
  pair_image g _ _ (by decide) (pair_outer g)

theorem last_two (g : good N k I r) :
    outside 0 (family g) =
      LinearMap.ker (contact (apart 0) ⟨1,by decide⟩ ⟨2,by decide⟩ (N+k)) :=
  pair_image g _ _ (by decide) (by rw [pow_add];exact pair_second g)

theorem fixed (g : good N k I r) (f : good N k J s) : Same (family g) (family f) := by
  intro i
  fin_cases i
  · exact (last_two g).trans (last_two f).symm
  · exact (ends g).trans (ends f).symm
  · exact (first_two g).trans (first_two f).symm

theorem principal (g : good N k I r) :
    loss (outside 2 (family g)) = N ∧ loss (outside 1 (family g)) = N ∧
      loss (outside 0 (family g)) = N+k := by
  rw [first_two,ends,last_two]
  exact ⟨pair_size (by decide) _,pair_size (by decide) _,pair_size (by decide) _⟩

end Contacts

end
end HTGeometry.ConstraintRelativity.ThreeBranches
