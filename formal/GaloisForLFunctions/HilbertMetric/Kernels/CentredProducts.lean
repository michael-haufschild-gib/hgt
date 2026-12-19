import GaloisForLFunctions.HilbertMetric.Kernels.DeletionTree

/-!
# Vanishing of products relative to a single reading

Fix a reference site o and take two compatible signals, each zero
at o. Their product belongs to every joint algebra with the given
proper records. For a general compatible algebra this is the square
of its augmentation ideal at o, not a product in the ambient space
of independent signals.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n r : ℕ} {i : ι}

/-- Multiplying a compatible signal by a law element vanishing at o
gives a law element. Correct the compatible signal only at o. -/
theorem vanishing_factor (h : Depth N L) (a : AlgebraMetric (metric N L)) (o : ι)
    {x y : VectorPolys ι} (hx : x ∈ L) (ho : x o = 0) (hy : y ∈ compatible L) :
    x*y ∈ L := by
  obtain ⟨z,hz,p,rfl⟩ := (relative _ _ _).mp (same_root L o).ge y hy
  rw [mul_add,isolate_multiple,ho,zero_smul,smul_zero,add_zero]
  exact ((algebra_metric h).mp a).2 x hx z hz

/-- At least three sites permit disjoint corrections away from o. -/
theorem relative_product (h : Depth N L) (a : AlgebraMetric (metric N L))
    {o j k : ι} (hj : o ≠ j) (hk : o ≠ k) (hjk : j ≠ k)
    {x y : VectorPolys ι} (hx : x ∈ compatible L) (hy : y ∈ compatible L)
    (hxo : x o = 0) (hyo : y o = 0) : x*y ∈ L := by
  obtain ⟨u,hu,p,rfl⟩ := (relative _ _ _).mp (same_root L j).ge x hx
  obtain ⟨v,hv,q,rfl⟩ := (relative _ _ _).mp (same_root L k).ge y hy
  rw [Pi.add_apply,Pi.smul_apply,mark_at,if_neg hj.symm,smul_zero,add_zero] at hxo
  rw [Pi.add_apply,Pi.smul_apply,mark_at,if_neg hk.symm,smul_zero,add_zero] at hyo
  have hp : p • mark j ∈ compatible L := by
    simpa only [add_sub_cancel_left] using (compatible L).sub_mem hx (below_compatible L hu)
  rw [add_mul,mul_add (p • mark j),isolate_multiple,Pi.smul_apply,mark_at,if_neg hjk,
    smul_zero,zero_smul,smul_zero,add_zero,mul_comm (p • mark j)]
  exact L.add_mem (vanishing_factor h a _ hu hxo hy) (vanishing_factor h a _ hv hyo hp)

/-- The square of the augmentation ideal lies in every joint law. -/
theorem square_forced (h : Depth N L) (a : AlgebraMetric (metric N L))
    (hc : 3 ≤ Fintype.card ι) {o : ι} {x y : VectorPolys ι}
    (hx : x ∈ compatible L) (hy : y ∈ compatible L)
    (hxo : x o = 0) (hyo : y o = 0) : x*y ∈ L := by
  have hd : (apart o).card = Fintype.card ι - 1 := by
    rw [apart,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  obtain ⟨j,hj,k,hko,hjk⟩ := Finset.one_lt_card.mp (show 1 < (apart o).card by omega)
  exact relative_product h a (Finset.mem_erase.mp hj).1.symm
    (Finset.mem_erase.mp hko).1.symm hjk hx hy hxo hyo

/-- Conversely, closure under multiplication becomes automatic once
the diagonal and these centered products are included. -/
theorem square_sufficient (h : Depth N L) (o : ι)
    (hu : (1 : VectorPolys ι) ∈ L)
    (hs : ∀ x ∈ L, ∀ y ∈ L, x o = 0 → y o = 0 → x*y ∈ L) :
    AlgebraMetric (metric N L) := by
  refine (algebra_metric h).mpr ⟨hu,fun x hx y hy => ?_⟩
  have he (b : VectorPolys ι) : (b - b o • (1 : VectorPolys ι)) o = 0 := by
    rw [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,sub_self]
  have e := hs _ (L.sub_mem hx (h.1 (x o) _ hu)) _ (L.sub_mem hy (h.1 (y o) _ hu))
    (he x) (he y)
  have f := L.add_mem (L.add_mem e (h.1 (x o) y hy))
    (h.1 (y o) _ (L.sub_mem hx (h.1 (x o) _ hu)))
  convert f using 1
  funext i
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
  ring

end Deletion

end
end HilbertMetric.PolynomialFrame
