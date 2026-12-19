import GaloisForLFunctions.HilbertMetric.Kernels.OneMissingSite

/-!
# The root with every proper observation prescribed

The largest compatible law is the intersection of the inverse images
of the one-site deletions. Its image in the state space is precisely
the common intersection of all cyclic input spaces.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n r : ℕ} {i : ι}

def Same (L H : Family ι) := ∀ i, outside i L = outside i H

def compatible (L : Family ι) : Family ι where
  carrier := {x | ∀ i : ι, subset (apart i) x ∈ outside i L}
  zero_mem' i := by rw [map_zero];exact Submodule.zero_mem _
  add_mem' {x y} hx hy i := by rw [map_add];exact Submodule.add_mem _ (hx i) (hy i)
  smul_mem' c _ hx i := by rw [map_smul];exact Submodule.smul_mem _ _ (hx i)

theorem compatible_depth (h : Depth N L) : Depth N (compatible L) := by
  refine ⟨fun p v hv i => ?_,fun v i => ?_⟩
  · exact (onSites_depth h (apart i)).1 p (subset (apart i) v) (hv i)
  exact (onSites_depth h (apart i)).2 (subset (apart i) v)

theorem below_compatible (L : Family ι) : L ≤ compatible L :=
  fun v hv _ => ⟨v,hv,rfl⟩

theorem same_root (L : Family ι) : Same L (compatible L) := by
  intro i
  refine le_antisymm (outside_mono i (below_compatible L)) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact hx i

theorem same_iff (L H : Family ι) : Same L H ↔ compatible L = compatible H := by
  constructor
  · intro e
    ext x
    change (∀ i, subset (apart i) x ∈ outside i L) ↔ ∀ i, subset (apart i) x ∈ outside i H
    exact forall_congr' fun i => by rw [e i]
  intro e i
  exact ((same_root L i).trans (congrArg (outside i) e)).trans (same_root H i).symm

theorem in_compatible (L : Family ι) (x : VectorPolys ι) :
    x ∈ compatible L ↔ L.mkQ x ∈ ⨅ i, Memory.plane L i := by
  rw [Submodule.mem_iInf]
  apply forall_congr'
  intro i
  rw [← apart_kernel,LinearMap.mem_ker]
  change subset (apart i) x ∈ outside i L ↔
    (outside i L).mkQ (subset (apart i) x) = 0
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]

theorem hidden (L : Family ι) :
    (compatible L).map L.mkQ = ⨅ i, Memory.plane L i := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (in_compatible L x).mp hx
  intro hy
  obtain ⟨x,rfl⟩ := L.mkQ_surjective y
  exact ⟨x,(in_compatible L x).mpr hy,rfl⟩

theorem all_proper (e : Same L H) (S : Finset ι) (hS : S ≠ Finset.univ) :
    onSites L S = onSites H S := by
  have hi : ∃ i, i ∉ S := by
    by_contra! he
    exact hS (Finset.eq_univ_of_forall he)
  obtain ⟨i,hi⟩ := hi
  have f {U V : Family ι} (h : outside i U ≤ outside i V) : onSites U S ≤ onSites V S := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,p,rfl⟩ := (relative i V U).mp h _ hx
    refine ⟨y,hy,?_⟩
    funext j
    have hn : i ≠ j.val := fun he => hi (he.symm ▸ j.property)
    change y j.val = y j.val + p * mark i j.val
    rw [mark_at,if_neg hn,mul_zero,add_zero]
  exact le_antisymm (f (e i).le) (f (e i).ge)
end Deletion

end
end HilbertMetric.PolynomialFrame
