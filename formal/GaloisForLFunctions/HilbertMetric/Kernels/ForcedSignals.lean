import GaloisForLFunctions.HilbertMetric.Kernels.SimultaneousExclusions

/-!
# Positive and negative observations on one common source

Starting with the required response set, close linearly under the
control, adjoining the base of the prescribed height. This produces
an exact feasibility test even for infinitely many required signals
and any finite list of simultaneous exclusions.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable {L H U : Family ι} {o i : ι} {m n r : ℕ}

/-- The least enlargement of the canonical base admitting D. -/
def forced (o : ι) (r : ℕ) (U : Family ι) (D : Set (VectorPolys ι)) : Family ι where
  carrier := {x | ∀ H, Contains o r U H → D ⊆ H → x ∈ H}
  zero_mem' H _ _ := H.zero_mem
  add_mem' hx hy H v e := H.add_mem (hx H v e) (hy H v e)
  smul_mem' c _ hx H v e := H.smul_mem c (hx H v e)

variable {D : Set (VectorPolys ι)}

theorem force_le (v : Contains o r U H) (e : D ⊆ H) : forced o r U D ≤ H :=
  fun _ hx => hx H v e

theorem force_adds (o : ι) (r : ℕ) (U : Family ι) (D : Set (VectorPolys ι)) :
    D ⊆ forced o r U D := fun _ hx _ _ e => e hx

theorem force_contains (o : ι) (r : ℕ) (U : Family ι) (D : Set (VectorPolys ι)) :
    Contains o r U (forced o r U D) :=
  ⟨fun p x hx H v e => v.1 p x (hx H v e),fun _ v _ => v.2.1,
    fun x hx y hy hx' hy' _ v _ => v.2.2.1 x hx y hy hx' hy',
    fun x hx _ v _ => v.2.2.2 x hx⟩

variable [Fintype ι] [DecidableEq ι]

theorem Layer.forces (e : Layer U r L) (hc : 3 ≤ Fintype.card ι) (o : ι) (hd : D ⊆ L) :
    forced o r U D ≤ L := by
  obtain ⟨n,k,_⟩ := e.2.2.2
  have he := e.contains hc o
  obtain ⟨_,hu,hs,ha⟩ := spans o r U
  exact force_le ⟨k.1,he hu,fun x hx y hy x0 y0 => he (hs x hx y hy x0 y0),
    fun x hx => he (ha x hx)⟩ hd

theorem force_below (h : Depth N U) (a : AlgebraMetric (metric N U)) (o : ι) (r : ℕ)
    (hd : D ⊆ U) : forced o r U D ≤ U := by
  obtain ⟨hu,hm⟩ := (algebra_metric h).mp a
  exact force_le ⟨h.1,hu,fun x hx y hy _ _ => hm x hx y hy,fun x hx => h.1 _ x hx⟩ hd

/-- Complete test of all requested positive and negative observations. -/
theorem observations [Fintype κ] (h : Depth N U) (a : AlgebraMetric (metric N U))
    (hc : 3 ≤ Fintype.card ι) (o : ι) (r : ℕ)
    (D : Set (VectorPolys ι)) (w : κ → VectorPolys ι) :
    (∃ L, Layer U r L ∧ D ⊆ L ∧ ∀ j, w j ∉ L) ↔
      D ⊆ U ∧ (∀ i, level i (forced o r U D) = r + level i U) ∧
        ∀ j, w j ∉ forced o r U D := by
  have v := force_contains o r U D
  constructor
  · rintro ⟨L,e,hd,hw⟩
    have hu : D ⊆ U := fun _ hx => e.1 (hd hx)
    exact ⟨hu,(avoid_iff h v (force_below h a o r hu) w).mp ⟨L,e,e.forces hc o hd,hw⟩⟩
  rintro ⟨hu,he⟩
  obtain ⟨L,e,f,hw⟩ := (avoid_iff h v (force_below h a o r hu) w).mpr he
  exact ⟨L,e,fun _ hx => f (force_adds o r U D hx),hw⟩

theorem consequence (h : Depth N U) (a : AlgebraMetric (metric N U))
    (hc : 3 ≤ Fintype.card ι) (o : ι) (hd : ∃ L, Layer U r L ∧ D ⊆ L)
    (x : VectorPolys ι) :
    (∀ L, Layer U r L → D ⊆ L → x ∈ L) ↔ x ∈ forced o r U D := by
  refine ⟨fun e => ?_,fun hx _ f u => f.forces hc o u hx⟩
  obtain ⟨L,k,he⟩ := hd
  have hp := (observations h a hc o r D (fun j : Empty => j.elim)).mp
    ⟨L,k,he,fun j => j.elim⟩
  exact (forced_iff h (force_contains o r U D) (force_below h a o r hp.1) hp.2.1 x).mp
    fun H f g => e H f (fun _ hy => g (force_adds o r U D hy))

end Deletion

end
end HilbertMetric.PolynomialFrame
