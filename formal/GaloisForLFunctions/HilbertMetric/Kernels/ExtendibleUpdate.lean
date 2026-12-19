import GaloisForLFunctions.HilbertMetric.Kernels.OneMoreControl

/-!
# The unique extendible minimal update

A minimal device can continue to one new admissible control precisely
when it is a copy of the original system. At full measured rank this
selects one completion, independently of the new value.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι} {S : Finset ℝ}

variable {h : Depth N L} {V : End ℝ (seen h S × (ι → ℝ))}

theorem realize_copy (hn : horizon h ≤ S.card) {f : State L →ₗ[ℝ] seen h S}
    (hf : Carries h (storedForm h S) V f) :
    Realizes h S (scalar h) (tick h) V := by
  letI := h.finite
  have hi := copy_injective h hf.1
  have ht : finrank ℝ (seen h S) = finrank ℝ (State L) :=
    Submodule.eq_top_iff_finrank_eq.mp ((seen_iff h S).mpr hn)
  have hsur : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    exact Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hi).trans ht.symm)
  let i := LinearEquiv.ofBijective f ⟨hi,hsur⟩
  have he (x : seen h S) : f (i.symm x) = x := i.apply_symm_apply _
  refine ⟨i.symm.toLinearMap,i.symm.bijective,?_,?_⟩
  · intro x y
    change _ = scalar h (i.symm x) (i.symm y)
    rw [hf.1,he,he]
  · rintro ⟨x,a⟩
    have hm := LinearMap.congr_fun hf.2 (i.symm x,a)
    change V (f (i.symm x),a) =
      (f (tick h (i.symm x,a)).1,(tick h (i.symm x,a)).2) at hm
    rw [he] at hm
    refine Prod.ext (hi ?_) ?_
    · change f (tick h (i.symm x,a)).1 = f (i.symm (V (x,a)).1)
      rw [he]
      exact (congrArg Prod.fst hm).symm
    exact (congrArg Prod.snd hm).symm

theorem extra_iff (hv : Fits h S V) {t : ℝ} (ht : t ∉ S)
    (hs : Admissible (insert t S)) :
    Matches N L V (insert t S) ↔ Realizes h S (scalar h) (tick h) V := by
  refine ⟨fun he => ?_,fun e => realizes_all e _⟩
  obtain ⟨_,hf⟩ := extra_carries hv ht hs he
  exact realize_copy (extra_forces_full hv ht hs he) hf

theorem extendible (h : Depth N L) (hs : Admissible S) (hn : horizon h ≤ S.card) :
    ∃! V, Fits h S V ∧ Realizes h S (scalar h) (tick h) V := by
  letI := h.finite
  have hu : Matches N L (tick h) S := fun t _ a => ⟨_,transfer h t a⟩
  exact minimal_unique h hu (conserves h) (fun x => (scalar_definite h x).mp)
    hs ((saturation h hs).mpr hn)

theorem extension_test (h : Depth N L) {t : ℝ} (ht : t ∉ S)
    (hs : Admissible (insert t S)) :
    (∃! V, Fits h S V ∧ Matches N L V (insert t S)) ↔ horizon h ≤ S.card := by
  refine ⟨fun ⟨_,⟨hv,he⟩,_⟩ => extra_forces_full hv ht hs he,fun hn => ?_⟩
  obtain ⟨V,⟨hv,e⟩,hu⟩ := extendible h (admissible_subset hs) hn
  exact ⟨V,⟨hv,realizes_all e _⟩,fun W hw => hu W ⟨hw.1,(extra_iff hw.1 ht hs).mp hw.2⟩⟩

end Memory

end
end HilbertMetric.PolynomialFrame
