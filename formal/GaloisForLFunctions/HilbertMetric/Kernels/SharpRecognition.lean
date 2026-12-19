import GaloisForLFunctions.HilbertMetric.Kernels.SystemRecognition
import GaloisForLFunctions.HilbertMetric.Kernels.FreePortCount

/-!
# Recognition at the controllability index

At the first full rank every matching device contains a canonical
isometric copy of the states. One more distinct control fixes the
dynamics on the copy, with no bound on any competing device.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}
  {M : Type*} [AddCommGroup M] [Module ℝ M]
  {d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} {U : End ℝ (M × (ι → ℝ))} {S : Finset ℝ}

theorem paired_image (h : Depth N L) (u : Matches N L U S) :
    Submodule.span ℝ (Prod.fst '' paired h U S) = seen h S := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,⟨t,ht,a,he,_⟩,rfl⟩
    rw [← he]
    exact visible h ht _
  rw [seen_le]
  intro t ht a
  obtain ⟨y,hy⟩ := u t ht a
  exact Submodule.subset_span ⟨(response h t a,y),⟨t,ht,a,rfl,hy⟩,rfl⟩

theorem copy_at_index (h : Depth N L) (u : Matches N L U S) (e : Preserves d U)
    (hd : ∀ y, d y y = 0 → y = 0) (hs : Admissible S) (hn : horizon h ≤ S.card) :
    ∃ f : State L →ₗ[ℝ] M,
      (∀ x y, scalar h x y = d (f x) (f y)) ∧
      ∀ p ∈ paired h U S, f p.1 = p.2 :=
  paired_map ((paired_image h u).trans ((seen_iff h S).mpr hn)) hd (same_pairings h e hs)

theorem identify_at_index (h : Depth N L) (e : Preserves d U)
    (hd : ∀ y, d y y = 0 → y = 0) (hs : Admissible S) (hn : horizon h < S.card) :
    Matches N L U S ↔ ∃ f, Carries h d U f := by
  constructor
  · intro u
    obtain ⟨f,hf,hp⟩ := copy_at_index h u e hd hs hn.le
    have hi : Submodule.span ℝ (incoming h S) = ⊤ :=
      (trials_full h (Finset.card_pos.mp (Nat.zero_lt_of_lt hn))).mpr hn
    refine ⟨f,hf,LinearMap.ext_on hi ?_⟩
    rintro _ ⟨t,ht,a,rfl⟩
    obtain ⟨y,hy⟩ := u t ht a
    have eq : f (response h t a) = y := hp (_,y) ⟨t,ht,a,rfl,hy⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,transfer]
    change U (f (t • response h t a),a) =
      (f (response h t a),(atScale t (frame N L))ᵀ *ᵥ a)
    rw [map_smul,eq,hy]
  · rintro ⟨f,hf⟩
    exact fun t _ a => ⟨_,hf.agrees t a⟩

end Memory

end
end HilbertMetric.PolynomialFrame
