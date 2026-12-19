import GaloisForLFunctions.HilbertMetric.Kernels.UniqueMinimalClasses
import GaloisForLFunctions.HilbertMetric.Kernels.CompletionThreshold

/-!
# Extending the data to one more setting

If a minimal interpolant also matches the original system at one
new admissible setting, the measured rank has stopped growing.
The same interpolant then reproduces every real setting.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι} {S : Finset ℝ}

variable {h : Depth N L} {V : End ℝ (seen h S × (ι → ℝ))}

theorem admissible_subset {t : ℝ} (hs : Admissible (insert t S)) : Admissible S :=
  fun x hx y hy => hs x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)

theorem extra_forces_full (hv : Fits h S V) {t : ℝ} (ht : t ∉ S)
    (hs : Admissible (insert t S)) (he : Matches N L V (insert t S)) :
    horizon h ≤ S.card := by
  letI := h.finite
  have hle := rank_floor h he hv.preserves (stored_definite h S) hs
  apply (plateau h ht hs).mp
  rw [rank_seen h (admissible_subset hs)]
  refine le_antisymm ?_ hle
  rw [rank_seen h hs]
  apply Submodule.finrank_mono
  rw [seen_le]
  exact fun _ hu a => visible h (Finset.mem_insert_of_mem hu) a

theorem extra_carries (hv : Fits h S V) {t : ℝ} (ht : t ∉ S)
    (hs : Admissible (insert t S)) (he : Matches N L V (insert t S)) :
    ∃ f, Carries h (storedForm h S) V f := by
  have hn := extra_forces_full hv ht hs he
  have hl : horizon h < (insert t S).card := by
    rw [Finset.card_insert_of_notMem ht]
    exact Nat.lt_succ_of_le hn
  exact (identify_at_index h hv.preserves (stored_definite h S) hs hl).mp he

theorem extra_forces_all (hv : Fits h S V) {t : ℝ} (ht : t ∉ S)
    (hs : Admissible (insert t S)) (he : Matches N L V (insert t S)) (T : Finset ℝ) :
    Matches N L V T := by
  obtain ⟨f,hf⟩ := extra_carries hv ht hs he
  exact fun s _ a => ⟨_,hf.agrees s a⟩

theorem realizes_all (e : Realizes h S (scalar h) (tick h) V) (T : Finset ℝ) :
    Matches N L V T := by
  obtain ⟨f,hf,_,he⟩ := e
  intro s _ a
  obtain ⟨x,hx⟩ := hf.2 (response h s a)
  have hp := he (s • x,a)
  change tick h (f (s • x),a) = _ at hp
  rw [map_smul,hx,transfer] at hp
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  exact ⟨x,Prod.ext (hf.1 (h₁.symm.trans hx.symm)) h₂.symm⟩

end Memory

end
end HilbertMetric.PolynomialFrame
