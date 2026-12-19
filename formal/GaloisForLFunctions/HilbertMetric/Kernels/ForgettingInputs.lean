import GaloisForLFunctions.HilbertMetric.Kernels.SiteInputs
import GaloisForLFunctions.HilbertMetric.Kernels.OmittedSites

/-!
# Forgetting input subspaces

Restriction of a law is quotient of the state by the sum of all
omitted cyclic subspaces. In particular the cost of adding an isolated
input is the drop in state dimension on deleting its site.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory
variable {L : Family ι}
theorem forget_step (h : Depth N L) (S : Finset ι) (y : State L) :
    Omission.observe L S (advance h y) =
      advance (onSites_depth h S) (Omission.observe L S y) := by
  obtain ⟨v,rfl⟩ := L.mkQ_surjective y
  rfl

theorem forget_input (L : Family ι) (S : Finset ι) (a : ι → ℝ) :
    Omission.observe L S (input L a) = input (onSites L S) (fun j => a j.val) := rfl

variable [Fintype ι] [DecidableEq ι]

theorem forget_kernel (L : Family ι) (S : Finset ι) :
    LinearMap.ker (Omission.observe L S) = ⨆ i : ↥(Sᶜ), plane L i.val := by
  apply le_antisymm
  · rw [Omission.kernel]
    rintro _ ⟨v,rfl⟩
    rw [LinearMap.comp_apply,← split_sites (Omission.put S v),map_sum]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ S
    · rw [Omission.put_at _ hi,zero_smul,map_zero]
      exact Submodule.zero_mem _
    · exact (le_iSup (fun i : ↥(Sᶜ) => plane L i.val) ⟨i,Finset.mem_compl.mpr hi⟩)
        (show L.mkQ (Omission.put S v i • mark i) ∈ plane L i from ⟨_,rfl⟩)
  apply iSup_le
  rintro ⟨i,hi⟩ _ ⟨p,rfl⟩
  rw [LinearMap.mem_ker]
  change (onSites L S).mkQ (subset S (p • mark i)) = 0
  have hz : subset S (p • mark i) = 0 := by
    funext j
    change p * mark i j.val = 0
    have hn : i ≠ j.val := fun e => Finset.mem_compl.mp hi (e.symm ▸ j.property)
    rw [mark_at,if_neg hn,mul_zero]
  rw [hz,map_zero]

def apart (i : ι) : Finset ι := Finset.univ.erase i

theorem apart_kernel (L : Family ι) (i : ι) :
    LinearMap.ker (Omission.observe L (apart i)) = plane L i := by
  rw [forget_kernel]
  have hi (j : ι) : j ∈ (apart i)ᶜ ↔ j = i := by simp [apart]
  apply le_antisymm
  · exact iSup_le fun j => le_of_eq (congrArg (plane L) ((hi j.val).mp j.property))
  exact le_iSup (fun j : ↥((apart i)ᶜ) => plane L j.val) ⟨i,(hi i).mpr rfl⟩

theorem drop_site (h : Depth N L) (i : ι) :
    loss (onSites L (apart i)) + lateness L (mark i) = loss L := by
  letI := h.finite
  have e := (Omission.observe L (apart i)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Omission.onto L _),finrank_top,apart_kernel,plane_size h] at e
  exact e
end Memory

end
end HilbertMetric.PolynomialFrame
