import GaloisForLFunctions.HilbertMetric.Kernels.InterpolateUpdates

/-!
# The space of all minimal updates in measured coordinates

Fix one completion. The remaining updates are parametrized without
redundancy by the isometries of the orthogonal complement of the
observed inputs. This describes a space of solutions to the experiment.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι} {S : Finset ℝ}

def specified (h : Depth N L) (S : Finset ℝ) : Submodule ℝ (seen h S × (ι → ℝ)) :=
  Submodule.span ℝ {x | ∃ t : S, ∃ a, source h t a = x}

def freePorts (h : Depth N L) (S : Finset ℝ) :=
  (finiteForm h S).orthogonal (specified h S)

def Solutions (h : Depth N L) (S : Finset ℝ) :=
  {U : End ℝ (seen h S × (ι → ℝ)) // Fits h S U}

omit [Fintype ι] [DecidableEq ι] in
theorem specified_image (h : Depth N L) (S : Finset ℝ) :
    (specified h S).map (includePorts h S) = trials h S := by
  rw [specified,Submodule.map_span,trials]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨t,a,rfl⟩,rfl⟩
    exact ⟨_,t.property,a,rfl⟩
  rintro ⟨t,ht,a,rfl⟩
  exact ⟨_,⟨⟨t,ht⟩,a,rfl⟩,rfl⟩

omit [DecidableEq ι] in
theorem specified_size (h : Depth N L) (hs : S.Nonempty) :
    finrank ℝ (specified h S) = finrank ℝ (reach h (S.card-1)) + Fintype.card ι := by
  rw [← trials_size h hs,← specified_image]
  exact (Submodule.equivMapOfInjective _ (include_injective h S) _).finrank_eq

variable {h : Depth N L} {U : End ℝ (seen h S × (ι → ℝ))}

theorem Fits.compare (hu : Fits h S U) (V : End ℝ (seen h S × (ι → ℝ))) :
    Fits h S V ↔ Keeps (finiteForm h S) V ∧ ∀ x ∈ specified h S, V x = U x := by
  refine ⟨fun hv => ⟨hv.1,?_⟩,fun ⟨he,hg⟩ => ⟨he,?_⟩⟩
  · have hle : specified h S ≤ LinearMap.ker (V-U) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,a,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,hv.2,hu.2,sub_self]
    intro x hx
    exact sub_eq_zero.mp (show V x-U x=0 from hle hx)
  · exact fun t a => (hg _ (Submodule.subset_span ⟨t,a,rfl⟩)).trans (hu.2 t a)

def possibilities (hu : Fits h S U) : Solutions h S ≃
    Motion (V := ↥(freePorts h S)) ((finiteForm h S).restrict (freePorts h S)) := by
  letI := h.finite
  refine Equiv.trans (β := Extensions (finiteForm h S) (specified h S) U) ?_
    (choices (port_symm h S) (port_definite h S) (specified h S) hu.1)
  exact
    { toFun := fun V => ⟨V.val,(hu.compare _).mp V.property⟩
      invFun := fun V => ⟨V.val,(hu.compare _).mpr V.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Memory

end
end HilbertMetric.PolynomialFrame
