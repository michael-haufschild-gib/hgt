import GaloisForLFunctions.HilbertMetric.Kernels.MeasuredPorts

/-!
# Interpolating the observed feedback data

The part of the update fixed by the observations is a partial
isometry. Complete it in the observed space itself. This gives a
reversible interpolant without introducing any extra states.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι} {S : Finset ℝ}

def point (h : Depth N L) (t : S) (a : ι → ℝ) : seen h S :=
  ⟨response h t.val a,visible h t.property a⟩

def source (h : Depth N L) (t : S) (a : ι → ℝ) : seen h S × (ι → ℝ) :=
  (t.val • point h t a,a)

def target (h : Depth N L) (t : S) (a : ι → ℝ) : seen h S × (ι → ℝ) :=
  (point h t a,(atScale t.val (frame N L))ᵀ *ᵥ a)

def requirements (h : Depth N L) (S : Finset ℝ) :
    Set ((seen h S × (ι → ℝ)) × (seen h S × (ι → ℝ))) :=
  {p | ∃ t : S, ∃ a, (source h t a,target h t a) = p}

def Fits (h : Depth N L) (S : Finset ℝ) (U : End ℝ (seen h S × (ι → ℝ))) :=
  Keeps (finiteForm h S) U ∧ ∀ t : S, ∀ a, U (source h t a) = target h t a

theorem port_transfer (h : Depth N L) (t : S) (a : ι → ℝ) :
    tick h (includePorts h S (source h t a)) = includePorts h S (target h t a) :=
  transfer h t.val a

theorem compatible (h : Depth N L) (S : Finset ℝ)
    (p) (hp : p ∈ requirements h S) (q) (hq : q ∈ requirements h S) :
    finiteForm h S p.1 q.1 = finiteForm h S p.2 q.2 := by
  obtain ⟨t,a,rfl⟩ := hp
  obtain ⟨s,c,rfl⟩ := hq
  change finiteForm h S (source h t a) (source h s c) =
    finiteForm h S (target h t a) (target h s c)
  rw [port_value,port_value,← port_transfer,← port_transfer,conserves]

theorem interpolate (h : Depth N L) (S : Finset ℝ) :
    ∃ U, Fits h S U := by
  letI := h.finite
  obtain ⟨U,hu,he⟩ := complete (port_symm h S) (port_definite h S) (compatible h S)
  exact ⟨U,hu,fun t a => he _ ⟨t,a,rfl⟩⟩

variable {h : Depth N L} {U : End ℝ (seen h S × (ι → ℝ))}

theorem Fits.matches (e : Fits h S U) : Matches N L U S :=
  fun t ht a => ⟨point h ⟨t,ht⟩ a,e.2 _ _⟩

theorem Fits.preserves (e : Fits h S U) : Preserves (storedForm h S) U := e.1

theorem Fits.bijective (e : Fits h S U) : Function.Bijective U := by
  letI := h.finite
  exact e.1.bijective (port_definite _ _)

end Memory

end
end HilbertMetric.PolynomialFrame
