import GaloisForLFunctions.HilbertMetric.Kernels.FormReflection

/-!
# Isometric completion of a relation with fixed pairings

For a partial assignment preserving pairings, reflect one wrong image
onto its required value. This fixes the whole subspace already assigned
correctly. A map of maximal agreement therefore completes all pairs.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {P : Set (V × V)}

def agreesOn (P : Set (V × V)) (f : End ℝ V) : Submodule ℝ V :=
  (Submodule.span ℝ P).comap ((LinearMap.id : End ℝ V).prod f)

theorem in_agreement (P : Set (V × V)) (f : End ℝ V) (x : V) :
    x ∈ agreesOn P f ↔ (x,f x) ∈ Submodule.span ℝ P := Iff.rfl

theorem improve (hs : ∀ x y, b x y = b y x) (hd : ∀ x, b x x = 0 → x = 0)
    (hp : ∀ x ∈ P, ∀ y ∈ P, b x.1 y.1 = b x.2 y.2) {f : End ℝ V} (hf : Keeps b f)
    {x y : V} (hxy : (x,y) ∈ P) (hne : f x ≠ y) :
    ∃ g, Keeps b g ∧ agreesOn P f < agreesOn P g := by
  let g := (reflectIn b (f x-y)).comp f
  have hv : b (f x-y) (f x-y) ≠ 0 := fun e => hne (sub_eq_zero.mp (hd _ e))
  have he : g x = y := reflect_match hs hd hne ((hf _ _).trans (hp _ hxy _ hxy))
  refine ⟨g,fun w z => (reflect_keeps hs hv (f w) (f z)).trans (hf w z),?_⟩
  refine lt_of_le_not_ge ?_ ?_
  · intro w hw
    have hw' := (in_agreement P f w).mp hw
    have hz : b (f x-y) (f w) = 0 := by
      rw [map_sub,LinearMap.sub_apply,hf x w,sub_eq_zero]
      exact paired_span hp (Submodule.subset_span hxy) hw'
    rw [in_agreement,show g w = f w from reflect_fix hz]
    exact hw'
  intro hle
  have hx : x ∈ agreesOn P g := by
    rw [in_agreement,he]
    exact Submodule.subset_span hxy
  exact hne (paired_function hd hp (hle hx) (Submodule.subset_span hxy))

theorem complete [FiniteDimensional ℝ V]
    (hs : ∀ x y, b x y = b y x) (hd : ∀ x, b x x = 0 → x = 0)
    (hp : ∀ x ∈ P, ∀ y ∈ P, b x.1 y.1 = b x.2 y.2) :
    ∃ f : End ℝ V, Keeps b f ∧ ∀ p ∈ P, f p.1 = p.2 := by
  classical
  let R := fun n : ℕ => ∃ f, Keeps b f ∧ finrank ℝ (agreesOn P f) = n
  have hr : R (finrank ℝ (agreesOn P LinearMap.id)) := ⟨LinearMap.id,fun _ _ => rfl,rfl⟩
  have hm := Nat.findGreatest_spec (Submodule.finrank_le _) hr
  obtain ⟨f,hf,he⟩ := hm
  refine ⟨f,hf,?_⟩
  rintro ⟨x,y⟩ hxy
  by_contra hne
  obtain ⟨g,hg,hlt⟩ := improve hs hd hp hf hxy hne
  have hgr : R (finrank ℝ (agreesOn P g)) := ⟨g,hg,rfl⟩
  have hle := Nat.le_findGreatest (Submodule.finrank_le _) hgr
  rw [← he] at hle
  exact (not_lt.mpr hle) (Submodule.finrank_lt_finrank_of_lt hlt)

end Memory

end
end HilbertMetric.PolynomialFrame
