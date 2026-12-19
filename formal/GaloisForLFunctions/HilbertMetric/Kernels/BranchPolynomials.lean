import GaloisForLFunctions.HTGeometry.ConstraintRelativity.FilteredSiteAlgebra

/-!
# Polynomial readings at a finite precision

Take the inverse image of a family of jets under reduction modulo Xᴺ.
The missing dimension is exactly the real codimension of the polynomial
family. Keeping polynomial representatives makes evaluation at a real
parameter and multiplication by a common shift available together.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

open HTGeometry.ConstraintRelativity.Detector.Jets

abbrev VectorPolys (ι : Type*) := ι → ℝ[X]
abbrev Family (ι : Type*) := Submodule ℝ (VectorPolys ι)
abbrev Orders (ι : Type*) (N : ℕ) := ι → Jet ℝ N

/-- Arbitrary common polynomial changes act on the readings, and all
changes above the precision are allowed independently. -/
def Depth (N : ℕ) (L : Family ι) : Prop :=
  (∀ (p : ℝ[X]) (v : VectorPolys ι), v ∈ L → p • v ∈ L) ∧
  ∀ v : VectorPolys ι, (X:ℝ[X])^N • v ∈ L

def loss (L : Family ι) := finrank ℝ (VectorPolys ι ⧸ L)

def cut (N : ℕ) : VectorPolys ι →ₐ[ℝ] Orders ι N where
  toFun v i := AdjoinRoot.mk (X^N) (v i)
  map_one' := funext fun _ => map_one _
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  commutes' c := funext fun _ => (AdjoinRoot.mkₐ (X^N:ℝ[X])).commutes c

theorem cut_onto (N : ℕ) : Function.Surjective (cut (ι := ι) N) := by
  intro y
  choose x hx using fun i => AdjoinRoot.mk_surjective (y i)
  exact ⟨x,funext hx⟩

theorem cut_change (N : ℕ) (x : VectorPolys ι) :
    cut N x = 0 ↔ ∃ y : VectorPolys ι, x = (X:ℝ[X])^N • y := by
  constructor
  · intro h
    have hd (i : ι) : (X:ℝ[X])^N ∣ x i := AdjoinRoot.mk_eq_zero.mp (congrFun h i)
    choose y hy using hd
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    funext i
    exact AdjoinRoot.mk_eq_zero.mpr (dvd_mul_right _ (y i))

def jets (N : ℕ) (L : Family ι) := L.map (cut N).toLinearMap

theorem Depth.mem {L : Family ι} (h : Depth N L) (x : VectorPolys ι) :
    cut N x ∈ jets N L ↔ x ∈ L := by
  constructor
  · rintro ⟨y,hy,he⟩
    have hz : cut N (x-y) = 0 := by rw [map_sub,← show cut N y = cut N x from he, sub_self]
    obtain ⟨z,hz'⟩ := (cut_change N _).mp hz
    exact sub_add_cancel x y ▸ L.add_mem (show x-y ∈ L by rw [hz'];exact h.2 z) hy
  · exact fun hx => ⟨x,hx,rfl⟩

/-- Dimension transport between two presentations of the same quotient. -/
def comparison {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (A : Submodule ℝ V) (B : Submodule ℝ W)
    (hf : Function.Surjective f) (he : ∀ v, f v ∈ B ↔ v ∈ A) :
    (V ⧸ A) ≃ₗ[ℝ] W ⧸ B := by
  have h : A = LinearMap.ker (B.mkQ.comp f) := by
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]
    exact Submodule.ext fun x => (he x).symm
  exact (Submodule.quotEquivOfEq _ _ h).trans
    ((B.mkQ.comp f).quotKerEquivOfSurjective (B.mkQ_surjective.comp hf))

def Depth.comparison {L : Family ι} (h : Depth N L) :
    (VectorPolys ι ⧸ L) ≃ₗ[ℝ] Orders ι N ⧸ jets N L :=
  PolynomialFrame.comparison (cut N).toLinearMap L _ (cut_onto N) h.mem

theorem jet_size (N : ℕ) : finrank ℝ (Jet ℝ N) = N := by
  have h : space N (fun _ => (⊤ : Submodule ℝ ℝ)) = ⊤ := top_unique fun _ _ _ _ => trivial
  have hs := space_size N (fun _ => (⊤ : Submodule ℝ ℝ))
  rw [h] at hs
  simpa using hs

theorem Depth.finite [Fintype ι] {L : Family ι} (h : Depth N L) :
    FiniteDimensional ℝ (VectorPolys ι ⧸ L) := by
  letI := finite_jet (D := ℝ) ℝ N
  exact h.comparison.symm.finiteDimensional

theorem Depth.size [Fintype ι] {L : Family ι} (h : Depth N L) :
    loss L + finrank ℝ (jets N L) = Fintype.card ι * N := by
  letI := finite_jet (D := ℝ) ℝ N
  rw [loss,h.comparison.finrank_eq,Submodule.finrank_quotient_add_finrank]
  unfold Orders
  rw [finrank_pi_fintype]
  simp only [jet_size,Finset.sum_const,Finset.card_univ,smul_eq_mul]

/-- The inverse image of an embedded law in polynomial coordinates. -/
def liftLaw (A : Subalgebra ℝ (Orders ι N)) : Family ι :=
  A.toSubmodule.comap (cut N).toLinearMap

theorem lifted (A : Subalgebra ℝ (Orders ι N)) (v : VectorPolys ι) :
    v ∈ liftLaw A ↔ cut N v ∈ A := Iff.rfl

theorem lift_depth (A : Subalgebra ℝ (Orders ι N)) (ha : ∀ u, (fun _ : ι => u) ∈ A) :
    Depth N (liftLaw A) := by
  constructor
  · intro p x hx
    apply (lifted A _).mpr
    have he : p • x = (fun _ : ι => p) * x := rfl
    rw [he,map_mul]
    exact A.mul_mem (ha _) hx
  · intro x
    rw [lifted,(cut_change _ _).mpr ⟨x,rfl⟩]
    exact A.zero_mem

theorem lift_jets (A : Subalgebra ℝ (Orders ι N)) : jets N (liftLaw A) = A.toSubmodule := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · obtain ⟨x,rfl⟩ := cut_onto N y
    intro hx
    exact ⟨x,hx,rfl⟩

theorem lift_loss [Fintype ι] (A : Subalgebra ℝ (Orders ι N)) (ha : ∀ u, (fun _ : ι => u) ∈ A) :
    loss (liftLaw A) + finrank ℝ A = Fintype.card ι * N := by
  have h := (lift_depth A ha).size
  rw [lift_jets] at h
  exact h

end
end HilbertMetric.PolynomialFrame
