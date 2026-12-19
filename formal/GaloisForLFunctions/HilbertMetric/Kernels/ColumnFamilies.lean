import GaloisForLFunctions.HilbertMetric.Kernels.NormalizedFrame

/-!
# Polynomial images of families

A polynomial matrix sends a sum of families to the sum of their
images. Its column family contains every sufficiently delayed vector
exactly when a polynomial right factor realizes that delay.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] {A B U : PolyMatrix ι ι} {L H : Family ι}

def send (A : PolyMatrix ι ι) (L : Family ι) : Family ι :=
  L.map (A.mulVecLin.restrictScalars ℝ)

def columns (A : PolyMatrix ι ι) := send A ⊤

theorem in_send (A : PolyMatrix ι ι) (L : Family ι) (x : VectorPolys ι) :
    x ∈ send A L ↔ ∃ y ∈ L, A *ᵥ y = x := Iff.rfl

theorem column_family (A : PolyMatrix ι ι) : Represents A (columns A) := by
  intro x
  rw [columns,in_send]
  exact ⟨fun ⟨y,_,e⟩ => ⟨y,e⟩,fun ⟨y,e⟩ => ⟨y,trivial,e⟩⟩

theorem Represents.columns_eq (h : Represents A L) : columns A = L :=
  Submodule.ext fun x => (column_family A x).trans (h x).symm

theorem send_iSup (A : PolyMatrix ι ι) (L : κ → Family ι) :
    send A (⨆ i, L i) = ⨆ i, send A (L i) := Submodule.map_iSup _ _

theorem send_mul (A B : PolyMatrix ι ι) (L : Family ι) :
    send A (send B L) = send (A*B) L := by
  apply Submodule.ext
  intro x
  simp only [in_send]
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,(mulVec_mulVec _ _ _).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,mulVec_mulVec _ _ _⟩

theorem send_columns (A B : PolyMatrix ι ι) :
    send A (columns B) = columns (A * B) := send_mul _ _ _

theorem columns_stable (A : PolyMatrix ι ι) (p : ℝ[X]) (x : VectorPolys ι)
    (hx : x ∈ columns A) : p • x ∈ columns A := by
  obtain ⟨v,rfl⟩ := (column_family _ _).mp hx
  exact (column_family _ _).mpr ⟨p • v,mulVec_smul _ _ _⟩

theorem stable_sum (M : κ → PolyMatrix ι ι) (p : ℝ[X]) (x : VectorPolys ι)
    (hx : x ∈ ⨆ i, columns (M i)) : p • x ∈ ⨆ i, columns (M i) := by
  refine Submodule.iSup_induction (motive := fun y => p • y ∈ ⨆ i, columns (M i)) _ hx ?_ ?_ ?_
  · intro i y hy
    exact Submodule.mem_iSup_of_mem i (columns_stable (M i) p y hy)
  · rw [smul_zero];exact Submodule.zero_mem _
  · intro y z hy hz
    rw [smul_add]
    exact Submodule.add_mem _ hy hz

variable [DecidableEq ι]

theorem columns_depth (he : A * B = (X:ℝ[X])^N • (1:PolyMatrix ι ι)) :
    Depth N (columns A) := by
  refine ⟨columns_stable A,fun v => (column_family _ _).mpr ⟨B *ᵥ v,?_⟩⟩
  rw [mulVec_mulVec,he,smul_mulVec,one_mulVec]

theorem Based.cancel (a : Based A) (h : A * B = A * U) : B = U := by
  apply scale_ext
  intro t ht
  exact (a.quotient rfl ht).trans (a.quotient h.symm ht).symm

theorem Based.eq_columns (a : Based A) (b : Based B) (he : columns A = columns B) : A = B :=
  a.unique b (column_family A) (he.symm ▸ column_family B)

theorem frame_columns (h : Depth N L) : columns (frame N L) = L := (represents h).columns_eq

theorem columns_basis (a : Based A) (h : Depth N (columns A)) :
    frame N (columns A) = A := (a.canonical (column_family A) h).symm

end
end HilbertMetric.PolynomialFrame
