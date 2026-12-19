import GaloisForLFunctions.HilbertMetric.Kernels.BoundedInterpolation

/-!
# Bounded gains of a family of colliding vectors

A bounded change of coordinates moving one square polynomial frame to
another at arbitrarily small nonzero scales exists precisely for inclusion
of their polynomial images. The gains possible on all rows together form
the multiplier algebra. For an embedded algebra of jets carrying the
common shift they recover the algebra itself.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

open Filter Topology

variable [Fintype ι]

theorem product_col {R ν : Type*} [Semiring R] (A : Matrix κ ι R)
    (B : Matrix ι ν R) (j : ν) : (A * B).col j = A *ᵥ B.col j := rfl

theorem solve_columns {ν : Type*} (A : PolyMatrix κ ι) (B : PolyMatrix κ ν) :
    (∃ S, A * S = B) ↔ ∀ j, ∃ x, A *ᵥ x = B.col j := by
  constructor
  · rintro ⟨S,rfl⟩ j
    exact ⟨S.col j,rfl⟩
  · intro h
    choose x hx using h
    refine ⟨Matrix.of (fun i j => x j i),?_⟩
    apply Matrix.ext
    intro i j
    exact congrFun (hx j) i

/-- Can the rows of one matrix be carried simultaneously to the rows of
another by one bounded change of coordinates at each scale? -/
def Transforms (A B : PolyMatrix ι ι) :=
  ∃ c : ℝ, ∃ᶠ t in 𝓝[≠] (0:ℝ), ∃ S : Matrix ι ι ℝ,
    (∀ i j, |S i j| ≤ c) ∧ atScale t A * S = atScale t B

theorem polynomial_transform (A S : PolyMatrix ι ι) : Transforms A (A*S) := by
  obtain ⟨c,hc⟩ := bounded (fun u : ι × ι => S u.1 u.2)
  refine ⟨c,hc.frequently.mono fun t ht => ⟨atScale t S,fun i j => ht (i,j),?_⟩⟩
  exact Matrix.map_mul.symm

variable [DecidableEq ι]

theorem bounded_transform {A B : PolyMatrix ι ι} {d : ℕ} (hd : A.det = X^d) :
    Transforms A B ↔ ∃ S, A * S = B := by
  constructor
  · rintro ⟨c,hc⟩
    apply (solve_columns _ _).mpr
    intro j
    apply (fits_iff hd _).mp
    refine ⟨c,hc.mono ?_⟩
    rintro t ⟨S,hs,he⟩
    exact ⟨S.col j,fun i => hs i j,congrArg (fun Z => Matrix.col Z j) he⟩
  · rintro ⟨S,rfl⟩
    exact polynomial_transform _ _

theorem cols_mem {A : PolyMatrix ι ι} {L : Family ι} (ha : Represents A L) (j : ι) :
    A.col j ∈ L := (ha _).mpr ⟨_,mulVec_single_one _ j⟩

theorem inclusion {L H : Family ι} {d : ℕ} {A B : PolyMatrix ι ι}
    (ha : Represents A L) (hb : Represents B H) (hd : A.det = X^d) :
    Transforms A B ↔ H ≤ L := by
  rw [bounded_transform hd]
  constructor
  · rintro ⟨S,rfl⟩ v hv
    obtain ⟨x,rfl⟩ := (hb v).mp hv
    exact (ha _).mpr ⟨S *ᵥ x,mulVec_mulVec _ _ _⟩
  · intro h
    exact (solve_columns _ _).mpr fun j => (ha _).mp (h (cols_mem hb j))

/-- Each gain is prescribed on its own labelled row. The single right
matrix must realize all gains at the same time. -/
def Gains (M : PolyMatrix ι ι) (b : VectorPolys ι) :=
  Transforms M (diagonal b * M)

theorem gains_at (M : PolyMatrix ι ι) (b : VectorPolys ι) :
    Gains M b ↔ ∃ c : ℝ, ∃ᶠ t in 𝓝[≠] (0:ℝ), ∃ S : Matrix ι ι ℝ,
      (∀ i j, |S i j| ≤ c) ∧ ∀ i j, (atScale t M * S) i j =
        eval t (b i) * atScale t M i j := by
  have he (t : ℝ) (i j : ι) :
      atScale t (diagonal b * M) i j = eval t (b i) * atScale t M i j := by
    unfold atScale
    rw [Matrix.map_apply,diagonal_mul]
    exact eval_mul
  simp only [Gains,Transforms,← he,Matrix.ext_iff]

theorem stabilizer {M : PolyMatrix ι ι} {L : Family ι} {d : ℕ}
    (hm : Represents M L) (hd : M.det = X^d) (b : VectorPolys ι) :
    Gains M b ↔ ∀ x ∈ L, b*x ∈ L := by
  have he (x : VectorPolys ι) : diagonal b *ᵥ x = b*x := by
    funext i
    simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]
  rw [Gains,bounded_transform hd]
  constructor
  · rintro ⟨S,hs⟩ x hx
    obtain ⟨y,rfl⟩ := (hm x).mp hx
    apply (hm _).mpr
    exact ⟨S *ᵥ y,by rw [mulVec_mulVec,hs,← mulVec_mulVec,he]⟩
  · intro h
    apply (solve_columns _ _).mpr
    intro j
    rw [product_col,he]
    exact (hm _).mp (h _ (cols_mem hm j))

/-- The same square frame recovers the law by bounded interpolants and by
bounded simultaneous gains. Its determinant records the missing dimension. -/
theorem realization (A : Subalgebra ℝ (Orders ι N)) (ha : ∀ u, (fun _ : ι => u) ∈ A) :
    let M := frame N (liftLaw A)
    loss (liftLaw A) + finrank ℝ A = Fintype.card ι * N ∧
    (∀ t, (atScale t M).det = t ^ loss (liftLaw A)) ∧
    (∀ b, Fits M b ↔ cut N b ∈ A) ∧
    (∀ b, Gains M b ↔ cut N b ∈ A) := by
  have h := lift_depth A ha
  refine ⟨lift_loss A ha,frame_det_at h,fun b => (reads h b).trans (lifted A _),?_⟩
  intro b
  rw [stabilizer (represents h) (frame_det h)]
  constructor
  · intro hb
    have h1 : (1:VectorPolys ι) ∈ liftLaw A := by rw [lifted,map_one];exact A.one_mem
    simpa only [mul_one,lifted] using hb 1 h1
  · intro hb x hx
    rw [lifted,map_mul]
    exact A.mul_mem hb hx

end
end HilbertMetric.PolynomialFrame
