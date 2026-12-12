import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Secant

/-! # Regular fibers of the even trace map

For each center, take the determinant of its matrix of divided
differences. It vanishes at all other points of the same fiber.
The degree bound is independent of the matrix dimension. -/

open Matrix Finset MvPolynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
variable {D d : ℕ}

private def fixed (d : ℕ) (A : Mat D) :=
  (C : ℂ →+* Poly d).mapMatrix A

private def letter (H : Mat D) (Z : Fin d → Mat D) := fixed d H + pencil Z

private def entry (A H : Mat D) (Z : Fin d → Mat D) (r : ℕ) (j : Fin d) :=
  ∑ k ∈ range (r+1), trace (fixed d (A^(r-k) * Z j) * letter H Z ^ k)

private def separator (A H : Mat D) (Z : Fin d → Mat D) :=
  (Matrix.of fun (i j : Fin d) => entry A H Z (2*i.val+1) j).det

private theorem power_degree (H : Mat D) (Z : Fin d → Mat D)
    (k : ℕ) (i j : Fin D) : ((letter H Z ^ k) i j).totalDegree ≤ k := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    refine totalDegree_finsetSum_le fun l _ =>
      (totalDegree_mul ..).trans (Nat.add_le_add (ih l) ?_)
    rw [letter,Matrix.add_apply]
    apply (totalDegree_add ..).trans
    rw [fixed,RingHom.mapMatrix_apply,Matrix.map_apply,totalDegree_C]
    exact max_le (Nat.zero_le _) (pencil_degree ..)

private theorem entry_degree (A H : Mat D) (Z : Fin d → Mat D) (r : ℕ) (j : Fin d) :
    (entry A H Z r j).totalDegree ≤ r := by
  apply totalDegree_finsetSum_le
  intro k hk
  apply totalDegree_finsetSum_le
  intro i _
  rw [diag_apply,Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro l _
  apply (totalDegree_mul ..).trans
  rw [fixed,RingHom.mapMatrix_apply,Matrix.map_apply,totalDegree_C,zero_add]
  exact (power_degree H Z k l i).trans (Nat.le_of_lt_succ (mem_range.mp hk))

private theorem separator_degree (A H : Mat D) (Z : Fin d → Mat D) :
    (separator A H Z).totalDegree ≤ d^2 := by
  rw [separator,←Matrix.det_transpose,Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro e _
  rw [←map_intCast (C : ℂ →+* Poly d)]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add,←odd_degree d]
  exact (totalDegree_finsetProd ..).trans (sum_le_sum fun i _ =>
    entry_degree A H Z (2*i.val+1) (e i))

private theorem separator_eval (A H : Mat D) (Z : Fin d → Mat D) (x : Inputs d) :
    eval (embed x) (separator A H Z) = (secant A (affine H Z x) Z).det := by
  let v := eval (embed x)
  have hv (B : Mat D) : v.mapMatrix (fixed d B) = B := by
    ext i j
    simp only [v,fixed,RingHom.mapMatrix_apply,Matrix.map_apply,eval_C]
  have h : v.mapMatrix (letter H Z) = affine H Z x := by
    rw [letter,map_add,hv,affine]
    congr 1
    ext i j
    simp only [v,RingHom.mapMatrix_apply,pencil,Matrix.map_apply,map_sum,map_mul,
      eval_C,eval_X,embed,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [separator,RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change v (entry A H Z (2*i.val+1) j) = insertions A (affine H Z x) (Z j) (2*i.val+1)
  rw [entry,map_sum,insertions]
  apply sum_congr rfl
  intro k _
  conv_rhs => rw [←h,←map_pow,←hv (A^(2*i.val+1-k) * Z j),←map_mul]
  simp only [trace,map_sum,diag_apply,RingHom.mapMatrix_apply,Matrix.map_apply]

theorem equal_forces_zero {H : Mat D} {Z : Fin d → Mat D} {x y : Inputs d}
    (hx : (affine H Z x).IsHermitian) (hy : (affine H Z y).IsHermitian)
    (he : observable d (affine H Z x) = observable d (affine H Z y)) (hne : x≠y) :
    (secant (affine H Z x) (affine H Z y) Z).det = 0 := by
  by_contra hn
  let A := secant (affine H Z x) (affine H Z y) Z
  have hs : A *ᵥ (embed x - embed y) = A *ᵥ 0 := by
    rw [Matrix.mulVec_zero]
    funext i
    unfold A
    rw [secant_apply,←real_trace hx,←real_trace hy]
    exact sub_eq_zero.mpr (congrArg Complex.ofReal (congrFun he i))
  have hi : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr
      (isUnit_iff_ne_zero.mpr hn))
  have hh := sub_eq_zero.mp (hi hs)
  exact hne (funext fun i => Complex.ofReal_injective (congrFun hh i))

theorem multiplicity (H : Mat D) (Z : Fin d → Mat D) {ι : Type} [Fintype ι]
    (x : ι → Inputs d) (hin : Function.Injective x)
    (hh : ∀ i, (affine H Z (x i)).IsHermitian)
    (hn : ∀ i, (secant (affine H Z (x i)) (affine H Z (x i)) Z).det ≠ 0)
    (he : ∀ i j, observable d (affine H Z (x i)) = observable d (affine H Z (x j))) :
    Fintype.card ι ≤ (d^2+1)^d := by
  apply fiber_card (fun i => embed (x i)) (fun i => separator (affine H Z (x i)) H Z)
    (fun _ => separator_degree ..)
  · intro i
    rw [separator_eval]
    exact hn i
  intro i j hij
  rw [separator_eval]
  exact equal_forces_zero (hh i) (hh j) (he i j) (hin.ne hij)

#print axioms multiplicity

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
