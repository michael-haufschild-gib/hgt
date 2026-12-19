import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ProjectiveLaws

/-!
# Identical projective zeros with different state costs

Fix a coordinate z and a set S of r other coordinates. In degree two
prescribe all forms vanishing at the z-axis for which the sum of the
diagonal coefficients on S is zero. If r ≥ 2 the common projective zero
is just the z-axis. The row codimension is two. A marked coordinate square
from S needs exactly r+1 states, even for a detector allowed to mix degrees.
The construction works in any characteristic.
-/

namespace HTGeometry.ConstraintRelativity.ProjectiveTests.Quadrics

open GaloisForLFunctions.HTGeometry Module TwoLayers Continuation
noncomputable section

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- A coordinate vector in parameter space. -/
def axis (i : ι) : ι → K := fun j => if j = i then 1 else 0

def square (i : ι) : Form K ι 2 := multiply (variableForm i) (variableForm i)

def diagonal (K : Type*) [Field K] (S : Finset ι) : Dual K (Form K ι 2) :=
  ∑ i ∈ S, atPoint (axis i) 2

def prescribed (K : Type*) [Field K] (z : ι) (S : Finset ι) :=
  LinearMap.ker (atPoint (axis z : ι → K) 2) ⊓ LinearMap.ker (diagonal K S)

theorem mem_prescribed {p : Form K ι 2} {z : ι} {S : Finset ι} :
    p ∈ prescribed K z S ↔ atPoint (axis z) 2 p = 0 ∧ diagonal K S p = 0 := Iff.rfl

theorem diagonal_mul (S : Finset ι) (p q : Form K ι 1) :
    diagonal K S (multiply p q) = ∑ i ∈ S, atPoint (axis i) 1 p * atPoint (axis i) 1 q := by
  simp only [diagonal,LinearMap.sum_apply,atPoint_mul]

theorem diagonal_factor {S : Finset ι} {i : ι} (hi : i ∈ S) (p : Form K ι 1) :
    diagonal K S (multiply (variableForm i) p) = atPoint (axis i) 1 p := by
  rw [diagonal_mul,Finset.sum_eq_single_of_mem i hi]
  · simp [on_variable,axis]
  · intro j _ hj
    simp [on_variable,axis,hj.symm]

theorem diagonal_square {S : Finset ι} {i : ι} (hi : i ∈ S) :
    diagonal K S (square i) = 1 := by
  rw [square,diagonal_factor hi,on_variable]
  simp [axis]

omit [DecidableEq ι] in
theorem eval_square (c : ι → K) (i : ι) : atPoint c 2 (square i) = c i ^ 2 := by
  rw [square,atPoint_mul,on_variable,sq]

theorem axis_square (i j : ι) :
    atPoint (axis j) 2 (square i) = if i = j then (1 : K) else 0 := by
  by_cases h : i = j <;> simp [eval_square,axis,h]

/-- The two defining equations on the row space are independent. -/
theorem row_codim (K : Type*) [Field K] {S : Finset ι} {z i : ι}
    (hz : z ∉ S) (hi : i ∈ S) :
    finrank K (Form K ι 2 ⧸ prescribed K z S) = 2 := by
  have ne : i ≠ z := fun h => hz (h ▸ hi)
  let F := (atPoint (axis z) 2).prod (diagonal K S)
  have he : prescribed K z S = LinearMap.ker F := by
    ext p
    rw [mem_prescribed,LinearMap.mem_ker]
    change _ ↔ (atPoint (axis z) 2 p, diagonal K S p) = ((0 : K), (0 : K))
    rw [Prod.mk.injEq]
  have hz' : diagonal K S (square z) = 0 := by
    rw [diagonal,LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun j hj => by
      rw [axis_square,if_neg (show z ≠ j from fun e => hz (e.symm ▸ hj))]
  have hsur : Function.Surjective F := by
    rintro ⟨x,y⟩
    refine ⟨x • square z + y • square i, ?_⟩
    apply Prod.ext
    · change atPoint (axis z) 2 _ = _
      simp [map_add,map_smul,axis_square,ne]
    · change diagonal K S _ = _
      simp [map_add,map_smul,diagonal_square hi,hz']
  rw [he,(F.quotKerEquivOfSurjective hsur).finrank_eq,finrank_prod,finrank_self]

/-- Evaluation on the r selected axes. -/
def coordinates (K : Type*) [Field K] (S : Finset ι) : Form K ι 1 →ₗ[K] (S → K) :=
  LinearMap.pi fun i => atPoint (axis i.val) 1

theorem coordinates_surjective (K : Type*) [Field K] (S : Finset ι) :
    Function.Surjective (coordinates K S) := by
  intro x
  refine ⟨∑ i : S, x i • (variableForm i.val : Form K ι 1), ?_⟩
  funext j
  change atPoint (axis j.val) 1 _ = x j
  rw [map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [on_variable,axis]
  · intro i _ hij
    simp [on_variable,axis,show i.val ≠ j.val from fun h => hij (Subtype.ext h)]

theorem dim_coordinates (K : Type*) [Field K] (S : Finset ι) :
    finrank K (Form K ι 1 ⧸ LinearMap.ker (coordinates K S)) = S.card := by
  rw [((coordinates K S).quotKerEquivOfSurjective (coordinates_surjective K S)).finrank_eq,
    finrank_pi, Fintype.card_coe]

/-- Exactly the r diagonal inputs must remain visible. -/
theorem survives {z i : ι} {S : Finset ι} (hz : z ∉ S) (hi : i ∈ S)
    (N : Submodule K (Form K ι 1)) :
    square i ∉ prescribed K z S ⊔ changes multiply N ↔
      N ≤ LinearMap.ker (coordinates K S) := by
  have ne : i ≠ z := fun h => hz (h ▸ hi)
  constructor
  · intro hb p hp
    rw [LinearMap.mem_ker]
    funext j
    let v := multiply (variableForm j.val) p
    let a := atPoint (axis j.val) 1 p
    have nj : j.val ≠ z := fun h => hz (h ▸ j.property)
    have hv : v - a • square i ∈ prescribed K z S := by
      rw [mem_prescribed]
      constructor
      · unfold v
        rw [map_sub,map_smul,axis_square,if_neg ne,smul_zero,atPoint_mul,on_variable]
        simp [axis,nj]
      · unfold v a
        rw [map_sub,map_smul,diagonal_factor j.property,diagonal_square hi,smul_eq_mul,
          mul_one,sub_self]
    have hm : a • square i ∈ prescribed K z S ⊔ changes multiply N := by
      have ht : v ∈ changes multiply N := mem_changes _ _ hp
      simpa only [sub_sub_cancel] using
        (prescribed K z S ⊔ changes multiply N).sub_mem
          (Submodule.mem_sup_right ht) (Submodule.mem_sup_left hv)
    change a = 0
    by_contra ha
    exact hb (by simpa only [inv_smul_smul₀ ha] using
      (prescribed K z S ⊔ changes multiply N).smul_mem a⁻¹ hm)
  · intro h
    have he : changes multiply N ≤ LinearMap.ker (diagonal K S) := by
      refine changes_le.mpr ?_
      intro q p hp
      rw [LinearMap.mem_ker,diagonal_mul]
      apply Finset.sum_eq_zero
      intro j hj
      have hjp : atPoint (axis j) 1 p = 0 :=
        congrFun (LinearMap.mem_ker.mp (h hp)) ⟨j,hj⟩
      rw [hjp,mul_zero]
    intro hb
    have hx : diagonal K S (square i) = 0 :=
      LinearMap.mem_ker.mp ((sup_le inf_le_right he) hb)
    rw [diagonal_square hi] at hx
    exact one_ne_zero hx

/-- The number of states is unbounded even among row spaces of
codimension two. The statement includes a vanishing state budget. -/
theorem threshold (K : Type*) [Field K] {z i : ι} {S : Finset ι}
    (hz : z ∉ S) (hi : i ∈ S) (n : ℕ) :
    detects (prescribed K z S) (square i) n ↔ S.card + 1 ≤ n := by
  cases n with
  | zero =>
    refine iff_of_false ?_ (by omega)
    rintro ⟨P,_,_,hb,hfin,hn⟩
    exact (Nat.not_succ_le_self 0) ((codim_positive P hb).trans hn)
  | succ n =>
    rw [detects,TwoLayers.memory,Nat.succ_le_succ_iff]
    constructor
    · rintro ⟨N,hfin,hn,hb⟩
      have hle := (survives hz hi N).mp hb
      rw [← dim_coordinates K S]
      exact (LinearMap.finrank_le_finrank_of_surjective
        (Submodule.factor_surjective hle)).trans hn
    · intro hn
      let e := (coordinates K S).quotKerEquivOfSurjective (coordinates_surjective K S)
      refine ⟨LinearMap.ker (coordinates K S),
        Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,?_,
        (survives hz hi _).mpr le_rfl⟩
      rwa [dim_coordinates]

variable [Fintype ι]

/-- For any r at least two the entire projective zero locus is the same
point. This holds over every field. -/
theorem same_point {z : ι} {S : Finset ι} (hz : z ∉ S) (hs : 2 ≤ S.card)
    (c : ι → K) (hc : ∃ i, c i ≠ 0) :
    prescribed K z S ≤ LinearMap.ker (atPoint c 2) ↔
      ∃ a : K, a ≠ 0 ∧ c = a • axis z := by
  constructor
  · intro h
    have hx (i : ι) (ne : i ≠ z) : c i = 0 := by
      by_contra he
      have hi : i ∈ S := by
        by_contra hn
        have hv : square i ∈ prescribed K z S := by
          refine mem_prescribed.mpr ⟨by rw [axis_square,if_neg ne],?_⟩
          rw [diagonal, LinearMap.sum_apply]
          exact Finset.sum_eq_zero fun j hj => by
            rw [axis_square,if_neg (show i ≠ j from fun e => hn (e.symm ▸ hj))]
        have hy := LinearMap.mem_ker.mp (h hv)
        rw [eval_square] at hy
        exact pow_ne_zero _ he hy
      have hd : detects (prescribed K z S) (square i) 2 := by
        apply (two_states _ _).mpr
        exact ⟨c,hc,h,by rw [eval_square]; exact pow_ne_zero _ he⟩
      have := (threshold K hz hi 2).mp hd
      omega
    have e : c = c z • axis z := by
      funext i
      by_cases hi : i = z
      · subst i; simp [axis]
      · simp [axis,hi,hx i hi]
    obtain ⟨i,hi⟩ := hc
    exact ⟨c z,fun h0 => hi (by rw [e,h0,zero_smul];rfl),e⟩
  · rintro ⟨a,_,rfl⟩ p hp
    rw [LinearMap.mem_ker,scale,LinearMap.smul_apply,(mem_prescribed.mp hp).1,smul_zero]

open MvPolynomial

/-- Homogeneous ideal generated by a space of quadrics. -/
def generated (M : Submodule K (Form K ι 2)) : Ideal (MvPolynomial ι K) :=
  Ideal.span {p | ∃ q ∈ M, (q : Form K ι 2).val = p}

def variableIdeal (K ι : Type*) [Field K] : Ideal (MvPolynomial ι K) :=
  Ideal.span (Set.range MvPolynomial.X)

omit [DecidableEq ι] [Fintype ι] in
private theorem multiple {M : Submodule K (Form K ι 2)} {p : Form K ι 2} (hp : p ∈ M)
    (i : ι) : MvPolynomial.X i * p.val ∈ variableIdeal K ι * generated M :=
  Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self i))
    (Ideal.subset_span (show ∃ q ∈ M, (q : Form K ι 2).val = p.val from ⟨p,hp,rfl⟩))

omit [Fintype ι] in
private theorem mixed_mem {S : Finset ι} {z i j : ι} (hi : i ∈ S) (hz : z ∉ S) (hne : i ≠ j) :
    multiply (variableForm i) (variableForm j) ∈ prescribed K z S := by
  have ne : i ≠ z := fun h => hz (h ▸ hi)
  rw [mem_prescribed,atPoint_mul,on_variable,diagonal_factor hi,on_variable,on_variable]
  simp [axis,ne,hne.symm]

omit [Fintype ι] in
/-- Multiplication by any single variable removes the distinction.
The product with the variable ideal is independent of S. -/
theorem same_product (K : Type*) [Field K] {S : Finset ι} {z : ι}
    (hz : z ∉ S) (hs : 2 ≤ S.card) :
    variableIdeal K ι * generated (prescribed K z S) =
      variableIdeal K ι * generated (LinearMap.ker (atPoint (axis z : ι → K) 2)) := by
  apply le_antisymm
  · refine Ideal.mul_mono le_rfl (Ideal.span_mono ?_)
    rintro p ⟨q,hq,rfl⟩
    exact ⟨q,hq.1,rfl⟩
  · let J := variableIdeal K ι * generated (prescribed K z S)
    change Ideal.span _ * Ideal.span _ ≤ J
    rw [Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    intro p hp
    obtain ⟨_,⟨j,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩ := Set.mem_mul.mp hp
    obtain ⟨i,hi,hne⟩ := Finset.exists_mem_ne hs j
    have ne : i ≠ z := fun h => hz (h ▸ hi)
    have hy : MvPolynomial.X j * (square (K := K) i).val ∈ J := by
      have h := multiple (mixed_mem (K := K) hi hz hne) i
      change MvPolynomial.X i * (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial ι K) ∈ J at h
      change MvPolynomial.X j * (MvPolynomial.X i * MvPolynomial.X i : MvPolynomial ι K) ∈ J
      rwa [mul_comm, mul_assoc]
    let a := diagonal K S q
    have hv : q - a • square i ∈ prescribed K z S := by
      rw [mem_prescribed, map_sub, map_smul, LinearMap.mem_ker.mp hq, axis_square, if_neg ne,
        smul_zero, sub_zero,map_sub,map_smul,diagonal_square hi,smul_eq_mul,mul_one]
      exact ⟨rfl,sub_self _⟩
    have h := multiple hv j
    rw [Submodule.coe_sub, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul, mul_sub,
      mul_left_comm (MvPolynomial.X j) (MvPolynomial.C a)] at h
    change MvPolynomial.X j * q.val ∈ J
    simpa only [sub_add_cancel] using J.add_mem h (J.mul_mem_left (MvPolynomial.C a) hy)

omit [Fintype ι] [DecidableEq ι] in
private theorem mon_mem {d : ℕ} (w : Fin (d+1) → ι) :
    (mon (K := K) w).val ∈ variableIdeal K ι := by
  change (∏ r, MvPolynomial.X (w r) : MvPolynomial ι K) ∈ variableIdeal K ι
  rw [Fin.prod_univ_succ,mul_comm]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))

/-- Every homogeneous component from degree three onwards is determined
by the single projective point, even as a formal ideal. -/
theorem higher {S : Finset ι} {z : ι} (hz : z ∉ S) (hs : 2 ≤ S.card)
    {d : ℕ} (p : Form K ι (d+3)) :
    p.val ∈ generated (prescribed K z S) ↔ atPoint (axis z) (d+3) p = 0 := by
  let c : ι → K := axis z
  constructor
  · intro hp
    have h : generated (prescribed K z S) ≤ RingHom.ker (MvPolynomial.eval c) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨q,hq,rfl⟩
      exact RingHom.mem_ker.mpr (mem_prescribed.mp hq).1
    exact (show eval c p.val = 0 from RingHom.mem_ker.mp (h hp))
  · intro hp
    let J := generated (prescribed K z S)
    let P := (homogeneousSubmodule ι K (d+3)).subtype
    have hc : ∃ i, c i ≠ 0 := ⟨z, by simp [c,axis]⟩
    have h : LinearMap.ker (atPoint c (d+3)) ≤ (J.restrictScalars K).comap P := by
      rw [← point_kernel hc (d+2)]
      apply changes_le.mpr
      intro q x hx
      change q.val * x.val ∈ J
      obtain ⟨a,rfl⟩ := word_span q
      rw [Submodule.coe_sum,Finset.sum_mul]
      apply Submodule.sum_mem
      intro w _
      rw [Submodule.coe_smul,MvPolynomial.smul_eq_C_mul,mul_assoc]
      apply J.mul_mem_left
      have hy : multiply (variableForm (w 0)) x ∈ LinearMap.ker (atPoint c 2) := by
        rw [LinearMap.mem_ker,atPoint_mul,LinearMap.mem_ker.mp hx,mul_zero]
      have he := Ideal.mul_mem_mul (mon_mem (K := K) (Fin.tail w))
        (show (multiply (variableForm (w 0)) x).val ∈
          generated (LinearMap.ker (atPoint c 2)) from Ideal.subset_span ⟨_,hy,rfl⟩)
      rw [← same_product K hz hs] at he
      rw [mon_succ]
      change (mon (K := K) (Fin.tail w)).val * (variableForm (K := K) (w 0)).val * x.val ∈ J
      rw [mul_assoc]
      exact Ideal.mul_le_left he
    exact h (LinearMap.mem_ker.mpr hp)

private theorem spanning_rows {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (M : Submodule K V) :
    ∃ F : Fin (finrank K M) → V, Submodule.span K (Set.range F) = M := by
  let B := Module.finBasis K M
  refine ⟨M.subtype ∘ B, ?_⟩
  rw [Set.range_comp,← Submodule.map_span,B.span_eq,Submodule.map_subtype_top]

/-- The same pair of invariants occurs in actual infinite derivation pencils.
The projective dependence locus is fixed while the minimum detector dimension
of a marked square varies with the size of S. -/
theorem as_pencil {I : Type} [DecidableEq I] [Fintype I] (K : Type*) [Field K]
    {z i : I} {S : Finset I} (hz : z ∉ S) (hs : 2 ≤ S.card) (hi : i ∈ S) :
    ∃ a : Fin (finrank K (prescribed K z S)) → ProjectiveWordState I → K,
      terminalSpan a 1 = prescribed K z S ∧
      (∀ c : I → K, (∃ j, c j ≠ 0) →
        ((¬ AlgebraicIndependent K (fun r : ℕ =>
          directionalJet (projectiveCompleteDerivation a (1+1)) c r
            (projectiveCompleteRoot (K := K) (ι := I)
              (η := Fin (finrank K (prescribed K z S)))))) ↔
        ∃ u : K, u ≠ 0 ∧ c = u • axis z)) ∧
      ∀ n, detects (terminalSpan a 1) (square i) n ↔ S.card + 1 ≤ n := by
  haveI := finite_layer K I 2
  obtain ⟨F,hF⟩ := spanning_rows (prescribed K z S)
  obtain ⟨a,ha⟩ := terminal_realization (d := 1) F
  have e : terminalSpan a 1 = prescribed K z S := by rw [terminalSpan,ha,hF]
  refine ⟨a,e,fun c hc => ?_,fun n => ?_⟩
  · rw [dependent_iff a 1 c hc,e]
    exact same_point hz hs c hc
  · rw [e]
    exact threshold K hz hi n


end
end HTGeometry.ConstraintRelativity.ProjectiveTests.Quadrics
