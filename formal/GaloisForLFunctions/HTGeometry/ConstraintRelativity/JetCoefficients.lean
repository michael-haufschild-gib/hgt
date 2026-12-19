import GaloisForLFunctions.RepresentationLifting.TruncatedPolynomialAlgebra
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorExchange


/-!
# Coefficient subspaces of a truncated polynomial algebra

Over an arbitrary coefficient algebra, a prescribed flag of allowed
coefficients gives a linear subspace of the truncated polynomial
algebra. It splits by coefficients, and multiplication is convolution.
The final coefficient is exactly the kernel of the shift.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

abbrev Jet (D : Type*) [CommRing D] (N : ℕ) := TruncatedPolynomialAlgebra D N

def mon (N i : ℕ) (a : D) : Jet D N :=
  AdjoinRoot.mk (X ^ N) (C a * X ^ i)

private def pick (u : Jet D N) : D[X] := (AdjoinRoot.mk_surjective u).choose

private theorem pick_spec (u : Jet D N) :
    AdjoinRoot.mk (X ^ N) (pick u) = u :=
  (AdjoinRoot.mk_surjective u).choose_spec

private theorem pick_mk (hi : i < N) (u : D[X]) :
    (pick (AdjoinRoot.mk (X ^ N) u)).coeff i = u.coeff i := by
  have h := AdjoinRoot.mk_eq_mk.mp (pick_spec (AdjoinRoot.mk (X ^ N) u))
  simpa only [coeff_sub,sub_eq_zero] using X_pow_dvd_iff.mp h i hi

/-- Coefficient extraction with zero extension beyond the horizon. -/
def row (k : Type*) [Field k] [Algebra k D] (N i : ℕ) : Jet D N →ₗ[k] D where
  toFun u := if i < N then (pick u).coeff i else 0
  map_add' := by
    intro a b
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective b
    by_cases hi : i < N
    · rw [← map_add,if_pos hi,if_pos hi,if_pos hi,pick_mk hi,pick_mk hi,pick_mk hi,coeff_add]
    · rw [if_neg hi,if_neg hi,if_neg hi,zero_add]
  map_smul' := by
    intro c a
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective a
    have h : c • AdjoinRoot.mk (X ^ N) a = AdjoinRoot.mk (X ^ N) (c • a) :=
      (map_smul ((AdjoinRoot.mkₐ (X ^ N : D[X])).restrictScalars k) c a).symm
    rw [h,RingHom.id_apply]
    by_cases hi : i < N
    · rw [if_pos hi,if_pos hi,pick_mk hi,pick_mk hi,coeff_smul]
    · rw [if_neg hi,if_neg hi,smul_zero]

variable (k) in
theorem row_mk (hi : i < N) (u : D[X]) :
    row k N i (AdjoinRoot.mk (X ^ N) u) = u.coeff i :=
  (if_pos hi).trans (pick_mk hi u)

theorem equal (k : Type*) [Field k] [Algebra k D] {a b : Jet D N}
    (h : ∀ j < N, row k N j a = row k N j b) : a = b := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective b
  apply AdjoinRoot.mk_eq_mk.mpr
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_sub,sub_eq_zero,← row_mk k hj,← row_mk k hj b]
  exact h j hj

variable (k) in
theorem row_mon (hi : i < N) (j : ℕ) (a : D) :
    row k N i (mon N j a) = if i = j then a else 0 := by
  rw [mon,row_mk k hi,coeff_C_mul_X_pow]

theorem mon_mul (a b : D) (N i j : ℕ) :
    mon N i a * mon N j b = mon N (i+j) (a*b) := by
  rw [mon,mon,mon,← map_mul,map_mul C,pow_add,mul_mul_mul_comm (C a)]

theorem mon_add (a b : D) (N i : ℕ) : mon N i (a+b) = mon N i a + mon N i b := by
  rw [mon,mon,mon,map_add C,add_mul,map_add]

theorem mon_zero (N i : ℕ) : mon N i (0 : D) = 0 := by
  rw [mon,map_zero,zero_mul, map_zero]

theorem mon_last (hi : N ≤ i) (a : D) : mon N i a = 0 := by
  apply AdjoinRoot.mk_eq_zero.mpr
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_C_mul_X_pow,if_neg (by omega)]

theorem mon_unit (N : ℕ) : mon N 0 (1 : D) = 1 := by
  rw [mon,map_one,pow_zero,mul_one,map_one]

theorem mon_shift (N : ℕ) : mon N 1 (1 : D) = truncatedRoot D N := by
  rw [mon,map_one,one_mul,pow_one,AdjoinRoot.mk_X,truncatedRoot]

theorem shift_mon (a : D) (N i : ℕ) :
    truncatedRoot D N * mon N i a = mon N (i+1) a := by
  rw [← mon_shift,mon_mul,one_mul,Nat.one_add]

variable (k) in
theorem row_shift (hi : i+1 < N) (a : Jet D N) :
    row k N (i+1) (truncatedRoot D N * a) = row k N i a := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective a
  rw [truncatedRoot,← AdjoinRoot.mk_X,← map_mul,row_mk k hi,
    coeff_X_mul,row_mk k (by omega : i < N)]

variable (k) in
theorem row_shift_zero (h : 0 < N) (a : Jet D N) :
    row k N 0 (truncatedRoot D N * a) = 0 := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective a
  rw [truncatedRoot,← AdjoinRoot.mk_X,← map_mul,row_mk k h,coeff_X_mul_zero]

variable (k) in
theorem row_mul (hi : i < N) (a b : Jet D N) :
    row k N i (a*b) =
      ∑ e ∈ Finset.antidiagonal i, row k N e.1 a * row k N e.2 b := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective b
  rw [← map_mul,row_mk k hi,coeff_mul]
  apply Finset.sum_congr rfl
  intro e he
  have h := Finset.mem_antidiagonal.mp he
  rw [row_mk k (by omega : e.1 < N),row_mk k (by omega : e.2 < N)]

variable (k) in
theorem row_mul_zero (h : 0 < N) (a b : Jet D N) :
    row k N 0 (a*b) = row k N 0 a * row k N 0 b := by
  rw [row_mul k h,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y => row k N x a * row k N y b), Finset.sum_range_one,Nat.sub_zero]

def assemble (N : ℕ) (a : ℕ → D) : Jet D N :=
  ∑ i ∈ Finset.range N, mon N i (a i)

variable (k) in
theorem row_assemble (hi : i < N) (a : ℕ → D) : row k N i (assemble N a) = a i := by
  simp only [assemble,map_sum,row_mon k hi,Finset.sum_ite_eq,Finset.mem_range,if_pos hi]

variable (k) in
theorem decompose (a : Jet D N) : (∑ i ∈ Finset.range N, mon N i (row k N i a)) = a :=
  equal k fun _ hi => row_assemble k hi _

theorem final_row (k : Type*) [Field k] [Algebra k D] {a : Jet D (N+1)}
    (ha : truncatedRoot D (N+1) * a = 0) :
    a = mon (N+1) N (row k (N+1) N a) := by
  apply equal k
  intro i hi
  rw [row_mon k hi]
  split
  · subst i; rfl
  · rw [← row_shift k (by omega : i+1 < N+1),ha,map_zero]

variable (k) in
theorem mul_last (a : Jet D (N+1)) (u : D) :
    a * mon (N+1) N u = mon (N+1) N (row k (N+1) 0 a * u) := by
  have ha := decompose k a
  conv_lhs => rw [← ha,Finset.sum_mul]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)),mon_mul,zero_add]
  intro i _ hi
  rw [mon_mul,mon_last (by omega)]

theorem mon_smul (N i : ℕ) (c : k) (a : D) : mon N i (c • a) = c • mon N i a := by
  apply equal k
  intro j hj
  rw [map_smul,row_mon k hj,row_mon k hj]
  split
  · rfl
  · rw [smul_zero]

/-- A nonzero ideal contains a nonzero element on the last row. -/
theorem ideal_last {I : Submodule k (Jet D (N+1))} (hi : RightIdeal I)
    (hn : I ≠ ⊥) : ∃ u : D, u ≠ 0 ∧ mon (N+1) N u ∈ I := by
  let t := truncatedRoot D (N+1)
  have stop (m : ℕ) (a : Jet D (N+1)) (ha : a ∈ I) (h : a ≠ 0) (hz : t^m*a = 0) :
      ∃ y ∈ I, y ≠ 0 ∧ t*y = 0 := by
    induction m generalizing a with
    | zero => rw [pow_zero,one_mul] at hz; exact (h hz).elim
    | succ m ih =>
      by_cases he : t*a = 0
      · exact ⟨a,ha,h,he⟩
      · rw [pow_succ t m,mul_assoc] at hz
        exact ih (t*a) (mul_comm a t ▸ hi a ha t) he hz
  obtain ⟨a,ha,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨y,hy,hy',he⟩ := stop (N+1) a ha h (by
    rw [show t^(N+1) = 0 from truncatedRoot_pow_horizon D (N+1),zero_mul])
  have e := final_row k he
  refine ⟨_,?_,e ▸ hy⟩
  intro h0
  rw [h0,mon_zero] at e
  exact hy' e

def space (N : ℕ) (F : ℕ → Submodule k D) : Submodule k (Jet D N) where
  carrier := {a | ∀ i < N, row k N i a ∈ F i}
  zero_mem' i _ := by rw [map_zero]; exact (F i).zero_mem
  add_mem' ha hb i hi := by rw [map_add]; exact (F i).add_mem (ha i hi) (hb i hi)
  smul_mem' c _ ha i hi := by rw [map_smul]; exact (F i).smul_mem c (ha i hi)

theorem mon_mem {F : ℕ → Submodule k D} {a : D} (ha : a ∈ F i) (N : ℕ) :
    mon N i a ∈ space N F := by
  intro j hj
  rw [row_mon k hj]
  split
  · subst j;exact ha
  · exact (F j).zero_mem

def rows (N : ℕ) (F : ℕ → Submodule k D) :
    space N F →ₗ[k] ((i : Fin N) → F i.val) where
  toFun a i := ⟨row k N i a.val,a.property i i.isLt⟩
  map_add' a b := funext fun _ => Subtype.ext (map_add _ a.val b.val)
  map_smul' c a := funext fun _ => Subtype.ext (map_smul _ c a.val)

theorem rows_bijective (N : ℕ) (F : ℕ → Submodule k D) :
    Function.Bijective (rows N F) := by
  constructor
  · intro a b h
    apply Subtype.ext
    exact equal k fun j hj => congrArg Subtype.val (congrFun h ⟨j,hj⟩)
  · intro a
    let v := fun i => if h : i < N then (a ⟨i,h⟩).val else 0
    have hv (i : ℕ) (hi : i < N) : row k N i (assemble N v) = (a ⟨i,hi⟩).val := by
      rw [row_assemble k hi];exact dif_pos hi
    have ha : assemble N v ∈ space N F := by
      intro i hi
      rw [hv i hi];exact (a ⟨i,hi⟩).property
    exact ⟨⟨_,ha⟩,funext fun i => Subtype.ext (hv _ i.isLt)⟩

def coordinates (N : ℕ) (F : ℕ → Submodule k D) :
    space N F ≃ₗ[k] ((i : Fin N) → F i.val) :=
  LinearEquiv.ofBijective _ (rows_bijective N F)

variable [FiniteDimensional k D]

theorem space_size (N : ℕ) (F : ℕ → Submodule k D) :
    finrank k (space N F) = ∑ i ∈ Finset.range N, finrank k (F i) := by
  rw [(coordinates N F).finrank_eq,finrank_pi_fintype]
  exact Fin.sum_univ_eq_sum_range (fun i => finrank k (F i)) N

theorem finite_jet (k : Type*) [Field k] [Algebra k D] [FiniteDimensional k D] (N : ℕ) :
    FiniteDimensional k (Jet D N) := by
  let f : Jet D N →ₗ[k] (Fin N → D) := LinearMap.pi fun i => row k N i
  exact Module.Finite.of_injective f fun a b h => equal k fun j hj => congrFun h ⟨j,hj⟩

end
end HTGeometry.ConstraintRelativity.Detector.Jets
