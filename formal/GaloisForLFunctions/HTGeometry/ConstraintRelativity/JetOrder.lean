import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JetDepth

/-!
# Intrinsic order in a subalgebra of truncated series

Suppose the constant coefficient is scalar and the parameter belongs
to the algebra. The nilpotence index of the maximal ideal determines
the length. Order at least j means annihilating every (N-j)-th power
of a nilpotent element. Consequently isomorphisms preserve order even
when neither parameter has been specified.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

/-- Vanishing up to (and excluding) row i. -/
def Order (k : Type*) [Field k] [Algebra k D] (i : ℕ) (a : Jet D N) : Prop :=
  ∀ j < i, j < N → row k N j a = 0

variable {a b : Jet D N}

theorem Order.add (ha : Order k i a) (hb : Order k i b) : Order k i (a+b) := by
  intro t ht hn
  rw [map_add,ha t ht hn,hb t ht hn,add_zero]

theorem Order.sub (ha : Order k i a) (hb : Order k i b) : Order k i (a-b) := by
  intro t ht hn
  rw [map_sub,ha t ht hn,hb t ht hn,sub_zero]

theorem Order.smul (ha : Order k i a) (c : k) : Order k i (c • a) := by
  intro t ht hn
  rw [map_smul,ha t ht hn,smul_zero]

theorem Order.succ (ha : Order k i a) (h : row k N i a = 0) : Order k (i+1) a := by
  intro t ht hn
  by_cases he : t = i
  · rwa [he]
  · exact ha t (by omega) hn

variable (k) in
theorem order_mon (N i : ℕ) (u : D) : Order k i (mon N i u) := by
  intro t ht hn
  rw [row_mon k hn,if_neg (by omega)]

variable (k) in
theorem order_shift (N : ℕ) : Order k 1 (truncatedRoot D N) := by
  rw [← mon_shift];exact order_mon k _ _ _

theorem Order.mul (ha : Order k i a) (hb : Order k j b) : Order k (i+j) (a*b) := by
  intro t ht hn
  rw [row_mul k hn]
  apply Finset.sum_eq_zero
  intro e he
  have hh := Finset.mem_antidiagonal.mp he
  by_cases hi : e.1 < i
  · rw [ha _ hi (by omega),zero_mul]
  · rw [hb _ (by omega) (by omega),mul_zero]

theorem Order.pow (ha : Order k 1 a) (i : ℕ) : Order k i (a^i) := by
  induction i with
  | zero => intro t ht;omega
  | succ i ih =>
    rw [pow_succ a i];exact ih.mul ha

theorem Order.leading (ha : Order k i a) (hb : Order k j b) (h : i+j < N) :
    row k N (i+j) (a*b) = row k N i a * row k N j b := by
  rw [row_mul k h,Finset.sum_eq_single_of_mem (i,j) (Finset.mem_antidiagonal.mpr rfl)]
  intro e he hne
  have hh := Finset.mem_antidiagonal.mp he
  by_cases he' : e.1 < i
  · rw [ha _ he' (by omega),zero_mul]
  have hj : e.2 < j := by
    by_contra hn
    exact hne (Prod.ext (by change e.1=i;omega) (by change e.2=j;omega))
  rw [hb _ hj (by omega),mul_zero]

theorem Order.vanish (ha : Order k i a) (hi : N ≤ i) : a = 0 := by
  apply equal k
  intro t ht
  rw [ha t (by omega) ht,map_zero]

theorem annihilates (ha : Order k i a) (hb : Order k 1 b) (hi : i ≤ N) :
    b^(N-i)*a = 0 :=
  ((hb.pow (N-i)).mul ha).vanish (by omega)

theorem row_shift_pow (h : j+i < N) (a : Jet D N) :
    row k N (j+i) (truncatedRoot D N^i * a) = row k N j a := by
  induction i with
  | zero => rw [pow_zero,one_mul,Nat.add_zero]
  | succ i ih =>
    rw [pow_succ' (truncatedRoot D N) i,mul_assoc,← Nat.add_assoc,
      row_shift k (by omega),ih (by omega)]

theorem order_of_shift (h : truncatedRoot D N^(N-i) * a = 0) : Order k i a := by
  intro j hj hn
  by_cases hi : i ≤ N
  · rw [← row_shift_pow (i := N-i) (by omega : j+(N-i) < N) a,h,map_zero]
  · rw [Nat.sub_eq_zero_of_le (by omega : N ≤ i),pow_zero,one_mul] at h
    rw [h,map_zero]

theorem variable_power (i N : ℕ) : truncatedRoot D N ^ i = mon N i 1 := by
  induction i with
  | zero => rw [pow_zero,mon_unit]
  | succ i ih => rw [pow_succ' (truncatedRoot D N),ih,shift_mon]

variable {A : Subalgebra k (Jet D N)}

def ScalarAt (A : Subalgebra k (Jet D N)) (i : ℕ) :=
  ∀ a : A, row k N i a.val ∈ (1 : Submodule k D)

def Centered (A : Subalgebra k (Jet D N)) :=
  0 < N ∧ truncatedRoot D N ∈ A ∧ ScalarAt A 0

theorem scalar_nil (hN : 0 < N) (ha : row k N 0 a ∈ (1 : Submodule k D))
    (hn : IsNilpotent a) : Order k 1 a := by
  rw [Submodule.one_eq_span,Submodule.mem_span_singleton] at ha
  obtain ⟨c,hc⟩ := ha
  have h (n : ℕ) : row k N 0 (a^n) = c^n • (1 : D) := by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero,one_smul,← mon_unit N,row_mon k hN,if_pos rfl]
    | succ n ih =>
      rw [pow_succ a n,row_mul_zero k hN,ih,← hc,smul_mul_smul_comm,mul_one,pow_succ c n]
  obtain ⟨n,hn⟩ := hn
  have he := h n
  rw [hn,map_zero,eq_comm,smul_eq_zero] at he
  intro i hi _
  rw [show i=0 by omega,← hc]
  rcases he with he|he
  · rw [IsNilpotent.eq_zero (show IsNilpotent c from ⟨n,he⟩),zero_smul]
  · rw [he,smul_zero]

theorem nil_order (hA : Centered A) (a : A) : IsNilpotent a ↔ Order k 1 a.val := by
  constructor
  · intro h
    exact scalar_nil hA.1 (hA.2.2 a) (h.map A.val)
  · exact fun h => ⟨N,Subtype.ext ((Subalgebra.coe_pow A a N).trans
      ((h.pow N).vanish le_rfl))⟩

/-- No specific element of the maximal ideal needs to be distinguished. -/
theorem intrinsic (hA : Centered A) (a : A) (hi : i ≤ N) :
    Order k i a.val ↔ ∀ b : A, IsNilpotent b → b^(N-i)*a = 0 := by
  constructor
  · intro h b hb
    apply Subtype.ext
    rw [Subalgebra.coe_mul,Subalgebra.coe_pow,Subalgebra.coe_zero]
    exact annihilates h ((nil_order hA b).mp hb) hi
  · intro h
    let t : A := ⟨_,hA.2.1⟩
    have ht := congrArg Subtype.val (h t ((nil_order hA t).mpr (order_shift k N)))
    rw [Subalgebra.coe_mul,Subalgebra.coe_pow,Subalgebra.coe_zero] at ht
    exact order_of_shift ht

theorem horizon [Nontrivial D] (hA : Centered A) (j : ℕ) :
    (∀ b : A, IsNilpotent b → b^j=0) ↔ N ≤ j := by
  constructor
  · intro h
    by_contra! hj
    let t : A := ⟨_,hA.2.1⟩
    have ht := congrArg Subtype.val (h t ((nil_order hA t).mpr (order_shift k N)))
    rw [Subalgebra.coe_pow,Subalgebra.coe_zero] at ht
    change truncatedRoot D N ^ j = 0 at ht
    have he := congrArg (row k N j) ht
    rw [variable_power,row_mon k hj,if_pos rfl,map_zero] at he
    exact one_ne_zero he
  · intro h b hb
    apply Subtype.ext
    rw [Subalgebra.coe_pow,Subalgebra.coe_zero]
    exact (((nil_order hA b).mp hb).pow j).vanish h

variable {D' : Type*} [CommRing D'] [Algebra k D'] {N' : ℕ}

theorem length_le [Nontrivial D] {B : Subalgebra k (Jet D' N')}
    (hA : Centered A) (hB : Centered B) (e : A ≃ₐ[k] B) : N ≤ N' := by
  apply (horizon hA N').mp
  intro a ha
  apply e.injective
  rw [map_pow,map_zero]
  apply Subtype.ext
  rw [Subalgebra.coe_pow,Subalgebra.coe_zero]
  exact (((nil_order hB (e a)).mp (ha.map e)).pow N').vanish le_rfl

theorem length_eq [Nontrivial D] [Nontrivial D'] {B : Subalgebra k (Jet D' N')}
    (hA : Centered A) (hB : Centered B) (e : A ≃ₐ[k] B) : N = N' :=
  le_antisymm (length_le hA hB e) (length_le hB hA e.symm)

variable {B : Subalgebra k (Jet D' N)}

theorem transport_order (hA : Centered A) (hB : Centered B) (e : A ≃ₐ[k] B)
    {a : A} (h : Order k i a.val) (hi : i ≤ N) : Order k i (e a).val := by
  apply (intrinsic hB _ hi).mpr
  intro b hb
  have he := congrArg e ((intrinsic hA _ hi).mp h (e.symm b) (hb.map e.symm))
  rwa [map_mul,map_pow,AlgEquiv.apply_symm_apply,map_zero] at he

end
end HTGeometry.ConstraintRelativity.Detector.Jets
