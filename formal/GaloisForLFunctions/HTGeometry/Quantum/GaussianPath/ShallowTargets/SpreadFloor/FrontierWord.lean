import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.SpinRelations
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalPatches.InteractionPicture

/-!
# The frontier word of nested commutators along a path of bonds

Let x_0, x_1, …, x_{R+1} be distinct sites and H = ∑_{j ≤ R} σ¹_{x_j} σ⁰_{x_{j+1}}.
Write B y = (-i)(y H - H y) = i[H, y]. An operator is *behind k* when it
commutes with the Pauli matrices of the sites x_k, …, x_{R+1}. Then for k ≤ R+1

  B^k σ⁰_{x_0} = 2^k · σ²_{x_0} ⋯ σ²_{x_{k-1}} σ⁰_{x_k} + (an operator behind k):

only the bond j = k moves the frontier, by [σ¹, σ⁰] = -2i σ², the bonds j < k
keep an operator behind k+1, and the bonds j > k commute with it. Hence

  ‖[B^{R+1} σ⁰_{x_0}, σ¹_{x_{R+1}}]‖ = 2^{R+2}:

the commutator with the far end sees the frontier word alone.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open UntouchedSites LocalPatches
noncomputable section

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance (K : ℕ) : CStarAlgebra (Reg K) where

section Frontier
variable {K : ℕ} (x : ℕ → Fin K) (R : ℕ)

/-- The bond σ¹ σ⁰ between consecutive sites of the path. -/
def pathBond (j : ℕ) : Reg K := spin (x j) 1*spin (x (j+1)) 0

/-- The chain of the first R+1 bonds of the path. -/
def pathChain : Reg K := ∑ j ∈ range (R+1), pathBond x j

/-- The string of σ² on the first k sites of the path. -/
def prefixWord : ℕ → Reg K
  | 0 => 1
  | k+1 => prefixWord k*spin (x k) 2

/-- The matrices commuting with the Pauli matrices of the sites x_k, …, x_{R+1}. -/
def behind (k : ℕ) : Subalgebra ℂ (Reg K) :=
  Subalgebra.centralizer ℂ {y | ∃ j a, k ≤ j ∧ j ≤ R+1 ∧ y=spin (x j) a}

variable {x R}

theorem mem_behind {k : ℕ} {Z : Reg K} :
    Z ∈ behind x R k ↔ ∀ j a, k ≤ j → j ≤ R+1 → Commute Z (spin (x j) a) := by
  rw [behind,Subalgebra.mem_centralizer_iff]
  constructor
  · intro h j a hk hj
    exact (h _ ⟨j,a,hk,hj,rfl⟩).symm
  · rintro h _ ⟨j,a,hk,hj,rfl⟩
    exact (h j a hk hj).eq.symm

theorem behind_mono {k k' : ℕ} (h : k ≤ k') {Z : Reg K} (hZ : Z ∈ behind x R k) :
    Z ∈ behind x R k' :=
  mem_behind.mpr fun j a hk hj => mem_behind.mp hZ j a (h.trans hk) hj

theorem spin_mem_unitary (v : Fin K) (a : Fin 3) : spin v a ∈ unitary (Reg K) := by
  have hs : star (spin v a)=spin v a := (finitePauliMatrix_isHermitian _).isSelfAdjoint.star_eq
  exact Unitary.mem_iff.mpr ⟨by rw [hs,spin_sq],by rw [hs,spin_sq]⟩

theorem prefixWord_mem_unitary : ∀ k, prefixWord x k ∈ unitary (Reg K)
  | 0 => one_mem _
  | k+1 => mul_mem (prefixWord_mem_unitary k) (spin_mem_unitary _ _)

theorem norm_pathChain_le : ‖pathChain x R‖ ≤ (R:ℝ)+1 := by
  have h1 (j : ℕ) : ‖pathBond x j‖ ≤ 1 := by
    have h := norm_mul_le (spin (x j) 1) (spin (x (j+1)) 0)
    rw [show ‖spin (x j) 1‖=1 from CStarRing.norm_of_mem_unitary (spin_mem_unitary _ _),
      show ‖spin (x (j+1)) 0‖=1 from CStarRing.norm_of_mem_unitary (spin_mem_unitary _ _),
      mul_one] at h
    exact h
  calc ‖pathChain x R‖ ≤ ∑ j ∈ range (R+1), ‖pathBond x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (R+1), (1:ℝ) := sum_le_sum fun j _ => h1 j
    _ = (R:ℝ)+1 := by rw [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]

section Distinct
variable (hx : ∀ i j, i ≤ R+1 → j ≤ R+1 → x i=x j → i=j)
include hx

theorem spin_mem_behind {i k : ℕ} (hik : i < k) (hi : i ≤ R+1) (a : Fin 3) :
    spin (x i) a ∈ behind x R k :=
  mem_behind.mpr fun j b hk hj => spin_comm (fun h => by
    have := hx i j hi hj h
    omega) a b

theorem prefixWord_mem_behind : ∀ k, k ≤ R+1 → prefixWord x k ∈ behind x R k
  | 0, _ => Subalgebra.one_mem _
  | k+1, h => Subalgebra.mul_mem _
      (behind_mono (Nat.le_succ k) (prefixWord_mem_behind k (by omega)))
      (spin_mem_behind hx (Nat.lt_succ_self k) (by omega) 2)

theorem pathBond_mem_behind {j k : ℕ} (hjk : j+1 < k) (hj : j+1 ≤ R+1) :
    pathBond x j ∈ behind x R k :=
  Subalgebra.mul_mem _ (spin_mem_behind hx (by omega) (by omega) 1) (spin_mem_behind hx hjk hj 0)

omit hx in
theorem commute_pathBond_of_behind {k j : ℕ} {Z : Reg K} (hZ : Z ∈ behind x R k) (hkj : k ≤ j)
    (hj : j ≤ R) : Commute Z (pathBond x j) :=
  (mem_behind.mp hZ j 1 hkj (by omega)).mul_right (mem_behind.mp hZ (j+1) 0 (by omega) (by omega))

omit hx in
private theorem bracket_chain (y : Reg K) :
    bracketStep ((-Complex.I) • pathChain x R) y=
      (-Complex.I) • ∑ j ∈ range (R+1), (y*pathBond x j-pathBond x j*y) := by
  rw [bracketStep,Matrix.mul_smul,Matrix.smul_mul,←smul_sub,pathChain,Matrix.mul_sum,
    Matrix.sum_mul,←sum_sub_distrib]

omit hx in
private theorem bracket_add (a y z : Reg K) :
    bracketStep a (y+z)=bracketStep a y+bracketStep a z := by
  simp only [bracketStep]
  noncomm_ring

omit hx in
private theorem bracket_smul (a y : Reg K) (c : ℂ) :
    bracketStep a (c • y)=c • bracketStep a y := by
  rw [bracketStep,bracketStep,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

/-- The bracket moves an operator behind k to one behind k+1. -/
theorem bracket_mem_behind {k : ℕ} {Z : Reg K} (hZ : Z ∈ behind x R k) :
    bracketStep ((-Complex.I) • pathChain x R) Z ∈ behind x R (k+1) := by
  rw [bracket_chain]
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun j hj => ?_) _
  have hjR : j ≤ R := by
    have := mem_range.mp hj
    omega
  rcases Nat.lt_or_ge j k with h | h
  · have hb := pathBond_mem_behind hx (show j+1 < k+1 by omega) (show j+1 ≤ R+1 by omega)
    have hZ' := behind_mono (Nat.le_succ k) hZ
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hZ' hb) (Subalgebra.mul_mem _ hb hZ')
  · rw [(commute_pathBond_of_behind hZ h hjR).eq,sub_self]
    exact Subalgebra.zero_mem _

/-- **One step of the frontier.** The bracket of the frontier word at x_k is
twice the frontier word at x_{k+1}, up to an operator behind k+1. -/
theorem bracket_frontier {k : ℕ} (hk : k ≤ R) :
    ∃ Z ∈ behind x R (k+1),
      bracketStep ((-Complex.I) • pathChain x R) (prefixWord x k*spin (x k) 0)=
        (2:ℂ) • (prefixWord x (k+1)*spin (x (k+1)) 0)+Z := by
  have hP := prefixWord_mem_behind hx k (by omega)
  have hsucc : prefixWord x (k+1)=prefixWord x k*spin (x k) 2 := rfl
  rw [hsucc]
  obtain ⟨P,hPd⟩ : ∃ P : Reg K, P=prefixWord x k := ⟨_,rfl⟩
  rw [←hPd] at hP ⊢
  have hW : P*spin (x k) 0 ∈ behind x R (k+1) :=
    Subalgebra.mul_mem _ (behind_mono (Nat.le_succ k) hP)
      (spin_mem_behind hx (Nat.lt_succ_self k) (by omega) 0)
  refine ⟨(-Complex.I) • ∑ j ∈ (range (R+1)).erase k,
    (P*spin (x k) 0*pathBond x j-pathBond x j*(P*spin (x k) 0)),?_,?_⟩
  · refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun j hj => ?_) _
    have hjk : j ≠ k := ne_of_mem_erase hj
    have hjR : j ≤ R := by
      have := mem_range.mp (mem_of_mem_erase hj)
      omega
    rcases Nat.lt_or_ge j k with h | h
    · have hb := pathBond_mem_behind hx (show j+1 < k+1 by omega) (show j+1 ≤ R+1 by omega)
      exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hW hb) (Subalgebra.mul_mem _ hb hW)
    · rw [(commute_pathBond_of_behind hW (show k+1 ≤ j by omega) hjR).eq,sub_self]
      exact Subalgebra.zero_mem _
  · rw [bracket_chain,←add_sum_erase (range (R+1)) _ (mem_range.mpr (show k < R+1 by omega)),
      smul_add]
    congr 1
    have c1 : Commute P (spin (x k) 1) := mem_behind.mp hP k 1 le_rfl (by omega)
    have c2 : Commute P (spin (x (k+1)) 0) := mem_behind.mp hP (k+1) 0 (by omega) (by omega)
    have hne : x (k+1) ≠ x k := fun h => by
      have := hx (k+1) k (by omega) (by omega) h
      omega
    have c3 : Commute (spin (x (k+1)) 0) (spin (x k) 0) := spin_comm hne 0 0
    have hb := spin_bracket (x k) 0
    simp only [zero_add] at hb
    have e : P*spin (x k) 0*pathBond x k-pathBond x k*(P*spin (x k) 0)=
        P*(spin (x k) 0*spin (x k) 1-spin (x k) 1*spin (x k) 0)*spin (x (k+1)) 0 := by
      unfold pathBond
      calc P*spin (x k) 0*(spin (x k) 1*spin (x (k+1)) 0)-
            spin (x k) 1*spin (x (k+1)) 0*(P*spin (x k) 0)
          =P*spin (x k) 0*spin (x k) 1*spin (x (k+1)) 0-
            spin (x k) 1*(spin (x (k+1)) 0*P)*spin (x k) 0 := by simp only [mul_assoc]
        _ = P*spin (x k) 0*spin (x k) 1*spin (x (k+1)) 0-
            spin (x k) 1*P*(spin (x (k+1)) 0*spin (x k) 0) := by
          rw [←c2.eq]
          simp only [mul_assoc]
        _ = P*spin (x k) 0*spin (x k) 1*spin (x (k+1)) 0-
            P*spin (x k) 1*spin (x k) 0*spin (x (k+1)) 0 := by
          rw [c3.eq,←c1.eq]
          simp only [mul_assoc]
        _ = _ := by noncomm_ring
    have hI : (-Complex.I)*(2*Complex.I)=(2:ℂ) := by
      linear_combination (-2:ℂ)*Complex.I_mul_I
    rw [e,hb,Matrix.mul_smul,Matrix.smul_mul,smul_smul,hI]

/-- **Nested brackets along the path.** -/
theorem iter_bracket_frontier : ∀ k, k ≤ R+1 → ∃ Z ∈ behind x R k,
    (bracketStep ((-Complex.I) • pathChain x R))^[k] (spin (x 0) 0)=
      (2:ℂ)^k • (prefixWord x k*spin (x k) 0)+Z
  | 0, _ => ⟨0,Subalgebra.zero_mem _,by
      rw [Function.iterate_zero,id_eq,pow_zero,one_smul,add_zero]
      exact (one_mul _).symm⟩
  | k+1, hk => by
    obtain ⟨Z,hZ,he⟩ := iter_bracket_frontier k (by omega)
    obtain ⟨Z',hZ',he'⟩ := bracket_frontier hx (show k ≤ R by omega)
    refine ⟨(2:ℂ)^k • Z'+bracketStep ((-Complex.I) • pathChain x R) Z,
      Subalgebra.add_mem _ (Subalgebra.smul_mem _ hZ' _) (bracket_mem_behind hx hZ),?_⟩
    rw [Function.iterate_succ_apply',he,bracket_add,bracket_smul,he',smul_add,smul_smul,pow_succ]
    abel

/-- **The far end sees the frontier word.** The commutator of the (R+1)-fold
bracket of σ⁰ at the start of the path with σ¹ at its end has norm 2^(R+2). -/
theorem norm_frontier_commutator :
    ‖(bracketStep ((-Complex.I) • pathChain x R))^[R+1] (spin (x 0) 0)*spin (x (R+1)) 1-
      spin (x (R+1)) 1*(bracketStep ((-Complex.I) • pathChain x R))^[R+1] (spin (x 0) 0)‖=
      2^(R+2) := by
  obtain ⟨Z,hZ,he⟩ := iter_bracket_frontier hx (R+1) le_rfl
  have hP := prefixWord_mem_behind hx (R+1) le_rfl
  have cZ : Commute Z (spin (x (R+1)) 1) := mem_behind.mp hZ (R+1) 1 le_rfl le_rfl
  have cP : Commute (prefixWord x (R+1)) (spin (x (R+1)) 1) :=
    mem_behind.mp hP (R+1) 1 le_rfl le_rfl
  have hb := spin_bracket (x (R+1)) 0
  simp only [zero_add] at hb
  have hu : prefixWord x (R+1)*spin (x (R+1)) 2 ∈ unitary (Reg K) :=
    prefixWord_mem_unitary (x := x) (R+2)
  obtain ⟨P,hPd⟩ : ∃ P : Reg K, P=prefixWord x (R+1) := ⟨_,rfl⟩
  rw [←hPd] at he cP hu
  have e : ((2:ℂ)^(R+1) • (P*spin (x (R+1)) 0)+Z)*spin (x (R+1)) 1-
      spin (x (R+1)) 1*((2:ℂ)^(R+1) • (P*spin (x (R+1)) 0)+Z)=
        ((2:ℂ)^(R+1)*(2*Complex.I)) • (P*spin (x (R+1)) 2) := by
    calc _ = (2:ℂ)^(R+1) • (P*spin (x (R+1)) 0*spin (x (R+1)) 1-
          spin (x (R+1)) 1*P*spin (x (R+1)) 0)+(Z*spin (x (R+1)) 1-spin (x (R+1)) 1*Z) := by
          rw [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
          simp only [mul_assoc]
          abel
      _ = (2:ℂ)^(R+1) • (P*(spin (x (R+1)) 0*spin (x (R+1)) 1-
          spin (x (R+1)) 1*spin (x (R+1)) 0)) := by
          rw [cZ.eq,sub_self,add_zero,←cP.eq]
          simp only [mul_sub,mul_assoc]
      _ = _ := by rw [hb,Matrix.mul_smul,smul_smul]
  rw [he,e,norm_smul,CStarRing.norm_of_mem_unitary hu,mul_one,norm_mul,norm_pow,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_two,pow_succ (2:ℝ) (R+1)]

end Distinct
end Frontier

#print axioms norm_frontier_commutator
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
