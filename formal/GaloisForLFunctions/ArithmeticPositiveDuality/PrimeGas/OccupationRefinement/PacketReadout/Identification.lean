import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Tomography

/-! # Which rational amplitudes can be read from one prime species? -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

open Finset ModeCapacities SquareTest UniversalResponse

private def referenceResponse : Response :=
  ⟨fun x => (Real.sqrt x:ℂ),fun x hx y _ => by
    simp only [Real.sqrt_mul hx.1.le,Complex.ofReal_mul],
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<1/2)).ne'⟩

private theorem reference_weight {x : ℝ} (hx : 0<x) : W referenceResponse x=x := by
  have sqrtWeight (a : ℝ) (ha : 0<a) : ReferenceDuration.weight referenceResponse.val a=a := by
    change ‖(Real.sqrt a:ℂ)‖^2=a
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ha.le]
  change ReferenceDuration.weight referenceResponse.val (x/(1+x))/ReferenceDuration.weight referenceResponse.val (1/(1+x))=x
  rw [sqrtWeight _ (div_pos hx (add_pos zero_lt_one hx)),sqrtWeight _ (one_div_pos.mpr (add_pos zero_lt_one hx)),
    div_div_div_cancel_right₀ (add_pos zero_lt_one hx).ne',div_one]

private theorem ordinary_row (y : ℝ) (k : ℕ) : row referenceResponse y k=(1+y)^k := by
  calc
    _ = ∑ j∈range (k+1), (k.choose j:ℝ)*y^j := by
      apply sum_congr rfl
      intro j hj
      rw [reference_weight (Nat.cast_pos.mpr (Nat.choose_pos (mem_range_succ_iff.mp hj)))]
    _ = _ := by simpa only [one_pow,mul_one,mul_comm,add_comm] using (add_pow y (1:ℝ) k).symm

/-- The experimental prediction obtained by treating k particles separately. -/
def passes (A : Response) (u v : ℕ → ℝ) (p : Nat.Primes) (k : ℕ) :=
  stay A u v (rayState p k)=(stay A u v (rayState p 1))^k

/-- Two instruments can be compared at different splits and on different prime species. -/
theorem packet_tomography (A B : Response) {u v u' v' : ℕ → ℝ} (hu : positive u) (hv : positive v)
    (hu' : positive u') (hv' : positive v') (p q : Nat.Primes) (N : ℕ+) :
    (∀ k≤N.val, stay A u v (rayState p k)=stay B u' v' (rayState q k)) ↔
      W A (u p.val/v p.val)=W B (u' q.val/v' q.val) ∧
      ∀ j, 0<j → j≤N.val → W A (j:ℝ)=W B (j:ℝ) := by
  simp only [packet_reading A hu hv,packet_reading B hu' hv',one_div,inv_inj]
  exact finite_rows A B (W_pos A (div_pos (hu p) (hv p))) N

theorem finite_packet_test (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes) (N : ℕ+) :
    (∀ k≤N.val, passes A u v p k) ↔ ∀ j, 0<j → j≤N.val → W A (j:ℝ)=(j:ℝ) := by
  let y := W A (u p.val/v p.val)
  have reading (k : ℕ) : passes A u v p k ↔ row A y k=row referenceResponse y k := by
    rw [passes,packet_reading A hu hv p k,packet_reading A hu hv p 1,row_one,div_pow,one_pow,ordinary_row]
    simp only [y,one_div,inv_inj]
  simp only [reading]
  have comp := finite_rows A referenceResponse (z:=y) (W_pos A (div_pos (hu p) (hv p))) N
  constructor
  · intro h j hj bound
    exact ((comp.mp h).2 j hj bound).trans (reference_weight (Nat.cast_pos.mpr hj))
  · intro h
    exact comp.mpr ⟨rfl,fun j hj bound => (h j hj bound).trans (reference_weight (Nat.cast_pos.mpr hj)).symm⟩

/-- The squared amplitude equals the share on every positive rational input up to one. -/
def rationalLaw (A : Response) := ∀ m n : ℕ+, m≤n →
  ReferenceDuration.weight A.val ((m.val:ℝ)/n.val)=(m.val:ℝ)/n.val

theorem integer_iff_rational (A : Response) :
    (∀ j : ℕ, 0<j → W A (j:ℝ)=(j:ℝ)) ↔ rationalLaw A := by
  have share {m n : ℕ+} (h : m≤n) : (m.val:ℝ)/n.val∈Shares :=
    ⟨div_pos (Nat.cast_pos.mpr m.pos) (Nat.cast_pos.mpr n.pos),
      (div_le_one (Nat.cast_pos.mpr n.pos)).mpr (Nat.cast_le.mpr h)⟩
  constructor
  · intro law m n h
    rw [←W_share A (share h),W_div A (Nat.cast_pos.mpr m.pos) (Nat.cast_pos.mpr n.pos),law _ m.pos,law _ n.pos]
  · intro law j hj
    let n : ℕ+ := ⟨j,hj⟩
    have le : (1:ℕ+)≤n := n.property
    have eqn := (W_share A (share le)).trans (law 1 n le)
    rw [show (1:ℕ+).val=1 from rfl,Nat.cast_one] at eqn
    change W A ((1:ℝ)/(j:ℝ))=1/(j:ℝ) at eqn
    rw [W_div A zero_lt_one (Nat.cast_pos.mpr hj),W_one,one_div,one_div,inv_inj] at eqn
    exact eqn

/-- A single apparatus and one prime species detect the entire rational Born law. -/
theorem packets_iff_rational (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes) :
    (∀ k, passes A u v p k) ↔ rationalLaw A := by
  rw [←integer_iff_rational]
  constructor
  · intro h j hj
    exact (finite_packet_test A hu hv p ⟨j,hj⟩).mp (fun k _ => h k) j hj le_rfl
  · intro h k
    exact (finite_packet_test A hu hv p ⟨k+1,Nat.succ_pos _⟩).mpr (fun j hj _ => h j hj) k (Nat.le_succ _)

#print axioms packet_tomography
#print axioms finite_packet_test
#print axioms integer_iff_rational
#print axioms packets_iff_rational

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
