import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.OrderedTransfers.Products.Motion
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.OrderedTransfers.Detection
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # The product estimate for separated packets

At zero interpolation time all tests remain on disjoint blocks.
Moving their dynamics from the local packet to the full chain
costs just the commutator across each guard. -/
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers.Products
noncomputable section
open GaloisForLFunctions.RHTower
open SpanningDensity.FixedHorizon
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]

open Finset WeakBonds NormedSpace
variable {N n : ℕ} {a b c t : ℝ}

abbrev Reg (N : ℕ) := Mat (Fin N → Bool)

theorem size_one : size (1:Mat I)=1 :=
  norm_choiVector_eq_one Fintype.card_pos (by rw [Matrix.conjTranspose_one,one_mul])

def mean (X Y : Reg N) := ((X*Y).trace / (Fintype.card (Fin N → Bool):ℂ)).re

private theorem product_mean {X Y U : Reg N} {S : Finset (Fin N)}
    (hx : IsSiteSupported S X) (hy : IsSiteSupported S Y)
    (hu : IsSiteSupported Sᶜ U) :
    (inner ℂ (choiVector U) (choiVector (X*U*Y))).re=size U^2*mean X Y := by
  let D : ℂ := Fintype.card (Fin N → Bool)
  have hD : D ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h := disjoint_trace_product disjoint_compl_left (hu.conjTranspose.matrix_mul hu)
    (hx.matrix_mul hy)
  have hc := commute_of_isSiteSupported_disjoint disjoint_compl_right hx hu
  have e : inner ℂ (choiVector U) (choiVector (X*U*Y)) =
      inner ℂ (choiVector U) (choiVector U)*((X*Y).trace/D) := by
    rw [inner_choiVector Fintype.card_pos,inner_choiVector Fintype.card_pos,hc.eq,
      mul_assoc U,←mul_assoc Uᴴ U]
    change (Uᴴ*U*(X*Y)).trace/D=(Uᴴ*U).trace/D*((X*Y).trace/D)
    rw [div_mul_div_comm,←h]
    change _=D*(Uᴴ*U*(X*Y)).trace/(D*D)
    field_simp
  rw [e,inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow,Complex.ofReal_mul_re]
  rfl

theorem supported_stack {S : Finset (Fin N)} {P B : J → Reg N} {l : List J} {A : Reg N}
    (hp : ∀ i ∈ l, IsSiteSupported S (P i) ∧ IsSiteSupported S (B i))
    (ha : IsSiteSupported S A) : IsSiteSupported S (stack a P B l A) := by
  induction l generalizing A with
  | nil => exact ha
  | cons i l ih =>
    obtain ⟨hx,hy⟩ := hp i (by simp)
    exact ih (fun j hj => hp j (List.mem_cons_of_mem i hj))
      (ha.add (((hx.matrix_mul ha).matrix_mul hy).complex_smul _))

theorem initial {P B : J → Reg N} {S : J → Finset (Fin N)} (l : List J)
    (ha : 0 ≤ a) (hi : ∀ i ∈ l, Spin (P i) ∧ Spin (B i) ∧
      IsSiteSupported (S i) (P i) ∧ IsSiteSupported (S i) (B i) ∧ c ≤ mean (P i) (B i))
    (hj : l.Pairwise fun i j => Disjoint (S i) (S j))
    (hc : 0 ≤ 1+a^2-2*a*c) :
    size (stack (-a) P B l 1)^2 ≤ (1+a^2-2*a*c)^l.length := by
  induction l with
  | nil => rw [stack,List.length_nil,size_one,one_pow,pow_zero]
  | cons i l ih =>
    obtain ⟨hP,hB,hx,hy,hm⟩ := hi i (by simp)
    obtain ⟨hd,hl⟩ := List.pairwise_cons.mp hj
    have hk (j) (h : j ∈ l) := hi j (List.mem_cons_of_mem i h)
    let U := stack (-a) P B l 1
    have hu : IsSiteSupported (S i)ᶜ U := by
      apply supported_stack _ ((isSiteSupported_one (B:=fun _ : Fin N => Bool)).mono (empty_subset _))
      intro j hj
      have h := subset_compl_iff_disjoint_left.mpr (hd j hj)
      exact ⟨(hk j hj).2.2.1.mono h,(hk j hj).2.2.2.1.mono h⟩
    rw [commute_head _ _ _ _ _ _
      (fun j h => commute_of_isSiteSupported_disjoint (hd j h) hx (hk j h).2.2.1)
      (fun j h => commute_of_isSiteSupported_disjoint (hd j h) hy (hk j h).2.2.2.1),
      tilt_sq _ hP hB,product_mean hx hy hu,List.length_cons,pow_succ,neg_sq]
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih hk hl) hc)
    change (1+a^2)*size U^2+2*(-a)*(size U^2*mean (P i) (B i)) ≤
      size U^2*(1+a^2-2*a*c)
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ a*size U^2 by positivity)]

def backward (H X : Mat I) (u : ℝ) :=
  star (unitaryEvolution H u)*X*unitaryEvolution H u

def interpolate (H K X : Mat I) (t u : ℝ) :=
  backward H (backward K X (t-u)) u

def scatter (H X : Mat I) := X*((-Complex.I) • H)-((-Complex.I) • H)*X

private theorem derivative {H K X : Mat I} (h : IsSelfAdjoint H) (k : IsSelfAdjoint K)
    (t u : ℝ) :
    HasDerivAt (interpolate H K X t)
      (backward H (scatter (H-K) (backward K X (t-u))) u) u := by
  let W (s : ℝ) := unitaryEvolution K (t-s)
  let U (s : ℝ) := unitaryEvolution H s
  let D := (-Complex.I) • (H-K)
  let A (s : ℝ) := W s * U s
  have hW : HasDerivAt W (-(W u*((-Complex.I) • K))) u := by
    have hh := (hasDerivAt_exp_smul_const ((-Complex.I) • K) (t-u)).scomp u
      ((hasDerivAt_id' u).const_sub t)
    simpa only [neg_smul,one_smul,Function.comp_def,W,unitaryEvolution] using hh
  have hU : HasDerivAt U (((-Complex.I) • H)*U u) u :=
    hasDerivAt_exp_smul_const' ((-Complex.I) • H) u
  have ha : HasDerivAt A (W u*D*U u) u := by
    have hmul : W u*D*U u=(-(W u*((-Complex.I) • K)))*U u+W u*(((-Complex.I) • H)*U u) := by
      rw [show D=(-Complex.I) • H-(-Complex.I) • K from smul_sub ..,mul_sub,sub_mul,neg_mul,
        ←mul_assoc (W u) ((-Complex.I) • H)]
      abel
    rw [hmul]
    exact hW.fun_mul hU
  have he : interpolate H K X t = fun s => star (A s)*X*A s := by
    funext s
    simp only [interpolate,backward,W,U,A,star_mul,mul_assoc]
  have hs : star D= -D := by
    unfold D
    rw [star_smul,(h.sub k).star_eq]
    simp
  rw [he]
  have hd := (ha.star.mul_const X).fun_mul ha
  have eq : star (W u*D*U u)*X*A u+star (A u)*X*(W u*D*U u) =
      backward H (scatter (H-K) (backward K X (t-u))) u := by
    change _=star (U u)*((star (W u)*X*W u)*D-D*(star (W u)*X*W u))*U u
    simp only [A,star_mul,hs,neg_mul,mul_neg,mul_sub,sub_mul,mul_assoc]
    abel
  rw [←eq]
  exact hd

theorem scatter_bound {A X : Mat I} (hX : ‖X‖ ≤ 1) : ‖scatter A X‖ ≤ 2*‖A‖ := by
  let D := (-Complex.I) • A
  have hd : ‖D‖=‖A‖ := by unfold D; rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
  have h₁ : ‖X*D‖ ≤ ‖A‖ := (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right hX
    (norm_nonneg D)).trans_eq ((one_mul _).trans hd))
  have h₂ : ‖D*X‖ ≤ ‖A‖ := (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_left hX
    (norm_nonneg D)).trans_eq ((mul_one _).trans hd))
  exact (norm_sub_le ..).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

private theorem supported_backward {H X : Reg N} {S : Finset (Fin N)}
    (hh : IsSiteSupported S H) (hx : IsSiteSupported S X) (u : ℝ) :
    IsSiteSupported S (backward H X u) := by
  have hv := isSiteSupported_unitaryEvolution hh u
  exact (hv.conjTranspose.matrix_mul hx).matrix_mul hv

open private supported_sum supported_pauli from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.Packets

private theorem supported_edge {S : Finset (Fin (n+2))} (u : PathShell n) {a : Fin (n+1)}
    (hl : a.castSucc ∈ S) (hr : a.succ ∈ S) :
    IsSiteSupported S (edgePart u a) := by
  apply supported_sum
  intro p _
  apply supported_pauli
  intro v hv
  have h₁ : v ≠ a.castSucc := fun h => hv (h ▸ hl)
  have h₂ : v ≠ a.succ := fun h => hv (h ▸ hr)
  simp [couplingWord,h₁,h₂]

/-- The exterior terms cancel exactly. The edge operators are
supported on the packet enlarged by a single site on either side. -/
theorem scatter_packet (u : PathShell n) {l h : Fin (n+1)} (hl : l < h)
    {X : Reg (n+2)} (hx : IsSiteSupported (middleBlock l h) X) :
    scatter (pathHamiltonian u-packet u (middleBlock l h)) X =
      scatter (edgePart u l+edgePart u h) X := by
  let O := packet u (leftBlock l)+packet u (rightBlock h)
  have hd : Disjoint (leftBlock l ∪ rightBlock h) (middleBlock l h) := by
    apply disjoint_left.mpr
    intro v hv hm
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hm
    rcases mem_union.mp hv with ha'|hb'
    · exact ha.not_ge (mem_Iic.mp ha')
    exact (mem_Ioi.mp hb').not_ge hb
  have ho : IsSiteSupported (leftBlock l ∪ rightBlock h) O :=
    ((packet_supported u _).mono subset_union_left).add
      ((packet_supported u _).mono subset_union_right)
  have hc := (commute_of_isSiteSupported_disjoint hd.symm hx ho).smul_right (-Complex.I)
  have he : pathHamiltonian u-packet u (middleBlock l h) = O+(edgePart u l+edgePart u h) := by
    rw [←sub_three_packets u hl]
    unfold O
    abel
  rw [he,scatter,scatter,smul_add,mul_add,add_mul,hc.eq]
  abel

def guarded (a z : Fin (n+1)) (S : Finset (Fin (n+2))) :=
  a < z ∧ middleBlock a z ⊆ S ∧ a.castSucc ∈ S ∧ a.succ ∈ S ∧ z.castSucc ∈ S ∧ z.succ ∈ S

theorem supported_scatter (u : PathShell n) {l h : Fin (n+1)} {S : Finset (Fin (n+2))}
    (g : guarded l h S) {X : Reg (n+2)} (hx : IsSiteSupported (middleBlock l h) X) :
    IsSiteSupported S (scatter (edgePart u l+edgePart u h) X) := by
  have he := ((supported_edge u g.2.2.1 g.2.2.2.1).add
    (supported_edge u g.2.2.2.2.1 g.2.2.2.2.2)).complex_smul (-Complex.I)
  have hy := hx.mono g.2.1
  unfold scatter
  rw [sub_eq_add_neg,←neg_one_smul ℂ]
  exact (hy.matrix_mul he).add ((he.matrix_mul hy).complex_smul _)

private theorem backward_zero (H X : Mat I) : backward H X 0=X := by
  rw [backward,unitaryEvolution,zero_smul,NormedSpace.exp_zero,star_one,one_mul,mul_one]

/-- Local signal and a boundary cost control the full tilted
norm, without an additive localization error. -/
theorem from_packets (u : PathShell n) (l : List J)
    (X B : J → Reg (n+2)) (r z : J → Fin (n+1)) (S : J → Finset (Fin (n+2)))
    (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hc : 0 ≤ 1+a^2-2*a*c)
    (hi : ∀ i ∈ l, Spin (X i) ∧ Spin (B i) ∧ guarded (r i) (z i) (S i) ∧
      IsSiteSupported (middleBlock (r i) (z i)) (X i) ∧ IsSiteSupported (S i) (B i) ∧
      2*(‖edgePart u (r i)‖+‖edgePart u (z i)‖) ≤ b ∧
      c ≤ mean (backward (packet u (middleBlock (r i) (z i))) (X i) t) (B i))
    (hj : l.Pairwise fun i j => Disjoint (S i) (S j)) :
    size (stack (-a) X B l (unitaryEvolution (pathHamiltonian u) t))^2 ≤
      (1+a^2-2*a*c)^l.length * Real.exp (l.length*(2*b)*t)^2 := by
  let H := pathHamiltonian u
  let M i := middleBlock (r i) (z i)
  let K i := packet u (M i)
  let D i := edgePart u (r i)+edgePart u (z i)
  let Y i (s : ℝ) := backward (K i) (X i) (t-s)
  let P i := interpolate H (K i) (X i) t
  let R i (s : ℝ) := backward H (scatter (D i) (Y i s)) s
  have hH : IsSelfAdjoint H := isSelfAdjoint_pathHamiltonian _
  have hK (i) : IsSelfAdjoint (K i) := packet_selfAdjoint _ _
  have hU (s) := unitaryEvolution_mem_unitary hH s
  have hy (i) (h : i ∈ l) (s) : Spin (Y i s) :=
    (hi i h).1.pull (unitaryEvolution_mem_unitary (hK _) _)
  have hs (i) (h : i ∈ l) (s) : IsSiteSupported (M i) (Y i s) :=
    supported_backward (packet_supported _ _) (hi i h).2.2.2.1 _
  have hs' (i) (h : i ∈ l) (s) : IsSiteSupported (S i) (Y i s) :=
    (hs i h s).mono (hi i h).2.2.1.2.1
  have h₀ : size (stack (-a) (fun i => P i 0) B l 1)^2 ≤ (1+a^2-2*a*c)^l.length := by
    apply initial l ha _ hj hc
    intro i h
    obtain ⟨_,hb,_,_,hb',_,hm⟩ := hi i h
    change Spin (backward H (Y i 0) 0) ∧ Spin (B i) ∧ IsSiteSupported (S i) (backward H (Y i 0) 0) ∧
      IsSiteSupported (S i) (B i) ∧ c ≤ mean (backward H (Y i 0) 0) (B i)
    rw [backward_zero]
    exact ⟨hy i h _,hb,hs' i h _,hb',by simpa only [Y,K,M,sub_zero] using hm⟩
  have h₁ := transport (P:=P) (R:=R) (B:=B) (b:=b) ht (a:= -a)
    (by rwa [abs_neg,abs_of_nonneg ha]) l
  have test (s : ℝ) (i) (h : i ∈ l) : HasDerivAt (P i) (R i s) s ∧
      ‖P i s‖ ≤ 1 ∧ ‖B i‖ ≤ 1 ∧ ‖R i s‖ ≤ b := by
    obtain ⟨_,hb,hg,_,_,hd,_⟩ := hi i h
    refine ⟨?_,((hy i h s).pull (hU s)).contract,hb.contract,?_⟩
    · have hh := derivative (X:=X i) hH (hK i) t s
      change HasDerivAt (P i) (backward H (scatter (H-K i) (Y i s)) s) s at hh
      rw [show scatter (H-K i) (Y i s)=scatter (D i) (Y i s) from scatter_packet u hg.1 (hs i h s)] at hh
      exact hh
    · unfold R backward
      rw [CStarRing.norm_mul_mem_unitary _ (hU _),
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hU _))]
      exact (scatter_bound (hy i h s).contract).trans
        ((mul_le_mul_of_nonneg_left (norm_add_le ..) two_pos.le).trans hd)
  have h₂ := h₁ test (fun s => hj.imp_of_mem (by
    intro i j hi' hj' hd
    have hd' := supported_scatter u (hi i hi').2.2.1 (hs i hi' s)
    exact ⟨pull_commute (hU _) (commute_of_isSiteSupported_disjoint hd (hs' i hi' s) (hs' j hj' s)),
      pull_commute (hU _) (commute_of_isSiteSupported_disjoint hd hd' (hs' j hj' s)),
      commute_of_isSiteSupported_disjoint hd (hi i hi').2.2.2.2.1 (hi j hj').2.2.2.2.1⟩))
  have he : (fun i => P i t) = fun i => star (unitaryEvolution H t)*X i*unitaryEvolution H t := by
    funext i
    rw [show P i t=backward H (backward (K i) (X i) (t-t)) t from rfl,sub_self,backward_zero]
    rfl
  rw [he,←pulled_size _ _ _ _ (hU _)] at h₂
  have hsq := pow_le_pow_left₀ (size_nonneg _) h₂ 2
  rw [mul_pow] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _))

#print axioms from_packets

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers.Products

/-! ## Converting biased probes into exponential suppression

Positive signal wins at first order in the bias. The fair tests
on the circuit lose only at second order. The weak boundary cost
is chosen smaller than that second order. -/
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers.Products
noncomputable section
open GaloisForLFunctions.RHTower
open SpanningDensity.FixedHorizon
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]

variable {m : ℕ} {a b t : ℝ}
private theorem deficit (ha : 0 < a) (hs : a ≤ 1/8) :
    (1+a^2-2*a*(4*a))*(1+a^2) ≤ (1-a^2)^2*Real.exp (-(2*a^2)) := by
  have h₁ : a^2 ≤ 1 := by nlinarith only [hs,ha]
  have h₂ : a^6 ≤ a^2 := by
    rw [show 6=2+2*2 by norm_num,pow_add,pow_mul]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (sq_nonneg _) h₁)
  have he := Real.add_one_le_exp (-(2*a^2))
  apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  linarith only [h₂,sq_nonneg a,sq_nonneg (a^2)]

private theorem reduce (ha : 0 < a) (hs : a ≤ 1/8) (hb : 4*b*t ≤ a^2) (v x y : ℝ)
    (hv : 0 ≤ v) (h : (1-a^2)^m*v ≤ x*y)
    (hx : x^2 ≤ (1+a^2-2*a*(4*a))^m*Real.exp ((m:ℝ)*(2*b)*t)^2)
    (hy : y^2=(1+a^2)^m) :
    v ≤ Real.exp (-(a^2/2)*m) := by
  have h₀ : 0 < 1-a^2 := by nlinarith only [ha,hs]
  have h₁ : 0 ≤ 1+a^2-2*a*(4*a) := by nlinarith only [ha,hs]
  have h₂ : 0 ≤ (1-a^2)^m*v := mul_nonneg (pow_nonneg h₀.le _) hv
  have h₃ := pow_le_pow_left₀ h₂ h 2
  have h₄ := pow_le_pow_left₀ (mul_nonneg h₁ (by positivity)) (deficit ha hs) m
  rw [mul_pow,mul_pow] at h₄
  rw [mul_pow,mul_pow,hy] at h₃
  have h₅ : Real.exp (-(2*a^2))^m*Real.exp ((m:ℝ)*(2*b)*t)^2 ≤
      Real.exp (-(a^2/2)*m)^2 := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  apply le_of_mul_le_mul_left _ (pow_pos (pow_pos h₀ m) 2)
  apply (h₃.trans (mul_le_mul_of_nonneg_right hx (by positivity))).trans
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)).trans
  rw [mul_assoc,←pow_mul,←pow_mul (1-a^2),Nat.mul_comm 2 m]
  exact mul_le_mul_of_nonneg_left h₅ (by positivity)

/-- It is enough to find the triangular flip witnesses in the
actual circuit. The circuit size does not enter this theorem. -/
theorem bound {n : ℕ} (u : PathShell n) (l : List J)
    (X B Q : J → Reg (n+2)) (r z : J → Fin (n+1)) (S : J → Finset (Fin (n+2)))
    {C : Reg (n+2)} (hC : C ∈ unitary _)
    (ht : 0 ≤ t) (ha : 0 < a) (hs : a ≤ 1/8) (hb : 4*b*t ≤ a^2)
    (hi : ∀ i ∈ l, Spin (X i) ∧ Spin (B i) ∧ guarded (r i) (z i) (S i) ∧
      IsSiteSupported (WeakBonds.middleBlock (r i) (z i)) (X i) ∧ IsSiteSupported (S i) (B i) ∧
      2*(‖edgePart u (r i)‖+‖edgePart u (z i)‖) ≤ b ∧
      4*a ≤ mean (backward (WeakBonds.packet u (WeakBonds.middleBlock (r i) (z i))) (X i) t) (B i))
    (hj : l.Pairwise fun i j => Disjoint (S i) (S j))
    (hq : ∀ i ∈ l, Spin (Q i) ∧ Commute (Q i) (star C*X i*C) ∧ Q i*B i=-(B i*Q i))
    (hk : l.Pairwise fun i j => Commute (Q i) (star C*X j*C) ∧ Commute (Q i) (B j)) :
    ‖inner ℂ (choiVector (unitaryEvolution (pathHamiltonian u) t)) (choiVector C)‖ ≤
      Real.exp (-(a^2/2)*l.length) := by
  have hw := pairing a X B l (fun i h => (hi i h).1) (fun i h => (hi i h).2.1)
    (unitaryEvolution (pathHamiltonian u) t) C
  have hm := from_packets u l X B r z S ht ha.le (hs.trans (by norm_num))
    (by nlinarith only [hs,ha]) hi hj
  apply reduce ha hs hb _ _ _ (norm_nonneg _) hw hm
  rw [pulled_size a X B l hC]
  refine fair a _ B Q l (fun i h => ⟨(hi i h).1.pull hC,(hi i h).2.1,hq i h⟩) ?_
  have hX (i) (h : i ∈ l) : IsSiteSupported (S i) (X i) :=
    (hi i h).2.2.2.1.mono (hi i h).2.2.1.2.1
  apply (hj.and hk).imp_of_mem
  intro i j hi' hj' h
  exact ⟨pull_commute hC (commute_of_isSiteSupported_disjoint h.1 (hX i hi') (hX j hj')),
    commute_of_isSiteSupported_disjoint h.1 (hi i hi').2.2.2.2.1 (hi j hj').2.2.2.2.1,h.2⟩

#print axioms bound

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers.Products
