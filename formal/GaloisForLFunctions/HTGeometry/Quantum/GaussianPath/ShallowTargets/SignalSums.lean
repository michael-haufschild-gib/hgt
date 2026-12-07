import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LocalityInequality

/-!
# Signals add up

Rotation near a symmetry. Let X be self-adjoint, W a unitary commuting with
X and P any unitary. Then

  4 (1 - ‖W - P‖²/2) ‖X - P X P*‖² ≤ π² ‖[X, P X P*]‖.

For X = H and W the evolution at any date this is the energy rotation law;
the proof only uses that W commutes with the flow of X. In particular a
unitary of spread R near any unitary commuting with the chain (a limit of
the orbit, a function of H, a symmetry) changes the energy by O(R).

Windowed signals. Let b_j be Hermitian contractions on pairwise disjoint
windows, B their sum, and C a unitary moving each b_j inside its window. If
a unitary M commuting with B has ‖M - C‖² ≤ 2(1-δ), then

  δ ‖C B C* - B‖ ≤ π²/2,

with no dependence on the number of windows: the commutator of B with
C B C* - B is a sum over windows, at most twice the norm of C B C* - B. Since
the window pieces of C B C* - B add up to at most twice its norm, the
signals C b_j C* - b_j, measured by any contractions, sum to at most π²/δ.

For a unitary V of spread R and a unitary A acting at distance more than R
from all the b_j, the conjugate V A V* commutes with B. So if U is close to
V and U A U* is close to such a C, the signals that U sends from the support
of A to the b_j have bounded sum: many weak signals beyond distance R
exclude every unitary of spread R, whatever its number of gates.
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open SparseWords EnergyRotation
noncomputable section
open private echo_lower price_of_echo phase_smul_unitary from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.SqrtTwoRotation
open private flow_add flow_split from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.EnergyRotation.PhysicalEcho

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

/-- **Rotation near a symmetry.** A unitary P at distance ρ from a unitary
commuting with the self-adjoint X moves X by an amount controlled by the
commutator of X with its image, with the factor 1-ρ²/2. -/
theorem symmetry_rotation {n : ℕ} (X : selfAdjoint (Reg n)) {W P : Reg n}
    (hW : W ∈ unitary (Reg n)) (hP : P ∈ unitary (Reg n)) (hc : W*X.val=X.val*W) :
    4*(1-‖W-P‖^2/2)*‖X.val-P*X.val*star P‖^2 ≤
      π^2*‖X.val*(P*X.val*star P)-P*X.val*star P*X.val‖ := by
  obtain ⟨B,hBdef⟩ : ∃ B : Reg n, B=P*X.val*star P := ⟨_,rfl⟩
  rw [←hBdef]
  have hB : IsSelfAdjoint B := by
    rw [hBdef]
    dsimp only [IsSelfAdjoint]
    rw [star_mul,star_mul,star_star,X.2.star_eq,mul_assoc]
  let A : selfAdjoint (Reg n) := ⟨X.val-B,X.2.sub hB⟩
  by_cases hN : ‖A.val‖=0
  · change _*‖A.val‖^2 ≤ _
    rw [hN,zero_pow (by decide),mul_zero]
    positivity
  have hpos := lt_of_le_of_ne (norm_nonneg A.val) (Ne.symm hN)
  let s := π/‖A.val‖
  let G := unitaryEvolution X.val s
  let R := unitaryEvolution B (-s)
  let Y := unitaryEvolution A.val s
  have hG : G ∈ unitary (Reg n) := unitaryEvolution_mem_unitary X.2 s
  have hR : R ∈ unitary (Reg n) := unitaryEvolution_mem_unitary hB (-s)
  have hY : Y ∈ unitary (Reg n) := unitaryEvolution_mem_unitary A.2 s
  -- a unitary commuting with X commutes with its flow
  have hcomm : G*W=W*G :=
    ((((show Commute W X.val from hc).smul_right (-Complex.I)).smul_right s).exp_right.eq).symm
  have hcan : unitaryEvolution B s*R=1 := by
    have h : unitaryEvolution B s*unitaryEvolution B (-s)=1 := by
      simpa only [add_neg_cancel,unitaryEvolution,zero_smul,NormedSpace.exp_zero] using
        flow_add ⟨B,hB⟩ s (-s)
    exact h
  -- the flow of B is the conjugated flow of X
  have hconj : unitaryEvolution B s=P*G*star P := by
    have hu : IsUnit P := ⟨⟨P,star P,hP.2,hP.1⟩,rfl⟩
    have hinv := inv_eq_star_of_mem_unitary hP
    rw [hBdef,←hinv,unitaryEvolution_conj P X.val hu s]
  have hfac : G*R+1=(G*P+P*G)*(star P*R) := by
    have h : (G*P+P*G)*(star P*R)=G*(P*star P)*R+P*G*star P*R := by noncomm_ring
    rw [h,Unitary.mul_star_self_of_mem hP,mul_one,←hconj,hcan]
  have herr : ‖G*R-Y‖ ≤ s^2/2*‖X.val*B-B*X.val‖ :=
    flow_split X.val B X.2 hB s (div_pos pi_pos hpos).le
  have hecho := echo_lower hG hR hP hW hY hcomm hfac (spectral_peak A hpos)
  exact price_of_echo hpos (hecho.trans herr)

/-- A unitary of spread R at squared distance 2(1-δ) from any unitary
commuting with the chain, up to a phase, changes the energy by at most
189 π² (R+1) b/δ. -/
theorem bounded_energy_change_near_symmetry {n : ℕ} (u : PathShell n) {V W : Reg (n+2)}
    (hV : V ∈ unitary (Reg (n+2))) (hW : W ∈ unitary (Reg (n+2)))
    (hc : W*pathHamiltonian u=pathHamiltonian u*W) {R : ℕ} (hs : HasSpread R V) (z : ℂ)
    (hz : ‖z‖=1) {δ : ℝ} (hfit : ‖W-z • V‖^2 ≤ 2*(1-δ)) {b : ℝ} (hb : ∀ l, |u l| ≤ b) :
    δ*‖pathHamiltonian u*V-V*pathHamiltonian u‖ ≤ 189*π^2*(R+1)*b := by
  have hP : z • V ∈ unitary (Reg (n+2)) := phase_smul_unitary hV hz
  have hzz : z*star z=1 := by
    rw [Complex.star_def,Complex.mul_conj',hz]
    norm_num
  have hconj : z • V*pathHamiltonian u*star (z • V)=V*pathHamiltonian u*star V := by
    rw [star_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hzz,one_smul]
  have hrot : 4*(1-‖W-z • V‖^2/2)*
      ‖pathHamiltonian u-z • V*pathHamiltonian u*star (z • V)‖^2 ≤
      π^2*‖pathHamiltonian u*(z • V*pathHamiltonian u*star (z • V))-
        z • V*pathHamiltonian u*star (z • V)*pathHamiltonian u‖ :=
    symmetry_rotation ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩ hW hP hc
  rw [hconj] at hrot
  have h1 := mul_le_mul_of_nonneg_right
    (by linarith only [hfit] : 4*δ ≤ 4*(1-‖W-z • V‖^2/2))
    (sq_nonneg ‖pathHamiltonian u-V*pathHamiltonian u*star V‖)
  exact bounded_change_of_rotation u hV hs (h1.trans hrot) hb

section Signals
variable {K : ℕ}

/-- **Signals add up.** Hermitian contractions b_j on pairwise disjoint
windows, a unitary C moving each b_j inside its window, and a unitary M
commuting with the sum B at squared distance 2(1-δ) from C: the total change
of B has norm at most π²/(2δ), and the changes of the b_j, measured by any
contractions, sum to at most π²/δ. -/
theorem windowed_signal_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset (Fin K)) (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (b : ι → Reg K) (hb : ∀ j, (b j).IsHermitian) (hb1 : ∀ j, ‖b j‖ ≤ 1)
    (hbS : ∀ j, IsSiteSupported (S j) (b j)) {C M : Reg K} (hC : C ∈ unitary (Reg K))
    (hM : M ∈ unitary (Reg K)) (hCS : ∀ j, IsSiteSupported (S j) (C*b j*star C))
    (hMB : M*(∑ j, b j)=(∑ j, b j)*M) {δ : ℝ} (hfit : ‖M-C‖^2 ≤ 2*(1-δ)) :
    δ*‖C*(∑ j, b j)*star C-∑ j, b j‖ ≤ π^2/2 ∧
    ∀ G : ι → Reg K, (∀ j, ‖G j‖ ≤ 1) →
      δ*∑ j, ‖G j*(C*b j*star C-b j)-(C*b j*star C-b j)*G j‖ ≤ π^2 := by
  classical
  obtain ⟨B,hBdef⟩ : ∃ B : Reg K, B=∑ j, b j := ⟨_,rfl⟩
  rw [←hBdef] at hMB ⊢
  have hBh : B.IsHermitian := by
    rw [hBdef]
    exact Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ => h₁.add h₂)
      Matrix.isHermitian_zero fun j _ => hb j
  have hBsa : IsSelfAdjoint B := Matrix.isHermitian_iff_isSelfAdjoint.mp hBh
  have hdh (j : ι) : (C*b j*star C-b j).IsHermitian :=
    (Matrix.isHermitian_mul_mul_conjTranspose C (hb j)).sub (hb j)
  have hdS (j : ι) : IsSiteSupported (S j) (C*b j*star C-b j) := by
    rw [sub_eq_add_neg]
    exact (hCS j).add (hbS j).neg
  have hD : C*B*star C-B=∑ j, (C*b j*star C-b j) := by
    rw [hBdef,Matrix.mul_sum,Matrix.sum_mul,←sum_sub_distrib]
  obtain ⟨N,hN⟩ : ∃ N : ℝ, N=‖C*B*star C-B‖ := ⟨_,rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact norm_nonneg _
  -- the window pieces of the change add up to at most twice its norm
  have hadd (G : ι → Reg K) (hG : ∀ j, ‖G j‖ ≤ 1) :
      ∑ j, ‖G j*(C*b j*star C-b j)-(C*b j*star C-b j)*G j‖ ≤ 2*N := by
    have h : ∑ j, ‖G j*(C*b j*star C-b j)-(C*b j*star C-b j)*G j‖ ≤
        2*1*‖∑ j, (C*b j*star C-b j)‖ :=
      sum_norm_commutator_le S hS (fun j => C*b j*star C-b j) hdh hdS G hG univ
    rw [hN,hD]
    linarith only [h]
  -- the commutator of B with its image is a sum over windows
  have hcross (j : ι) : B*(C*b j*star C-b j)-(C*b j*star C-b j)*B=
      b j*(C*b j*star C-b j)-(C*b j*star C-b j)*b j := by
    have hrest : Commute (∑ i ∈ univ.erase j, b i) (C*b j*star C-b j) :=
      Commute.sum_left _ _ _ fun i hi =>
        commute_of_isSiteSupported_disjoint (hS i j (ne_of_mem_erase hi)) (hbS i) (hdS j)
    have hsplit : B=b j+∑ i ∈ univ.erase j, b i := by
      rw [hBdef]
      exact (Finset.add_sum_erase univ b (mem_univ j)).symm
    rw [hsplit,add_mul,mul_add,hrest.eq]
    abel
  have hcommB : B*(C*B*star C)-C*B*star C*B=
      ∑ j, (b j*(C*b j*star C-b j)-(C*b j*star C-b j)*b j) := by
    have e : B*(C*B*star C)-C*B*star C*B=B*(C*B*star C-B)-(C*B*star C-B)*B := by
      rw [mul_sub,sub_mul]
      abel
    rw [e,hD,Matrix.mul_sum,Matrix.sum_mul,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => hcross j
  have hcn : ‖B*(C*B*star C)-C*B*star C*B‖ ≤ 2*N := by
    rw [hcommB]
    exact (norm_sum_le _ _).trans (hadd b hb1)
  have hrot : 4*(1-‖M-C‖^2/2)*‖B-C*B*star C‖^2 ≤ π^2*‖B*(C*B*star C)-C*B*star C*B‖ :=
    symmetry_rotation ⟨B,hBsa⟩ hM hC hMB
  rw [norm_sub_rev B (C*B*star C),←hN] at hrot
  rw [←hN]
  have h1 := mul_le_mul_of_nonneg_right
    (by linarith only [hfit] : 4*δ ≤ 4*(1-‖M-C‖^2/2)) (sq_nonneg N)
  have h2 := mul_le_mul_of_nonneg_left hcn (sq_nonneg π)
  have hkey : 4*δ*N^2 ≤ 2*π^2*N := by linarith only [h1,hrot,h2]
  have hmain : δ*N ≤ π^2/2 := by
    rcases hN0.eq_or_lt with h0 | hpos
    · rw [←h0,mul_zero]
      positivity
    · by_contra hlt
      push Not at hlt
      have h3 := mul_lt_mul_of_pos_right hlt hpos
      nlinarith only [h3,hkey]
  refine ⟨hmain,fun G hG => ?_⟩
  have h4 := hadd G hG
  have hs0 : 0 ≤ ∑ j, ‖G j*(C*b j*star C-b j)-(C*b j*star C-b j)*G j‖ :=
    sum_nonneg fun j _ => norm_nonneg _
  rcases le_or_gt 0 δ with hδ | hδ
  · have h5 := mul_le_mul_of_nonneg_left h4 hδ
    linarith only [h5,hmain]
  · have h6 := mul_nonpos_of_nonpos_of_nonneg hδ.le hs0
    have h7 := sq_nonneg π
    linarith only [h6,h7]

/-- The same for involutions: if C acts on each b_j as the conjugation by a
Hermitian unitary c_j of the same window, the commutators [c_j, b_j] sum to
at most π²/(2δ). -/
theorem involution_signal_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset (Fin K)) (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (b : ι → Reg K) (hb : ∀ j, (b j).IsHermitian) (hb1 : ∀ j, ‖b j‖ ≤ 1)
    (hbS : ∀ j, IsSiteSupported (S j) (b j)) (c : ι → Reg K)
    (hcu : ∀ j, c j ∈ unitary (Reg K)) (hcc : ∀ j, c j*c j=1)
    (hcS : ∀ j, IsSiteSupported (S j) (c j)) {C M : Reg K} (hC : C ∈ unitary (Reg K))
    (hM : M ∈ unitary (Reg K)) (hCb : ∀ j, C*b j*star C=c j*b j*c j)
    (hMB : M*(∑ j, b j)=(∑ j, b j)*M) {δ : ℝ} (hfit : ‖M-C‖^2 ≤ 2*(1-δ)) :
    δ*∑ j, ‖c j*b j-b j*c j‖ ≤ π^2/2 := by
  have hCS (j : ι) : IsSiteSupported (S j) (C*b j*star C) := by
    rw [hCb j]
    exact ((hcS j).matrix_mul (hbS j)).matrix_mul (hcS j)
  have h := (windowed_signal_bound S hS b hb hb1 hbS hC hM hCS hMB hfit).2 c
    fun j => (CStarRing.norm_of_mem_unitary (hcu j)).le
  have e (j : ι) : ‖c j*(C*b j*star C-b j)-(C*b j*star C-b j)*c j‖=2*‖c j*b j-b j*c j‖ := by
    have h1 : c j*(c j*b j*c j)=b j*c j := by
      rw [←mul_assoc,←mul_assoc,hcc j,one_mul]
    have h2 : c j*b j*c j*c j=c j*b j := by
      rw [mul_assoc,hcc j,mul_one]
    have h3 : c j*(C*b j*star C-b j)-(C*b j*star C-b j)*c j=(2:ℂ) • (b j*c j-c j*b j) := by
      rw [hCb j,mul_sub,sub_mul,h1,h2,two_smul]
      abel
    rw [h3,norm_smul,norm_sub_rev (b j*c j) (c j*b j)]
    norm_num
  have hsum : ∑ j, ‖c j*(C*b j*star C-b j)-(C*b j*star C-b j)*c j‖=
      2*∑ j, ‖c j*b j-b j*c j‖ := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => e j
  rw [hsum] at h
  linarith only [h]

/-- **Signals beyond the spread.** Let V have spread R and let A be a
unitary acting at distance more than R from the supports of the b_j. If U is
within ρ of V up to a phase and U A U* is within E of a unitary C moving each
b_j inside its window, with (2ρ+E)² ≤ 2(1-δ), then the signals of C obey the
bounds above. -/
theorem signal_bound_of_spread {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : ι → Finset (Fin K)) (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (b : ι → Reg K) (hb : ∀ j, (b j).IsHermitian) (hb1 : ∀ j, ‖b j‖ ≤ 1)
    (hbS : ∀ j, IsSiteSupported (S j) (b j)) (hbT : ∀ j, IsSiteSupported (T j) (b j))
    {U V A C : Reg K} (hU : U ∈ unitary (Reg K)) (hV : V ∈ unitary (Reg K))
    (hA : A ∈ unitary (Reg K)) (hC : C ∈ unitary (Reg K)) {R : ℕ} (hs : HasSpread R V)
    {SA : Finset (Fin K)} (hAS : IsSiteSupported SA A)
    (hfar : ∀ j, Disjoint (thicken R SA) (T j))
    (hCS : ∀ j, IsSiteSupported (S j) (C*b j*star C)) (z : ℂ) (hz : ‖z‖=1) {ρ E δ : ℝ}
    (hρ : ‖U-z • V‖ ≤ ρ) (hE : ‖U*A*star U-C‖ ≤ E) (hfit : (2*ρ+E)^2 ≤ 2*(1-δ)) :
    δ*‖C*(∑ j, b j)*star C-∑ j, b j‖ ≤ π^2/2 ∧
    ∀ G : ι → Reg K, (∀ j, ‖G j‖ ≤ 1) →
      δ*∑ j, ‖G j*(C*b j*star C-b j)-(C*b j*star C-b j)*G j‖ ≤ π^2 := by
  have hP : z • V ∈ unitary (Reg K) := phase_smul_unitary hV hz
  have hzz : z*star z=1 := by
    rw [Complex.star_def,Complex.mul_conj',hz]
    norm_num
  have hconj : z • V*A*star (z • V)=V*A*star V := by
    rw [star_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hzz,one_smul]
  have hM : V*A*star V ∈ unitary (Reg K) := mul_mem (mul_mem hV hA) (Unitary.star_mem hV)
  -- the conjugate of A by V acts within R of the support of A, so it commutes with B
  have hMB : V*A*star V*(∑ j, b j)=(∑ j, b j)*(V*A*star V) :=
    (Commute.sum_right _ _ _ fun j _ =>
      commute_of_isSiteSupported_disjoint (hfar j) (hs _ _ hAS) (hbT j)).eq
  -- conjugation by nearby unitaries
  have hnear : ‖V*A*star V-U*A*star U‖ ≤ 2*ρ := by
    rw [←hconj]
    have e : z • V*A*star (z • V)-U*A*star U=
        (z • V-U)*A*star (z • V)+U*A*(star (z • V)-star U) := by noncomm_ring
    have n1 : ‖(z • V-U)*A*star (z • V)‖=‖U-z • V‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hP),
        CStarRing.norm_mul_mem_unitary _ hA,norm_sub_rev]
    have n2 : ‖U*A*(star (z • V)-star U)‖=‖U-z • V‖ := by
      rw [mul_assoc,CStarRing.norm_mem_unitary_mul _ hU,CStarRing.norm_mem_unitary_mul _ hA,
        ←star_sub,norm_star,norm_sub_rev]
    rw [e]
    have h := norm_add_le ((z • V-U)*A*star (z • V)) (U*A*(star (z • V)-star U))
    rw [n1,n2] at h
    linarith only [h,hρ]
  have hMC : ‖V*A*star V-C‖^2 ≤ 2*(1-δ) := by
    have e : V*A*star V-C=(V*A*star V-U*A*star U)+(U*A*star U-C) := by abel
    have h := norm_add_le (V*A*star V-U*A*star U) (U*A*star U-C)
    rw [←e] at h
    have h' : ‖V*A*star V-C‖ ≤ 2*ρ+E := by linarith only [h,hnear,hE]
    exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans hfit
  exact windowed_signal_bound S hS b hb hb1 hbS hC hM hCS hMB hMC

end Signals

#print axioms symmetry_rotation
#print axioms bounded_energy_change_near_symmetry
#print axioms involution_signal_bound
#print axioms signal_bound_of_spread
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
