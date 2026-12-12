import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Moments
import GaloisForLFunctions.HTGeometry.Quantum.PathPauliSpectralWidth
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.PhaseMiranda.Physical

/-! # A positive extensive energy and a small high-energy tail

Take the aligned configuration and the two staggered flips.
Their expectations cancel every bond while retaining half the
longitudinal onsite energy. Even moments count the ranks above
half this lower bound. -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal
noncomputable section
open Repulsion SpectralJets.MomentResponse.FiniteDates
variable {n : ℕ}
open _root_.RiemannGaussian.HermitianRankTrace
open private diagonalEnergy_spectral from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenBasis
open private alignField aligned_energy_difference from GaloisForLFunctions.HTGeometry.Quantum.PathPauliSpectralWidth

def flipped (u : Index n) (s : Fin (n+2)) := if s.val%2=0 then !(u s) else u s

private theorem opposite_bond (u : Index n) (e : Fin (n+1)) :
    zSetSign {e.castSucc,e.succ} (flipped u) = -zSetSign {e.castSucc,e.succ} u := by
  have he : e.castSucc ≠ e.succ := fun h => by have := congrArg Fin.val h; simp at this
  simp only [zSetSign,prod_insert (notMem_singleton.mpr he),prod_singleton,flipped,
    Fin.val_succ,Fin.val_castSucc]
  by_cases h : e.val%2=0
  · rw [if_pos h,if_neg (show (e.val+1)%2 ≠ 0 by omega)]
    cases u e.castSucc <;> cases u e.succ <;> norm_num
  rw [if_neg h,if_pos (show (e.val+1)%2=0 by omega)]
  cases u e.castSucc <;> cases u e.succ <;> norm_num

private theorem cancel_bonds (H : PathShell n) (u : Index n) :
    pathDiagEnergy H u + pathDiagEnergy H (fun i => !(u i)) +
      (pathDiagEnergy H (flipped u)+pathDiagEnergy H (fun i => !(flipped u i))) = 0 := by
  let v (u : Index n) := fun i => !(u i)
  let B (u : Index n) := ∑ e : Fin (n+1),
    H (.inr (e,(2,2)))*zSetSign {e.castSucc,e.succ} u
  have add (w : Index n) : pathDiagEnergy H w+pathDiagEnergy H (v w) = B w+B w := by
    have hv (e : Fin (n+1)) : zSetSign {e.castSucc,e.succ} (v w) =
        zSetSign {e.castSucc,e.succ} w := by
      have he : e.castSucc ≠ e.succ := fun h => by have := congrArg Fin.val h; simp at this
      simp only [zSetSign,prod_insert (notMem_singleton.mpr he),prod_singleton,v]
      cases w e.castSucc <;> cases w e.succ <;> norm_num
    rw [pathDiagEnergy,pathDiagEnergy,add_add_add_comm]
    simp only [hv,B]
    suffices h : (∑ s : Fin (n+2),H (.inl (s,2))*zSetSign {s} w) +
        (∑ s : Fin (n+2),H (.inl (s,2))*zSetSign {s} (v w))=0 by rw [h,zero_add]
    rw [←sum_add_distrib]
    apply sum_eq_zero
    intro s _
    rw [zSetSign_singleton,zSetSign_singleton]
    unfold v
    cases w s <;> simp
  change pathDiagEnergy H u+pathDiagEnergy H (v u)+
    (pathDiagEnergy H (flipped u)+pathDiagEnergy H (v (flipped u)))=0
  rw [add,add]
  have h : B (flipped u)= -B u := by
    simp only [B,opposite_bond,mul_neg,sum_neg_distrib]
  rw [h];ring

theorem diagonal_le (x : Coeff n) (u : Index n) {b : ℝ}
    (hb : ∀ i, energies x i ≤ b) : pathDiagEnergy (WithLp.toLp 2 x) u ≤ b := by
  let V := (generator x).2.isHermitian.eigenvectorUnitary
  let p := normSqMatrix V.val
  obtain ⟨hn,hr,_⟩ := mem_doublyStochastic_iff_sum.mp
    (normSqMatrix_mem_doublyStochastic_of_unitary V.2)
  have h := diagonalEnergy_spectral 1 (generator x).2.isHermitian
  dsimp only at h
  rw [inv_one,one_mul] at h
  have he : pathDiagEnergy (WithLp.toLp 2 x) u=rowMean p (energies x) u := by
    change _ = rowMean (normSqMatrix V.val) (generator x).2.isHermitian.eigenvalues u
    rw [←h]
    simp [diagonalEnergy,generator,pathHamiltonian_diagonal_entry]
  rw [he,rowMean]
  refine (sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_left (hb j) (hn u j)).trans_eq ?_
  rw [←sum_mul,hr,one_mul]

theorem top (x : Coeff n) :
    ∃ j, (∑ s : Fin (n+2), |x (.inl (s,2))|) ≤ 2*energies x j := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (energies x) univ_nonempty
  let H := WithLp.toLp 2 x
  let u := alignField H
  have h (w : Index n) : pathDiagEnergy H w ≤ energies x i :=
    diagonal_le x w fun j => hi j (mem_univ j)
  refine ⟨i,?_⟩
  have hd : pathDiagEnergy H u-pathDiagEnergy H (fun j => !(u j)) =
      2*∑ s : Fin (n+2), |x (.inl (s,2))| := aligned_energy_difference H
  linarith only [hd,cancel_bonds H u,h u,h (flipped u),h (fun j => !(flipped u j))]

def through (j : Index n) := insert j (preceding j)

theorem through_size (j : Index n) : (through j).card=rank j := by
  exact card_insert_of_notMem (show j ∉ preceding j from
    fun h => lt_irrefl _ (mem_Iio.mp (mem_map_equiv.mp h)))

theorem ordered (x : Coeff n) (j : Index n) (i : Index n) (hi : i ∈ through j) :
    energies x j ≤ energies x i := by
  rcases mem_insert.mp hi with rfl|h
  · exact le_rfl
  exact (generator x).2.isHermitian.eigenvalues₀_antitone (mem_Iio.mp (mem_map_equiv.mp h)).le

theorem rank_le (j : Index n) : (rank j:ℝ) ≤ 2^(n+2) := by
  have h := card_le_univ (through j)
  rw [through_size] at h
  simpa [Index] using (Nat.cast_le (α:=ℝ)).mpr h

theorem rank_moment (x : Coeff n) (m : ℕ) (j : Index n) {a : ℝ}
    (ha : 0 ≤ a) (he : a ≤ energies x j) :
    (rank j:ℝ)*(a^2)^m ≤ moment x m := by
  rw [←pow_mul,←through_size,←nsmul_eq_mul,←sum_const]
  refine (sum_le_sum fun i hi =>
    pow_le_pow_left₀ ha (he.trans (ordered x j i hi)) _).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
    rw [pow_mul];exact pow_nonneg (sq_nonneg _) _

theorem small_rank {x : Coeff n} {m : ℕ} (j : Index n) {a : ℝ} (ha : 0 < a)
    (he : a ≤ energies x j) (hm : moment x m ≤ 2^m*marker x m)
    (hs : 8*m*(1+variance x) ≤ a^2) : 2^m*(rank j:ℝ) ≤ 2^(n+2) := by
  have hv : 0 ≤ variance x := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (a^2)^m)
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left ((rank_moment x m j ha.le he).trans hm)
    (by positivity : (0:ℝ) ≤ 2^m)).trans
  rw [marker,show (2:ℝ)^m*(2^m*(2^(n+2)*(2*m*(1+variance x))^m))=
      2^(n+2)*(2^m*2^m*(2*m*(1+variance x))^m) by ring,
    ←mul_pow,←mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hs]) _

#print axioms top
#print axioms small_rank

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal

/-! ## Uniform control of the low-temperature populations

At a high level the rank is small. At a low level the top energy
alone makes the population small. The same threshold works for
all inverse temperatures beyond one fixed value. -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal
noncomputable section
open Repulsion SpectralJets.MomentResponse.FiniteDates
variable {n : ℕ}

def partition (x : Coeff n) (β : ℝ) := ∑ i, Real.exp (β*energies x i)
def probability (x : Coeff n) (β : ℝ) (i : Index n) :=
  Real.exp (β*energies x i) / partition x β

theorem partition_pos (x : Coeff n) (β : ℝ) : 0 < partition x β :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem probability_pos (x : Coeff n) (β : ℝ) (i : Index n) : 0 < probability x β i :=
  div_pos (Real.exp_pos _) (partition_pos ..)

theorem probabilities (x : Coeff n) (β : ℝ) : ∑ i, probability x β i=1 := by
  unfold probability
  rw [←sum_div]
  exact div_self (partition_pos ..).ne'

theorem decreasing (x : Coeff n) {β : ℝ} (hb : 0 ≤ β) (j : Index n) :
    (rank j:ℝ)*probability x β j ≤ 1 := by
  rw [←through_size,←nsmul_eq_mul,←sum_const]
  refine le_trans ?_ (le_trans ?_ (probabilities x β).le)
  · exact sum_le_sum (s:=through j) (g:=fun i => probability x β i) fun i hi =>
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (ordered x j i hi) hb)) (partition_pos ..).le
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (probability_pos ..).le

private theorem low {x : Coeff n} {a β : ℝ} (ha : 0 < a) (hb : 2/a ≤ β)
    (i j : Index n) (hi : 2*(a*(n+2:ℕ)) ≤ energies x i) (hj : energies x j ≤ a*(n+2:ℕ)) :
    ((2:ℝ)^(n+2))^2*probability x β j ≤ 1 := by
  have hβ := (show 0 < (2:ℝ)/a by positivity).le.trans hb
  have h : 2*((n+2:ℕ):ℝ) ≤ β*energies x i-β*energies x j := by
    rw [←mul_sub]
    apply le_trans (b:=β*(a*(n+2:ℕ)))
    · rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hb) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith only [hi,hj]) hβ
  have he : ((2:ℝ)^(n+2))^2 ≤ Real.exp (β*energies x i-β*energies x j) := by
    apply le_trans _ (Real.exp_le_exp.mpr h)
    rw [mul_comm,Real.exp_nat_mul,←pow_mul,Nat.mul_comm (n+2),pow_mul]
    apply pow_le_pow_left₀ (by norm_num)
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [←Real.exp_add];norm_num,sq]
    exact mul_le_mul Real.exp_one_gt_two.le Real.exp_one_gt_two.le (by norm_num) (Real.exp_pos _).le
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at he
  rw [probability,←mul_div_assoc,div_le_iff₀ (partition_pos ..),one_mul]
  exact he.trans (single_le_sum (f:=fun k => Real.exp (β*energies x k))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ i))

def Controlled (x : Coeff n) (B : ℝ) (m : ℕ) :=
  ∀ β ≥ B, ∀ j : Index n, 2^m*((rank j:ℝ)^2*probability x β j) ≤ 2^(n+2)

theorem controlled {x : Coeff n} {a : ℝ} {m : ℕ}
    (ha : 0 < a) (hm : m ≤ n+2)
    (ht : 4*a*(n+2:ℕ)≤∑ s : Fin (n+2), |x (.inl (s,2))|)
    (he : moment x m ≤ 2^m*marker x m) (hv : 8*m*(1+variance x) ≤ (a*(n+2:ℕ))^2) :
    Controlled x (2/a) m := by
  obtain ⟨i,hi⟩ := top x
  intro β hb j
  rcases le_total (a*(n+2:ℕ)) (energies x j) with h|h
  · have hj := small_rank j (by positivity) h he hv
    have hd := decreasing x ((show 0 ≤ (2:ℝ)/a by positivity).trans hb) j
    rw [sq,mul_assoc]
    apply le_trans _ hj
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hd) (by positivity)
  have hl := low ha hb i j (by linarith only [ht,hi]) h
  have hp : (rank j:ℝ)^2*probability x β j ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (rank_le j) 2)
      (probability_pos ..).le).trans hl
  exact (mul_le_of_le_one_right (by positivity) hp).trans (pow_le_pow_right₀ (by norm_num) hm)

private theorem scaled {a b : ℝ} {L K : ℕ} (hl : 16*(1+b) ≤ a^2*((L+1:ℕ):ℝ))
    (hk : L+1 ≤ K) {v : ℝ} (hv : 0 ≤ v) (hb : v ≤ b*K) :
    8*(order L K:ℝ)*(1+v) ≤ (a*K)^2 := by
  have hold : (L+1)*order L K ≤ 2*K := by
    have h := Nat.mul_div_le K (L+1)
    rw [order,Nat.mul_succ]
    omega
  have h : ((L+1:ℕ):ℝ)*order L K ≤ 2*K := by exact_mod_cast hold
  have hc : 1+v ≤ (1+b)*K := by
    have hh : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    linarith only [hb,hh]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ((L+1:ℕ):ℝ))
  calc
    _ = 8*(((L+1:ℕ):ℝ)*order L K)*(1+v) := by ring
    _ ≤ 8*(2*K)*((1+b)*K) := mul_le_mul
      (mul_le_mul_of_nonneg_left h (by norm_num)) hc (by positivity) (by positivity)
    _ = 16*(1+b)*(K:ℝ)^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hl (sq_nonneg (K:ℝ))).trans_eq (by ring)

theorem gaussian_populations :
    ∃ B > (0:ℝ), ∃ L : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      Controlled (draw (k+1) ω) B (order L (k+3)) := by
  obtain ⟨a,b,ha,_,h⟩ := gaussian_path_eventual_coefficient_mass
  obtain ⟨l,hl⟩ := exists_nat_gt (16*(1+b)/(a/4)^2)
  let L := l+1
  have hl' : 16*(1+b) ≤ (a/4)^2*((L+1:ℕ):ℝ) := by
    apply (div_le_iff₀' (by positivity)).mp
    exact hl.le.trans (Nat.cast_le.mpr (by unfold L;omega))
  refine ⟨2/(a/4),by positivity,L,?_⟩
  filter_upwards [h,gaussian_moments L] with ω hw hm
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hw,hm,eventually_ge_atTop L]
    with k hc ht hk
  have hv : variance (draw (k+1) ω) ≤ b*(k+3:ℕ) := by
    have hh := hc.2
    rw [EuclideanSpace.norm_sq_eq] at hh
    simp only [Real.norm_eq_abs,sq_abs] at hh
    exact hh
  have ho : order L (k+3) ≤ k+3 := by
    have hd := Nat.mul_div_le (k+3) (L+1)
    have hh : 2*((k+3)/(L+1)) ≤ k+3 :=
      (Nat.mul_le_mul_right _ (show 2 ≤ L+1 by unfold L; omega)).trans hd
    unfold order
    omega
  refine controlled (by positivity) ho ?_ ht
    (scaled hl' (by omega) (sum_nonneg fun _ _ => sq_nonneg _) hv)
  rw [show 4*(a/4)=a by ring]
  exact hc.1

#print axioms controlled
#print axioms gaussian_populations

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal

/-! ## Reliable spectral rows already at the first robust crossing

One set of energy rows carries nearly all low-temperature mass.
Its predictions are uniform in the date, the displaced Hamiltonian
and the choice of temperature. The displacement may be exponentially
larger than the inverse observation date. -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal
noncomputable section
open Repulsion SpectralJets.MomentResponse.FiniteDates
variable {n : ℕ}
open LocalPatches UniformResponse
open SpectralJets.MomentResponse.LinearSections.PhaseMiranda
open PrecisionReturns SharpOccupation

def room (L K : ℕ) : ℝ := 2^(order L K/16)

private theorem stretch (L : ℕ) :
    ∀ᶠ K : ℕ in atTop, 64 ≤ K.sqrt ∧ 7*K.sqrt+26 ≤ order L K/16 := by
  let h := 16*8*(L+1)+64
  filter_upwards [eventually_ge_atTop (h*h)] with K hk
  have hh : h ≤ K.sqrt := Nat.le_sqrt.mpr hk
  have ht : 16*(7*K.sqrt+26) ≤ K/(L+1) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < L+1)).mpr
    calc
      _ ≤ 16*(8*K.sqrt)*(L+1) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (by unfold h at hh; omega))
      _ = (16*8*(L+1))*K.sqrt := by ring
      _ ≤ K := (Nat.mul_le_mul_right _ (by unfold h at hh;omega : 16*8*(L+1) ≤ K.sqrt)).trans
        (Nat.sqrt_le K)
  unfold h at hh
  unfold order
  omega

private theorem width (K L : ℕ) (hk : 64 ≤ K.sqrt) (hm : 7*K.sqrt+26 ≤ order L K/16) :
    2 ≤ room L K ∧ 2^(5*K.sqrt+26)*((K:ℝ)+1)^2 ≤ room L K ∧
      (2:ℝ)^16*(K:ℝ)^5 ≤ room L K := by
  have hh := ReturnExcursions.dimension_dominates_speed hk
  have he : K+1 ≤ (K.sqrt+1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt K
  have hp : (K:ℝ)+1 ≤ 2^K.sqrt := by exact_mod_cast he.trans ((show (K.sqrt+1)^2 ≤ 64*(K.sqrt+1)^2 by omega).trans hh)
  unfold room
  refine ⟨(pow_one (2:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)),?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2)
      (by positivity : (0:ℝ) ≤ 2^(5*K.sqrt+26))).trans
    rw [←pow_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp' := (le_add_of_nonneg_right (a:=(K:ℝ)) zero_le_one).trans hp
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp' 5)
    (by positivity : (0:ℝ) ≤ 2^16)).trans
  rw [←pow_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem growth (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, let R := room L (n+2)
      2 ≤ R ∧ ceiling n ≤ R ∧ R^16 ≤ 2^order L (n+2) ∧
      2^(n+2) ≤ localCrossingWidth (n+2)*R := by
  filter_upwards [(tendsto_add_atTop_nat 2).eventually (stretch L)] with n h
  obtain ⟨hR,hw,hc⟩ := width _ _ h.1 h.2
  refine ⟨hR,hc,?_,?_⟩
  · unfold room
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le ..)
  unfold localCrossingWidth
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

def reliable (x : Coeff n) (B R : ℝ) :=
  ∃ S : Finset (Index n),
    (∀ β ≥ B, ∑ j ∈ Sᶜ, probability x β j ≤ 1/R^7) ∧
    ∀ T : ℝ, 2^(n+2) ≤ T*R → ∀ t : ℝ, |t| ≤ 2*T →
      ∀ y : Coeff n, mass y ≤ R^2/T → ∀ j ∈ S,
        phaseError (generator x).2.isHermitian.eigenvectorUnitary
          (generator (x+y)) t j ≤ 1/R

private theorem small_error {t T D R w c : ℝ} (hr : 2 ≤ R) (hd : 0 < D)
    (hT : D ≤ T*R) (ht : |t| ≤ 2*T) (hw : 0 ≤ w) (h : w ≤ R^2/T)
    (hc : 0 ≤ c) (hy : R^8*c ≤ D) : 2*|t| *w^2*c ≤ 1/R := by
  have hr' : 0 < R := by linarith only [hr]
  have hp : 0 < T := pos_of_mul_pos_left (hd.trans_le hT) hr'.le
  have hm := (le_div_iff₀' (by positivity : 0 < R^8)).mpr (hy.trans hT)
  apply le_trans (b:=2*(2*T)*(R^2/T)^2*((T*R)/R^8))
  · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num))
      (pow_le_pow_left₀ hw h 2) (sq_nonneg _) (by positivity)) hm hc (by positivity)
  field_simp
  <;> nlinarith only [hr]

theorem select {x : Coeff n} {B R : ℝ} {m : ℕ} (hR : 2 ≤ R) (hB : R^16 ≤ 2^m)
    (hp : Controlled x B m)
    {c : Index n → ℝ} (hc : ∀ j, 0 ≤ c j) (hs : ∑ j, c j ≤ R)
    (he : ∀ (y : Coeff n) (t : ℝ) (j : Index n),
      phaseError (generator x).2.isHermitian.eigenvectorUnitary (generator (x+y)) t j ≤
        2*|t| *mass y^2*(rank j:ℝ)^2*c j) :
    reliable x B R := by
  classical
  let D := (2:ℝ)^(n+2)
  let S := univ.filter fun j => R^8*((rank j:ℝ)^2*c j) ≤ D
  have hr : 0 < R := by linarith only [hR]
  have hd : 0 < D := by unfold D;positivity
  refine ⟨S,?_,?_⟩
  · intro β hβ
    have bound (j) (hj : j ∈ Sᶜ) : probability x β j ≤ c j/R^8 := by
      have h₁ : D ≤ R^8*((rank j:ℝ)^2*c j) :=
        (lt_of_not_ge fun h => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,h⟩)).le
      have h₂ := (mul_le_mul_of_nonneg_right hB
        (mul_nonneg (sq_nonneg (rank j:ℝ)) (probability_pos x β j).le)).trans (hp β hβ j)
      rw [le_div_iff₀ (by positivity)]
      apply le_of_mul_le_mul_left _ hd
      calc
        D*(probability x β j*R^8) ≤ R^8*((rank j:ℝ)^2*c j)*(probability x β j*R^8) :=
          mul_le_mul_of_nonneg_right h₁ (mul_nonneg (probability_pos ..).le (by positivity))
        _ = R^16*((rank j:ℝ)^2*probability x β j)*c j := by ring
        _ ≤ D*c j := mul_le_mul_of_nonneg_right h₂ (hc j)
    apply (sum_le_sum bound).trans
    rw [←sum_div]
    apply (div_le_div_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hc j)).trans hs)
      (by positivity : 0 ≤ R^8)).trans_eq
    field_simp
  intro T hT t ht y hy j hj
  apply (he y t j).trans
  rw [mul_assoc _ ((rank j:ℝ)^2) (c j)]
  exact small_error hR hd hT ht (sum_nonneg fun _ _ => abs_nonneg _) hy
    (mul_nonneg (sq_nonneg _) (hc j)) (mem_filter.mp hj).2

theorem gaussian_thermal :
    ∃ B > (0:ℝ), ∃ L : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let x := draw (k+1) ω
      let R := room L K
      Genuine x ∧ 2 ≤ R ∧ 2^K ≤ original x*R ∧ reliable x B R := by
  obtain ⟨B,hB,L,hp⟩ := gaussian_populations
  have h₁ := tendsto_add_atTop_nat 1
  have h₃ := tendsto_add_atTop_nat 3
  refine ⟨B,hB,L,?_⟩
  filter_upwards [hp,gaussian_ranks,gaussian_first_crossing_local_width,
    gaussian_path_all_prefixes_maximally_projective] with ω hm hr hw hi
  filter_upwards [hm,h₁.eventually hr,hw,h₁.eventually (growth L),
    h₃.eventually eventually_nearHilbertContinuousCircuitEntropy_lt_projectiveBooleanCarrier]
    with k hpop hc ht hL he
  obtain ⟨c,hn,hs,hc'⟩ := hc
  obtain ⟨σ,hσ,_,hs',_⟩ := ht
  have hg := genuine he (hi k)
  have hσ' : σ ≤ original (draw (k+1) ω) := le_of_not_gt fun h =>
    (hs' _ ⟨hg.1.1,h⟩).not_ge hg.1.2
  exact ⟨hg,hL.1,hL.2.2.2.trans (mul_le_mul_of_nonneg_right (hσ.le.trans hσ')
    ((by norm_num : (0:ℝ) ≤ 2).trans hL.1)),
    select hL.1 hL.2.2.1 hpop hn (hs.le.trans hL.2.1) hc'⟩

#print axioms growth
#print axioms select
#print axioms gaussian_thermal

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal
