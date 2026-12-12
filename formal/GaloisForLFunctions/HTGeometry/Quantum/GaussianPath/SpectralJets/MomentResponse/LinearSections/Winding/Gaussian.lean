import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Price
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.GaussianClock

/-! # Visits on prescribed spectral clocks on one infinite chain

Each reading may use all the ordered energies. For a clock set by
a pair, fixed readings include the successive collision numbers
times two pi. The exclusion concerns every date of each window. -/

open MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
noncomputable section
open FiniteDates Dephasing.PairedFields OrderedResponse Repulsion UniformResponse
open Orbit Retimed
variable {n : ℕ}
open SharpOccupation

/-- The reading, its window, and the choice of pair may vary with
the prefix. The size and location tests are imposed separately on
each forecast before the draw. -/
theorem gaussian_readings
    (c : ∀ k, Slots (k+1) → Reading (k+1))
    (L : ℕ → ℝ) (u : ∀ k, Slots (k+1) → ℝ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let x := draw (k+1) ω
      deadline K ≤ L k → (∀ j, mass (c k j) ≤ 2^K) →
      (∀ j, u k j ∈ Icc (L k) (2^K*L k)) →
      ∀ j, 2 ≤ clock (c k j) x →
      ∀ t : ℝ, t*clock (c k j) x ∈ Icc (u k j) (u k j+width K/8) →
        t ∉ visitSet (generator x) (budget K) (1/10) := by
  classical
  let test (k : ℕ) := deadline (k+3) ≤ L k ∧
    (∀ j, mass (c k j) ≤ 2^(k+3)) ∧ (∀ j, u k j ∈ Icc (L k) (2^(k+3)*L k))
  let E (k : ℕ) := if test k then anyEvent (c k) (u k) else ∅
  have hE : ∀ᶠ k : ℕ in atTop, (fieldLaw (k+1)).real (E k) ≤
      (680+2*Disorder.factor)*(1/((k+3:ℕ):ℝ)^2) := by
    filter_upwards [Winding.price] with k hk
    by_cases ht : test k
    · rw [show E k = anyEvent (c k) (u k) from if_pos ht]
      exact hk _ ht.2.1 _ ht.1 _ ht.2.2
    rw [show E k = ∅ from if_neg ht,measureReal_empty]
    have hp := Disorder.factor_pos
    positivity
  filter_upwards [prefix_exclusion E _ hE] with ω hw
  filter_upwards [hw] with k hk K x hL hc hu j hj t ht hf
  rw [show E k = anyEvent (c k) (u k) from if_pos ⟨hL,hc,hu⟩] at hk
  exact hk (mem_iUnion.mpr ⟨j,hj,t,ht,hf⟩)

def pair (i j : Rank n) (r : ℝ) : Reading n :=
  fun b => (if b=i then r else 0) - (if b=j then r else 0)

theorem pair_mass (i j : Rank n) (r : ℝ) : mass (pair i j r) ≤ 2*|r| := by
  apply (Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
    abs_sub (if b=i then r else 0) (if b=j then r else 0)).trans
  simp only [apply_ite abs,abs_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,two_mul,le_refl]

theorem pair_clock (i j : Rank n) (r : ℝ) (x : Coeff n) :
    clock (pair i j r) x = r*(level x i-level x j) := by
  simp only [clock,pair,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_sub]

private theorem endpoints (n : ℕ) :
    ∃ i j : Rank n, ∀ x : Coeff n, clock (pair i j 1) x =
      circuitHamiltonianSpectralWidth (generator x) := by
  let e := numbering (energies (0:Coeff n))
  have hn : (Finset.univ : Finset (Rank n)).Nonempty :=
    ⟨e.symm (fun _ => false),Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ id hn
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ id hn
  refine ⟨i,j,fun x => ?_⟩
  let E := energies x
  let p := numbering E
  rw [pair_clock,one_mul]
  have ht : level x i = Finset.univ.sup' Finset.univ_nonempty E := by
    refine le_antisymm (Finset.le_sup' E (Finset.mem_univ (p i))) (Finset.sup'_le _ _ ?_)
    intro b _
    obtain ⟨a,rfl⟩ := p.surjective b
    exact ranked_increasing E (hi a (Finset.mem_univ _))
  have hb : level x j = Finset.univ.inf' Finset.univ_nonempty E := by
    refine le_antisymm (Finset.le_inf' _ _ ?_) (Finset.inf'_le E (Finset.mem_univ (p j)))
    intro b _
    obtain ⟨a,rfl⟩ := p.surjective b
    exact ranked_increasing E (hj a (Finset.mem_univ _))
  rw [ht,hb]
  rfl

/-- The spectral diameter sets the initial empty-circuit clock. Its
late windings cannot be tested by a common dilation of the fields. -/
theorem gaussian_width (L : ℕ → ℝ) (u : ∀ k, Slots (k+1) → ℝ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H := generator (draw (k+1) ω)
      let W := circuitHamiltonianSpectralWidth H
      deadline K ≤ L k → (∀ j, u k j ∈ Icc (L k) (2^K*L k)) →
      ∀ j, ∀ t : ℝ, t*W ∈ Icc (u k j) (u k j+width K/8) →
        t ∉ visitSet H (budget K) (1/10) := by
  choose i j he using endpoints
  obtain ⟨a,b,ha,_,hw⟩ := FirstAscent.gaussian_initial_clock
  obtain ⟨N,hN⟩ := exists_nat_gt (2/a)
  let c (k : ℕ) (_ : Slots (k+1)) := pair (i (k+1)) (j (k+1)) 1
  filter_upwards [gaussian_readings c L u,hw] with ω hg hs
  filter_upwards [hg,(tendsto_add_atTop_nat 1).eventually hs,eventually_ge_atTop N]
    with k hk hl hK K H W hL hu
  have hm (r : Slots (k+1)) : mass (c k r) ≤ 2^K := by
    apply (pair_mass ..).trans
    rw [abs_one,mul_one]
    exact (pow_one (2:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by unfold K; omega))
  have hW : 2 ≤ W := by
    apply le_trans _ hl.1
    have hn : 2/a ≤ (K:ℝ) := hN.le.trans (Nat.cast_le.mpr (by unfold K; omega))
    exact (div_le_iff₀' ha).mp hn
  intro r
  have hh := hk hL hm hu r
  simp only [c,he] at hh
  exact hh hW

#print axioms gaussian_readings
#print axioms gaussian_width

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
