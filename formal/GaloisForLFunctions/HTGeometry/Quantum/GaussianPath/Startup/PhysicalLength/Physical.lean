import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.PhysicalLength.Windows

/-! # Divergent physical length of fixed-time circuit approximations

Every long enough prefix has the following property throughout a
fixed compact positive interval. Each fitting circuit uses more than
q crossing gates on almost every physical cut, for any fixed q.
A long-range gate is charged once for each bond that it crosses. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
open MeasureTheory Filter SpanningDensity.FixedHorizon WeakBonds
open scoped Classical Topology
open AccuracyScales.TenthPlateau

def spacing (i j : Fin n) : ℕ := max i.val j.val - min i.val j.val

def distanceSum (C : TwoQubitCircuit n) :=
  ∑ j : Fin C.gateCount, spacing (C.architecture.sites j).1 (C.architecture.sites j).2

def cheap (q : ℕ) (C : TwoQubitCircuit (n+2)) :=
  univ.filter fun e : Fin (n+1) => crossCutGateCount (leftBlock e) C ≤ q

private theorem crosses (i j : Fin (n+2)) (e : Fin (n+1)) :
    gateCrossesCut (leftBlock e) i j=true ↔
      min i.val j.val ≤ e.val ∧ e.val < max i.val j.val := by
  by_cases hi : i∈leftBlock e <;> by_cases hj : j∈leftBlock e <;>
    simp [gateCrossesCut,hi,hj] <;>
    simp only [leftBlock,mem_Iic,Fin.le_def,Fin.val_castSucc] at hi hj <;> omega

private theorem count_cuts (i j : Fin (n+2)) :
    (univ.filter fun e : Fin (n+1) => gateCrossesCut (leftBlock e) i j).card = spacing i j := by
  let a := min i.val j.val
  let b := max i.val j.val
  let S := univ.filter fun e : Fin (n+1) => gateCrossesCut (leftBlock e) i j
  have he (e : Fin (n+1)) : e ∈ S ↔ a ≤ e.val ∧ e.val < b := by
    simp only [S,mem_filter,mem_univ,true_and,crosses,a,b]
  have hab : b≤n+1 := by unfold b; omega
  let f : Fin (spacing i j) → Fin (n+1) :=
    fun s => ⟨a+s.val,by have hs : s.val < b-a := s.isLt; omega⟩
  have hf (s) : f s ∈ S := by
    rw [he]
    have hs : s.val < b-a := s.isLt
    dsimp only [f]; omega
  have h : univ.image f=S := by
    ext e
    constructor
    · intro h
      obtain ⟨s,_,rfl⟩ := mem_image.mp h
      exact hf s
    intro h
    obtain ⟨hl,hu⟩ := (he e).mp h
    refine mem_image.mpr ⟨⟨e.val-a,show e.val-a < b-a by omega⟩,mem_univ _,?_⟩
    exact Fin.ext (Nat.add_sub_of_le hl)
  have hi : Function.Injective f := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  change S.card=_
  rw [←h,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

/-- Exact double count with the sites in their original physical order. -/
theorem distance_sum (C : TwoQubitCircuit (n+2)) :
    distanceSum C = ∑ e : Fin (n+1), crossCutGateCount (leftBlock e) C := by
  unfold distanceSum crossCutGateCount
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simpa only [card_filter] using
    (count_cuts (C.architecture.sites j).1 (C.architecture.sites j).2).symm

theorem distance_lower (C : TwoQubitCircuit (n+2)) (q : ℕ) :
    (n+1-(cheap q C).card)*(q+1) ≤ distanceSum C := by
  let S := (cheap q C)ᶜ
  have hs : S.card=n+1-(cheap q C).card := by
    rw [show S=(cheap q C)ᶜ from rfl,card_compl,Fintype.card_fin]
  rw [←hs,distance_sum]
  calc
    _ = ∑ _e ∈ S, (q+1) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ e ∈ S, crossCutGateCount (leftBlock e) C := by
      apply sum_le_sum
      intro e he
      exact Nat.succ_le_of_lt (lt_of_not_ge fun h =>
        mem_compl.mp he (mem_filter.mpr ⟨mem_univ _,h⟩))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

def Fits (ω : PathPauliDisorder) (n : ℕ) (t ε : ℝ) (C : TwoQubitCircuit (n+2)) :=
  ∃ z : ℂ, ‖z‖=1 ∧
    ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • C.eval.val‖ ≤ ε

/-- The approximation, the date, and the set of cheap cuts may all
adapt to the same draw. The only error restriction is ε² < 2. -/
theorem gaussian_cuts :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ q : ℕ, ∀ A T η ε : ℝ, 0<A → 0<η → ε^2<2 →
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T, ∀ C : TwoQubitCircuit (n+2),
        Fits ω n t ε C → ((cheap q C).card:ℝ)<η*(n+1:ℕ) := by
  filter_upwards [gaussian_vectors] with ω hw
  intro q A T η ε ha hη hε
  let r := 4^q+1
  have hb : 0 < 1-ε^2/2 := by linarith only [hε]
  filter_upwards [hw r (Nat.succ_pos _) A T η _ ha hη (pow_pos hb r)] with n hn
  rintro t ht C ⟨z,hz,hfit⟩
  have hv := unit_circuit hz C
  have hu := unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)) t
  exact hn t ht _ (unit_state r hv) (overlap r hu hv hε hfit) _
    (fun e he => killed (Nat.lt_succ_self _) (mem_filter.mp he).2 z)

/-- For each fixed ε² < 2 the total length per site eventually
exceeds every constant. Bounded-range circuits must therefore use
superlinearly many gates even at one fixed positive date. -/
theorem gaussian_length :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ A T ε : ℝ, 0<A → ε^2<2 → ∀ L : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T, ∀ C : TwoQubitCircuit (n+2),
        Fits ω n t ε C → L*(n+2)<distanceSum C := by
  filter_upwards [gaussian_cuts] with ω hw
  intro A T ε ha hε L
  filter_upwards [hw (4*L) A T (1/2) ε ha (by norm_num) hε] with n hn
  intro t ht C he
  have h := hn t ht C he
  have hh : 2*(cheap (4*L) C).card<n+1 := by
    exact_mod_cast (show 2*((cheap (4*L) C).card:ℝ)<((n+1:ℕ):ℝ) by linarith only [h])
  let N := n+1-(cheap (4*L) C).card
  have hq : n+2≤4*N := by unfold N; omega
  refine lt_of_lt_of_le ?_ (distance_lower C (4*L))
  calc L*(n+2) ≤ L*(4*N) := Nat.mul_le_mul_left L hq
       _ = N*(4*L) := by ring
       _ < N*(4*L+1) := by rw [Nat.mul_succ]; unfold N; omega

theorem gaussian_finite_range :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ A T ε : ℝ, 0<A → ε^2<2 → ∀ L R : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T, ∀ C : TwoQubitCircuit (n+2),
        Fits ω n t ε C →
        (∀ j, spacing (C.architecture.sites j).1 (C.architecture.sites j).2 ≤ R) →
          L*(n+2)<C.gateCount := by
  filter_upwards [gaussian_length] with ω hw
  intro A T ε ha hε L R
  filter_upwards [hw A T ε ha hε (R*L)] with n hn
  intro t ht C hfit hr
  have he : distanceSum C ≤ R*C.gateCount := by
    refine (sum_le_sum (fun j _ => hr j)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm]
  have h := (hn t ht C hfit).trans_le he
  rw [Nat.mul_assoc] at h
  exact lt_of_not_ge fun hg => h.not_ge (Nat.mul_le_mul_left R hg)

#print axioms distance_sum
#print axioms gaussian_cuts
#print axioms gaussian_length
#print axioms gaussian_finite_range

end
end GaloisForLFunctions.HTGeometry.PhysicalLength
