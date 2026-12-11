import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.CorrectedPairs.FieldClasses

/-! # Corrected phase coincidences at every rational multiple of a clock -/
open Finset Set MeasureTheory
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
open SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
open SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.CircuitWindings
noncomputable section

/-- The dates share a positive rational ratio. The cross-multiplied
definition also identifies zero only with itself. -/
def sameClock (u t : ℝ) : Prop :=
  ∃ a : ℕ, 0<a ∧ ∃ b : ℕ, 0<b ∧ (b:ℝ)*u=(a:ℝ)*t

private theorem common_multiple {A : Type*} (S : Finset A) (u : A→ℝ) (t : ℝ)
    (h : ∀ y∈S, sameClock (u y) t) :
    ∃ c : ℕ, 0<c ∧ ∀ y∈S, ∃ n : ℕ, (c:ℝ)*t=(n:ℝ)*u y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,Nat.one_pos,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨a,ha,b,_,he⟩ := h x (mem_insert_self ..)
    obtain ⟨c,hc,hm⟩ := ih (fun y hy => h y (mem_insert_of_mem hy))
    refine ⟨a*c,Nat.mul_pos ha hc,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · refine ⟨c*b,?_⟩
      push_cast
      linear_combination -(c:ℝ)*he
    · obtain ⟨n,hn⟩ := hm y hy
      refine ⟨a*n,?_⟩
      push_cast
      linear_combination (a:ℝ)*hn

private theorem phase_multiple {I : Type} (E : I→ℝ) (i : I) (n : ℕ) (t : ℝ) :
    anchorPhase E i ((n:ℝ)*t)=(anchorPhase E i t)^n := by
  unfold anchorPhase
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- For every circuit and every positive base time, count all faster
energy pairs whose corrected phases coincide anywhere on that entire
rational clock. Taking a common even multiple puts every raw ratio in
the very same circuit field at one nonzero date. -/
theorem gaussian_rational_clock_capacity :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let N := k+3
      let H : selfAdjoint (PrecisionReturns.Register N) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let E := H.2.isHermitian.eigenvalues
      ∀ C : TwoQubitCircuit N, ∀ t>(0:ℝ),
        let q (v : ℝ) (i) := anchorPhase E i v/unitPhase (lineValue H C i)
        let S := univ.filter (fun y : (Fin N→Bool)×(Fin N→Bool) =>
          E y.1<E y.2 ∧ ∃ u, sameClock u t ∧ q u y.1=q u y.2)
        let L := 16*C.gateCount+1
        2*S.card≤L*(L+1) := by
  filter_upwards [gaussian_all_date_phase_rank,gaussian_path_all_prefixes_maximally_projective] with ω hind hspec k
  intro N H E C t ht q S L
  obtain ⟨F,hF,hcF⟩ := squared_corrections_field k ω (hspec k).injective C
  choose u hclock hfit using fun y : S => (mem_filter.mp y.property).2.2
  let v (y : (Fin N→Bool)×(Fin N→Bool)) := if hy : y∈S then u ⟨y,hy⟩ else t
  have hv (y) (hy : y∈S) : v y=u ⟨y,hy⟩ := dif_pos hy
  obtain ⟨c,hc,hm⟩ := common_multiple S v t (fun y hy => hv y hy ▸ hclock ⟨y,hy⟩)
  let z := 2*(c:ℝ)*t
  have hz : 0<z := mul_pos (mul_pos two_pos (Nat.cast_pos.mpr hc)) ht
  obtain ⟨b,σ,hi⟩ := hind k z hz.ne'
  let p (i) := anchorPhase E i z
  let d (i) := unitPhase (lineValue H C i)
  have hd (i) : d i≠0 := Complex.exp_ne_zero _
  have hcap := field_pair_bound F hF (fun i => -E i) p (fun _ => Complex.exp_ne_zero _)
    b σ hi.algebraicClosure (L:=L) (by
      rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
      have hn : 2≤(2:ℕ)^(k+3) := (by norm_num : 2≤2^3).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      dsimp only [N,L]; omega)
  apply (Nat.mul_le_mul_left 2 (card_le_card ?_)).trans hcap
  intro y hy
  refine mem_filter.mpr ⟨mem_univ _,neg_lt_neg (mem_filter.mp hy).2.1,?_⟩
  obtain ⟨n,hn⟩ := hm y hy
  have hzn : z=((2*n:ℕ):ℝ)*v y := by dsimp only [z]; push_cast; linear_combination 2*hn
  have hr := hfit ⟨y,hy⟩
  rw [←hv y hy] at hr
  change anchorPhase E y.1 (v y)/d y.1=anchorPhase E y.2 (v y)/d y.2 at hr
  have hratio : anchorPhase E y.1 (v y)/anchorPhase E y.2 (v y)=d y.1/d y.2 :=
    (div_eq_div_iff (Complex.exp_ne_zero _) (hd _)).mpr (by
      have h := (div_eq_div_iff (hd _) (hd _)).mp hr
      rw [mul_comm (d y.1)]
      exact h)
  dsimp only [p]
  rw [hzn,phase_multiple,phase_multiple,←div_pow,hratio,pow_mul,div_pow]
  exact F.pow_mem (F.div_mem (hcF _) (hcF _)) n

#print axioms gaussian_rational_clock_capacity
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
