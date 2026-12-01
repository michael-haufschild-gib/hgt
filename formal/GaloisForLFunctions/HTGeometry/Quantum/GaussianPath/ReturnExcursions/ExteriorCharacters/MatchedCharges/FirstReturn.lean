import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.MatchedCharges.Fibers
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.Supports.HammingPrice
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.Supports.LargeDifferences
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.FirstReturn

/-! # Matching charges at the original first circuit return -/

open Matrix Finset Filter
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges
open AngularWindings.PhysicalTubes PrecisionReturns PhaseBoundary.FiniteCertificates.BudgetComparisons
noncomputable section

/-- At the first visit after the crossing from identity, any labeling
of the half-size energy subsets with at most (1.01^D) labels retains
a macroscopic signed correlation between subsets of equal label. -/
theorem first_return_matched :
    ∀ᶠ k : ℕ in atTop, ∀ ω : PathPauliDisorder,
      let K := k+3
      let n := 2^(k+1)
      let H := generator (pathPauliDisorderShell ω (k+1))
      let σ := Iterated.crossing H (nearHilbertContinuousCircuitBudget K) 0
      let V := H.2.isHermitian.eigenvectorUnitary
      ∀ s : ℕ, let v := firstVisit H σ s (1/10)
        let p (i) := Complex.exp (((-v*H.2.isHermitian.eigenvalues i:ℝ):ℂ)*Complex.I)
        (∃ C : TwoQubitCircuit K, C.gateCount ≤ s ∧ v∈laboratoryDates H C.eval (1/10)) ∧
          ∀ W : TwoQubitCircuit K, v∈laboratoryDates H W.eval (1/10) →
            ∀ M : ℕ, (M:ℝ)≤(101/100:ℝ)^(4*n) → ∀ label : Finset (Fin K → Bool) → Fin M,
              (1/2:ℝ)*((4*n).choose (2*n):ℝ)^2*(199/200)^(4*n) ≤
                M*matched (univ.powersetCard (2*n)) label
                  (amplitude (star (V⁻¹*W.eval*V).val) p) n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (quarter_price_of_base (c:=199/202) (by norm_num))
  filter_upwards [eventually_ge_atTop N] with k hk
  intro ω K n H σ V s v p
  have hn : N≤n := hk.trans ((Nat.le_succ k).trans (show k+1≤2^(k+1) from Nat.lt_two_pow_self.le))
  have hd : 2^K=4*n := by dsimp only [n,K]; rw [show k+3=(k+1)+2 by omega,pow_add]; ring
  have hdim : Fintype.card (Fin K → Bool)=4*n := by simpa only [Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool] using hd
  obtain ⟨hvisit,hall⟩ := first_return_characters k ω s
  refine ⟨hvisit,?_⟩
  intro W hw M hM label
  let F := (univ : Finset (Fin K → Bool)).powersetCard (2*n)
  let B : ℝ := (4*n).choose (2*n)
  let U := (V⁻¹*W.eval*V)⁻¹
  let a := amplitude U.val p
  have hc : (F.card:ℝ)=B := by simp [F,B,hdim]
  have ha (S : Finset (Fin K → Bool)) : ‖a S‖≤1 := by
    have hp (i) : ‖p i‖=1 := Complex.norm_exp_ofReal_mul_I _
    simpa only [a,amplitude,norm_mul,norm_prod,hp,prod_const_one,mul_one] using
      principal_weight_le U S
  have hh := hall W hw (2*n) (hd ▸ (by omega))
  change ((2^K).choose (2*n):ℝ)*(199/200)^min (2*n) (2^K-2*n) ≤ ‖∑ S ∈ F, a S‖ at hh
  rw [hd,show 4*n-2*n=2*n by omega,min_self] at hh
  have hB : 0≤B := Nat.cast_nonneg _
  have hs := pow_le_pow_left₀ (mul_nonneg hB (by positivity : (0:ℝ)≤(199/200)^(2*n))) hh 2
  rw [mul_pow,←pow_mul,show 2*n*2=4*n by omega] at hs
  have hf := fiber_floor F label a (fun S _ => ha S) n
  rw [Fintype.card_fin,hc,hdim,mul_add] at hf
  have hprice : (M:ℝ)*(B*(2^n*(3/2)^(4*n)))≤1/2*B^2*(199/200)^(4*n) := by
    calc
      _ ≤ (101/100:ℝ)^(4*n)*(B*((1/2)*B*(199/202)^(4*n))) :=
        mul_le_mul hM (mul_le_mul_of_nonneg_left (hN n hn) hB) (by positivity) (by positivity)
      _ = (1/2)*B^2*((101/100:ℝ)*(199/202))^(4*n) := by rw [mul_pow]; ring
      _ = _ := by norm_num
  change 1/2*B^2*(199/200)^(4*n)≤M*matched F label a n
  linarith only [hs.trans hf,hprice]

#print axioms first_return_matched
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges
