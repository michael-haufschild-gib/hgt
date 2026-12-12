import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.NumberedPacket
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Pullback
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SpectralSorting.BinaryPhases

/-! # A common simple chain detecting all balanced energy charges -/

open Matrix Finset Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
open Majorana SpectralSorting
noncomputable section
variable {K : ℕ}

def dyadic (K : ℕ) (i : Fin K) : ℝ := 2^i.val

theorem dyadic_pos (i : Fin K) : 0 < dyadic K i := pow_pos (by norm_num) _

theorem dyadic_squares (K : ℕ) : Function.Injective fun i => dyadic K i ^ 2 := by
  intro i j h
  have he := (pow_left_inj₀ (dyadic_pos i).le (dyadic_pos j).le two_ne_zero).mp h
  exact Fin.ext ((pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective he)

theorem level_dyadic (x : Fin K → Bool) :
    level (dyadic K) x = (∑ i : Fin K, (2:ℝ)^i.val) - 2*(Nat.ofBits x:ℝ) := by
  rw [level,binary_sum]
  push_cast
  rw [Finset.mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> simp [dyadic,spin,hx]
  ring

theorem dyadic_levels (K : ℕ) : Function.Injective (level (dyadic K)) := by
  intro x y h
  rw [level_dyadic,level_dyadic,sub_right_inj,mul_right_inj' two_ne_zero] at h
  apply (binaryIndex K).injective
  apply Fin.ext
  exact Nat.cast_injective (R:=ℝ) h

def witness (K : ℕ) := physical (dyadic K) 1

theorem simple_witness (K : ℕ) : witness K ∈ simpleEnsembleLocus (chainPauliFin_isHermitian K) :=
  (simple_family dyadic_pos (dyadic_squares K) (dyadic_levels K) (w:=1) (fun _ => one_pos)).1

/-- Any nonzero polynomial of signed moments forces one nonzero derivative
whose innermost letter is the corresponding physical field. -/
theorem from_response (i : Fin K) (T : Finset (Fin K)) (m : Fin (2^K) → ℝ)
    (hp : response (i.val+1) (dyadic K) T (m ∘ label (dyadic K)) ≠ 0) :
    ∃ u : List (Coordinates K), u.length ≤ T.card ∧
      ∑ j, m j * realMixed (u ++ [onsiteZ i]) (fun θ => levels K θ j) (witness K) ≠ 0 := by
  let d := dyadic K
  let e := label d
  let γ := fun t => physical d (masses T t)
  let F := fun x θ => levels K θ (e x)
  let c := m ∘ e
  have h₀ : γ 0 = witness K := by simp only [γ,masses_zero,witness,d]
  have hi := dyadic_squares K
  have hγ (l : ℕ) : ContDiffAt ℝ l γ 0 := smooth_physical dyadic_pos hi T
  have hf (w x) : AnalyticAt ℝ (realMixed w (F x)) (γ 0) := by
    rw [h₀]
    exact ((sorted_root_differentials (integralGenerators K) GaussianInt.toComplex (chainPauliFin K)
      (funext (generators_map K)) (chainPauliFin_isHermitian K) _ (simple_witness K) (e x)).2 w).1
  let a := fun t => normalization (r:=i.val+1) i.isLt d (masses T t)
  let p := response (i.val+1) d T c
  have ha : ContDiffAt ℝ p.natDegree a 0 := smooth_normalization i.isLt dyadic_pos hi T
  have he : (fun t => p.eval t) =ᶠ[𝓝 0] a * fun t => reading F c [onsiteZ i] (γ t) := by
    filter_upwards [masses_pos T] with t ht
    change Polynomial.eval t (response (i.val+1) d T c) =
      a t * ∑ x, c x * realMixed [onsiteZ i] (F x) (γ t)
    rw [polynomial_compression i.isLt dyadic_pos hi T c ht]
    exact congrArg (a t * ·) (sum_congr rfl fun x _ =>
      congrArg (c x * ·) (sorted_slope dyadic_pos hi (dyadic_levels K) ht x i).symm)
  obtain ⟨u,hu,hv⟩ := detect_polynomial c hγ hf [onsiteZ i] hp ha he
  refine ⟨u,hu.trans (response_degree _ _ _ _),?_⟩
  rw [←Equiv.sum_comp e (fun j => m j * realMixed (u ++ [onsiteZ i]) (fun θ => levels K θ j) (witness K))]
  rw [h₀] at hv
  exact hv

/-- At a single regular choice of all physical couplings, orders
1 through ⌊K/2⌋+1 detect every nonzero balanced real charge. -/
theorem witness_separates (m : Fin (2^K) → ℝ) (hm : m ≠ 0) (hz : ∑ j, m j = 0) :
    ∃ (i : Fin K) (u : List (Coordinates K)), u.length ≤ K / 2 ∧
      ∑ j, m j * realMixed (u ++ [onsiteZ i]) (fun θ => levels K θ j) (witness K) ≠ 0 := by
  let e := label (dyadic K)
  have hc : m ∘ e ≠ 0 := fun h => hm (funext fun j => by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] using congrFun h (e.symm j))
  obtain ⟨r,T,hr,hK,ht,_,hp⟩ := short_response dyadic_pos (dyadic_squares K)
    (m ∘ e) hc ((e.sum_comp m).trans hz)
  cases r with
  | zero => exact (Nat.lt_irrefl _ hr).elim
  | succ r =>
    let i : Fin K := ⟨r,hK⟩
    obtain ⟨u,hu,hv⟩ := from_response i T m hp
    exact ⟨i,u,hu.trans ht,hv⟩

#print axioms witness_separates
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
