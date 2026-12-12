import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Tubes
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Orbit.Windows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.FirstVisit

/-! # Affinely retimed windows on a perturbed frozen chain

A grid in each clock offset covers continuous windows. All dates
and slopes may be chosen after both chains are known. -/

open Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {n : ℕ}
open Orbit SharpOccupation Repulsion UniformResponse
open private probe_count near_probe sample_time from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Orbit.Windows

def visits (x y : Coeff n) (t B : ℝ) (a b : Fin (Orbit.count (n+2)) → ℝ) :=
  {z ∈ Set.Icc (0:ℝ) B | ∃ j, ∃ u ∈ Set.Icc (b j) (b j + width (n+2)),
    t+a j*z+u ∈ visitSet (generator (shiftField x y t z)) (budget (n+2)) (1/10)}

def Avoids (x y : Coeff n) :=
  ∀ B : ℝ, horizon (n+2) ≤ B → ∀ M : ℝ, 1 ≤ M →
    ∀ t : ℝ, ((2:ℝ)^(n+2))^20*(M*B^2) ≤ t →
    ∀ a b : Fin (Orbit.count (n+2)) → ℝ, (∀ j, |a j|+|b j|+width (n+2) ≤ M) →
    volume.real (visits x y t B a b) ≤ 1/(2:ℝ)^((n+2)/16)*B

private theorem charge_probes {K : ℕ} (hk : 4096 ≤ K) :
    (Fintype.card (probes K):ℝ) * (1/(2:ℝ)^(K+K/8)) ≤ 1/(2:ℝ)^(K/16) := by
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h : (Fintype.card (probes K):ℝ) ≤ 2^(K+K/16) := by exact_mod_cast probe_count hk
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^(K/16))).trans
  rw [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Deterministic transfer from separated responses to clocks with
independent slopes and a full interval of offsets at each slope. -/
theorem windows (x y : Coeff n) (F : Finset ℂ) (hf : hasNet F)
    (hK : 128*(3*F.card+1) ≤ n+2) (hk : 4096 ≤ n+2)
    (hr : ∀ v : Coeff n, rise variation x v ≤ UniformResponse.rate n*mass v^2)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2) (hy : mass y ≤ ((n+2:ℕ):ℝ)^2)
    (hgood : Usable x y) : Avoids x y := by
  intro B hB M hM t ht a b hab
  let K := n+2
  let d : Fin (Orbit.count K) → ℝ := fun _ => Orbit.cutoff K
  let v (i : probes K) := sample_time d i - Orbit.cutoff K + b i.1
  let A (i : probes K) := nearLine x y t (a i.1) (v i) M B
  have hsub : visits x y t B a b ⊆ ⋃ i, A i := by
    rintro z ⟨hz,j,u,hu,ht'⟩
    have hg : Orbit.cutoff K+(u-b j) ∈ Set.Icc (max (Orbit.cutoff K) (d j)) (max (Orbit.cutoff K) (d j)+width K) := by
      rw [show d j = Orbit.cutoff K from rfl,max_self]
      exact ⟨le_add_of_nonneg_right (sub_nonneg.mpr hu.1),
        add_le_add_right (sub_le_iff_le_add'.mpr hu.2) _⟩
    obtain ⟨i,hi,he⟩ := near_probe (by unfold K; omega) d j hg
    refine Set.mem_iUnion.mpr ⟨i,hz,u,?_,?_,?_⟩
    · rw [hi]
      have h : |u| ≤ |b j|+width K := by
        apply abs_le.mpr
        constructor
        · linarith only [hu.1,neg_le_abs (b j),Nat.cast_nonneg (α:=ℝ) (width K)]
        · exact hu.2.trans (add_le_add_left (le_abs_self _) _)
      exact (add_le_add_right h _).trans (by rw [←add_assoc]; exact hab j)
    · rwa [show v i-u = sample_time d i-(Orbit.cutoff K+(u-b j)) by unfold v; rw [hi]; ring]
    · rwa [hi]
  have hfin : volume (⋃ i, A i) ≠ ⊤ := measure_ne_top_of_subset
    (Set.iUnion_subset fun _ _ hz => hz.1) measure_Icc_lt_top.ne
  have h (i : probes K) : volume.real (A i) ≤ 1/(2:ℝ)^(K+K/8)*B :=
    thin x y F hf hK hr hx hy hgood hM hB ht _ _
  apply (measureReal_mono hsub hfin).trans ((measureReal_iUnion_fintype_le A).trans _)
  apply (sum_le_sum fun i _ => h i).trans
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (charge_probes hk)
    ((pow_pos (by norm_num : (0:ℝ) < 2) _).le.trans hB)

/-- Simultaneous in the base date, amplitude range and clock corrections. -/
theorem gaussian_retimed :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᵐ ξ ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      Avoids (draw (k+1) ω) (longitudinal (draw (k+1) ξ)) := by
  obtain ⟨F,_,hf⟩ := scalar_net
  filter_upwards [typical] with ω hw
  filter_upwards [hw] with ξ hξ
  filter_upwards [hξ,eventually_ge_atTop (128*(3*F.card+1)),eventually_ge_atTop 4096]
    with k hk hk' hmin
  obtain ⟨hu,hx,hy,hr⟩ := hk
  exact windows _ _ F hf (by omega) (by omega) hr hx hy hu

/-- Even an origin determined by the perturbed draw cannot make its
first visit follow these affine predictions on a large set of amplitudes. -/
theorem Avoids.first {x y : Coeff n} (h : Avoids x y)
    {B M t : ℝ} (hB : horizon (n+2) ≤ B) (hM : 1 ≤ M)
    (ht : ((2:ℝ)^(n+2))^20*(M*B^2) ≤ t)
    (a b : Fin (Orbit.count (n+2)) → ℝ) (hab : ∀ j, |a j|+|b j|+width (n+2) ≤ M) :
    volume.real {z ∈ Set.Icc (0:ℝ) B | ∃ j, ∃ o : ℝ, ∃ s ≤ budget (n+2),
      firstCircuitVisit (generator (shiftField x y t z)) s o - (t+a j*z) ∈
        Set.Icc (b j) (b j+width (n+2))} ≤ 1/(2:ℝ)^((n+2)/16)*B := by
  apply le_trans _ (h B hB M hM t ht a b hab)
  apply measureReal_mono _ (measure_ne_top_of_subset (fun _ hv => hv.1) measure_Icc_lt_top.ne)
  rintro z ⟨hz,j,o,s,hs,hu⟩
  let H := generator (shiftField x y t z)
  refine ⟨hz,j,_,hu,?_⟩
  rw [show t+a j*z+(firstCircuitVisit H s o-(t+a j*z)) = firstCircuitVisit H s o by ring]
  obtain ⟨c,hc,C,hC,he⟩ :=
    (PrecisionReturns.firstVisit_isLeast H o s (by norm_num : (0:ℝ)<1/10)).1.2
  exact ⟨c,hc,C,hC.trans hs,he⟩

#print axioms gaussian_retimed
#print axioms Avoids.first

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
