import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.Prescribed.Lengths
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.SingleDate
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ShortWindows.PrefixProbability

/-! # Physical gate complexity at prescribed lags on the K^(10/9) scale -/

open Set Real Filter MeasureTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

/-- At every prescribed confidence, an extensive gate floor holds at
each date up to a fixed multiple of K^(10/9). Both the gate density
and the lower time cutoff are independent of the confidence. -/
theorem gaussian_prescribed_date_confidence :
    ∃ τ>0, ∃ a>0, ∀ p>0, ∃ δ>0, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      ∀ t∈Icc a (δ*K^(10/9:ℝ)), pathPauliDisorderLaw.real
        {ω | HasProjectiveCircuitApproximation (n+2) (5/16) ⌊τ*K⌋₊
          (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)}≤p := by
  obtain ⟨τ,hτ,a,ha,c,hc,η,hη,C,hC,U,V,E,hm,hE,hdate⟩ := gaussian_packet_date
  refine ⟨τ,hτ,a,ha,fun p hp => ?_⟩
  let L := -log (p/6)
  let Q := max 2 (max (2*V) (max (2*L/c) (2*(L+1))))
  have h₂ : 2≤Q := le_max_left ..
  have hQ : 0<Q := lt_of_lt_of_le (by norm_num) h₂
  have hV : 2*V≤Q := (le_max_left ..).trans (le_max_right ..)
  have hcQ : 2*L/c≤Q := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hLQ : 2*(L+1)≤Q := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hexp : exp (-L)=p/6 := by rw [show -L=log (p/6) by simp [L],exp_log (by positivity)]
  let δ := 6*η/(C*Q*(3*Q)^(10/9:ℝ))
  have hδ : 0<δ := by dsimp only [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  have hbad := PrescribedTimes.ShortWindows.probability_vanishes pathPauliDisorderLaw
    (fun n => (E n)ᶜ) (fun n => (hm n).compl) (by simpa only [Set.notMem_compl_iff] using hE)
  filter_upwards [fixed_packet_lengths h₂ gaussianDensityFloor_pos U,
    hbad.eventually_lt_const (by positivity : 0<p/2)] with n hsize hbulk
  intro K t ht
  obtain ⟨N,hN,hKN,hlo,hhi,hr,hU,hbox⟩ := hsize
  let q := K/(3*(N:ℝ))
  let r := (n+1)/(3*N)
  have hK : 0<K := Nat.cast_pos.mpr (by omega)
  have hNp : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hq : 0≤q := div_nonneg hK.le (by positivity)
  have htime := fixed_packet_time hK hNp hQ hq hC hη hKN hhi t ht.2
  have h := hdate n N hN hU (by linarith only [hV,hlo]) hbox t ht.1 htime
  have h₁ : L≤c*q := by
    nlinarith only [(div_le_iff₀ hc).mp hcQ,mul_le_mul_of_nonneg_left hlo hc.le]
  have h₂' : L≤(r:ℝ) := by linarith only [hLQ,hr]
  have e₁ := (exp_le_exp.mpr (neg_le_neg h₁)).trans_eq hexp
  have e₂ := (exp_le_exp.mpr (neg_le_neg h₂')).trans_eq hexp
  let B : Set PathPauliDisorder := {ω | HasProjectiveCircuitApproximation (n+2) (5/16) ⌊τ*K⌋₊
    (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)}
  have hsub : B⊆(B∩E n)∪(E n)ᶜ := fun ω hw => by
    by_cases hω : ω∈E n
    · exact Or.inl ⟨hw,hω⟩
    · exact Or.inr hω
  have hh : pathPauliDisorderLaw.real (B∩E n)≤p/6+p/6+p/6 :=
    h.trans (add_le_add (add_le_add e₁ e₂) e₂)
  apply (measureReal_mono (μ:=pathPauliDisorderLaw) hsub (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  linarith only [hh,hbulk]

#print axioms gaussian_prescribed_date_confidence
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
