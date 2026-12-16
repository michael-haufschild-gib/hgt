import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Packets
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Dimers.Physical
import GaloisForLFunctions.HTGeometry.OrderTwoPeriodDeletionPhaseSplit

/-! # Conditional absolute continuity at original circuit contacts

Hide m+1 independent dimer directions, but reveal m real mixtures of
the energies and every other coupling. The first crossing and each
absolute first visit still avoid every prescribed null test if the
mixtures contain no integral charge. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
noncomputable section
open Set MeasureTheory Filter Topology
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
variable {n r : ℕ}
open AlgebraicTimes AlgebraicCurves.ExcursionResonances PathMonodromy ExactContacts
variable {k : ℕ}
open SpectralJets.IsospectralFrames PathMonodromy.Dimers
open PrescribedTimes

/-- No nonzero balanced integer combination of energies belongs to
the span of the readings modulo the trace. -/
def FreeOfCharges (c : ListOf k r) :=
  ∀ m : Levels k → ℤ, m ≠ 0 → (∑ j, m j) = 0 →
    independentModConstants (Fin.cons (fun j => (m j:ℝ)) c)

def hidden (a : Fin (r+1) → Sensor (k+1)) : Plane k r :=
  directions (axis (k+1) ∘ a)

private theorem pack_row (m : Levels k → ℤ) (c : ListOf k r) :
    pack (rowValue m) (observe c) = observe (Fin.cons (fun j => (m j:ℝ)) c) := by
  funext x i
  cases i using Fin.cases with
  | zero =>
    simp only [pack,Fin.cons_zero,rowValue,AlgebraicCurves.ExcursionResonances.reading,observe,readings]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  | succ i => simp only [pack,observe,readings,Fin.cons_succ]

theorem detect_readings {a : Fin (r+1) → Sensor (k+1)} (ha : Function.Injective a)
    {c : ListOf k r} (hc : FreeOfCharges c) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, Detects (hidden a) (sample k ω) c := by
  obtain ⟨p,hp,hf⟩ := paired_witness a ha
  have h (m : Levels k → ℤ) : ∀ᵐ ω ∂pathPauliDisorderLaw, m ≠ 0 → (∑ j, m j)=0 →
      Regular (hidden a) (pack (rowValue m) (observe c)) (sample k ω) := by
    by_cases hm : m ≠ 0 ∧ (∑ j, m j)=0
    · let C : ListOf k (r+1) := Fin.cons (fun j => (m j:ℝ)) c
      filter_upwards [simple_prefix,gaussian_pairing k (words a) C (hc m hm.1 hm.2) p hp hf]
        with ω hs hω _ _
      obtain ⟨A,hA,hi⟩ := submersion_readings _ (hs k) (axis (k+1) ∘ a) C (hω 1)
      rw [pack_row,Regular]
      change Function.Injective ((fderiv ℝ (observe C) (sample k ω)).comp (hidden a))
      rw [hA.hasFDerivAt.fderiv]
      exact hi
    exact .of_forall fun _ h₁ h₂ => (hm ⟨h₁,h₂⟩).elim
  exact ae_all_iff.mpr h

def Times (k : ℕ) (x : Couplings k) (P : ℝ → Prop) :=
  P (initial (k+1) x) ∧ ∀ s ≤ nearHilbertContinuousCircuitBudget (k+3),
    P (absolute (k+1) s x)

/-- The first near-Hilbert crossing and all first visits on the same
excursion pass the joint test. An auxiliary translation inside the
hidden plane leaves all the revealed couplings unchanged. -/
theorem gaussian_sections {m : ℕ → ℕ}
    {a : ∀ k, Fin (m k+1) → Sensor (k+1)} (ha : ∀ k, Function.Injective (a k))
    {c : ∀ k, ListOf k (m k)} (hc : ∀ k, FreeOfCharges (c k))
    {N : ∀ k, Set (Couplings k × Fields (m k+1))} (hN : ∀ k, volume (N k)=0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      Times k (sample k ω) (Passed (hidden (a k)) (c k) (N k) (sample k ω)) := by
  let property (k) (ω) (f : Couplings k → ℝ) :=
    let x := sample k ω
    AnalyticAt ℝ f x → f x ≠ 0 → Equation x (f x) →
      Passed (hidden (a k)) (c k) (N k) x (f x)
  have grant (k) (f : Couplings k → ℝ) : ∀ᵐ ω ∂pathPauliDisorderLaw, property k ω f := by
    filter_upwards [(prefix_density k).ae (ae_passed (hidden (a k)) (c k) f (hN k)),
      simple_prefix,detect_readings (ha k) (hc k)] with ω h hs hd
    exact h (hs k) hd
  filter_upwards [ae_all_iff.mpr fun k => grant k (initial (k+1)),
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun s => grant k (absolute (k+1) s),
    gaussian_stable_dates,contact_equations] with ω h h' hdate hrel
  filter_upwards [hdate,hrel] with k hk hr
  obtain ⟨hp,ha,hw⟩ := hk
  refine ⟨h k ha hp.ne' hr.1,?_⟩
  intro s hs
  obtain ⟨h₀,h₁,_⟩ := hw s hs
  have hv : initial (k+1) (sample k ω) < absolute (k+1) s (sample k ω) := sub_pos.mp h₀
  exact h' k s h₁ (hp.trans hv).ne' (hr.2 s hs)

/-- A disjoint pair of energies per reading, and one unused energy. -/
abbrev Slots (k r : ℕ) := Option (Fin r × Bool) ↪ Levels k

def mixtures (b : Slots k r) : ListOf k r :=
  fun i j => (if b (some (i,false))=j then 1 else 0) +
    (if b (some (i,true))=j then Real.sqrt 2 else 0)

theorem free_mixtures (b : Slots k r) : FreeOfCharges (mixtures b) := by
  intro m hm hb v he
  let z := b none
  have htail (i : Fin r) : v i.succ=0 := by
    let j := b (some (i,false))
    let l := b (some (i,true))
    have hj : v 0 * (m j:ℝ) + v i.succ = v 0 * (m z:ℝ) := by
      simpa [combine,Fin.sum_univ_succ,mixtures,j,z,b.injective.eq_iff,mul_ite] using he j z
    have hl : v 0 * (m l:ℝ) + v i.succ*Real.sqrt 2 = v 0 * (m z:ℝ) := by
      simpa [combine,Fin.sum_univ_succ,mixtures,l,z,b.injective.eq_iff,mul_ite] using he l z
    by_cases h0 : v 0=0
    · simpa only [h0,zero_mul,zero_add] using hj
    have hz : (m l:ℝ) - m z + ((m z:ℝ)-m j)*Real.sqrt 2=0 := by
      apply mul_left_cancel₀ h0
      rw [mul_zero]
      linear_combination hl - Real.sqrt 2 * hj
    have H := rational_sqrtTwo_relation ((m l:ℚ)-m z) ((m z:ℚ)-m j)
      (by push_cast; exact hz)
    have heq : m z=m j := by exact_mod_cast sub_eq_zero.mp H.2
    rw [heq] at hj
    exact add_left_cancel (hj.trans (add_zero _).symm)
  have hz (j : Levels k) : v 0*(m j:ℝ)=v 0*(m z:ℝ) := by
    simpa only [combine,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,htail,zero_mul,
      Finset.sum_const_zero,add_zero] using he j z
  have h0 : v 0=0 := by
    by_contra h
    have hc (j) : m j=m z := by exact_mod_cast mul_left_cancel₀ h (hz j)
    have hsum : (∑ j, m j) = Fintype.card (Levels k) • m z := by
      simp only [fun j => hc j,Finset.sum_const,Finset.card_univ]
    rw [hsum,nsmul_eq_mul] at hb
    have hval := (mul_eq_zero.mp hb).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact hm (funext fun j => (hc j).trans hval)
  exact funext fun i => Fin.cases (motive:=fun j => v j=0) h0 htail i

/-- Explicit irrational mixtures, with no nonresonance test. -/
theorem gaussian_mixtures {m : ℕ → ℕ}
    (a : ∀ k, Fin (m k+1) ↪ Sensor (k+1)) (b : ∀ k, Slots k (m k))
    {N : ∀ k, Set (Couplings k × Fields (m k+1))} (hN : ∀ k, volume (N k)=0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      Times k (sample k ω) (Passed (hidden (a k)) (mixtures (b k)) (N k) (sample k ω)) :=
  gaussian_sections (a:=fun k => a k) (fun k => (a k).injective)
    (fun k => free_mixtures (b k)) hN

#print axioms detect_readings
#print axioms gaussian_sections
#print axioms free_mixtures
#print axioms gaussian_mixtures
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
