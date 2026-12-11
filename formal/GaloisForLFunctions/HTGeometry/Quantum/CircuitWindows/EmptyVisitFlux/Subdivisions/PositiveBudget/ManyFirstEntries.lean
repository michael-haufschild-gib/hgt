import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.PositiveBudget.OutsideOrigins
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.ManyEntries
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnSpacing.PhysicalComponents.CrossingRecords

/-! # Finite-horizon abundance of genuine positive-budget first entries -/

open Set MeasureTheory Filter
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
open SharpOccupation ReturnExcursions ReturnSpacing.PhysicalComponents
noncomputable section

/-- Genuine s-gate entries whose translated midpoint window stays inside a
near-Hilbert return excursion. -/
def hardMidpointEntries {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (z R G : ℝ) : Set ℝ :=
  {w | Entry (visitSet H s (1/10)) w ∧ IsExcursionWindow H (nearHilbertContinuousCircuitBudget K)
    (w/2+z-R) (2*R) G}

/-- Transfer distinct scalar witnesses to distinct first entries at budget s.
The one-unit displacement costs at most half the original midpoint radius. -/
theorem transfer_scalar_entries {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (S : Finset ℝ)
    {R₀ G z : ℝ} (hR : 1≤R₀)
    (hvisit : ∀ a : ℝ, ∃ t∈Icc a (a+G), t∈visitSet H 0 (1/10))
    (hS : ∀ t∈S, Entry (visitSet H 0 (1/10)) t)
    (hout : ∀ t∈S, 9/80 < orbitCircuitDistance H s (t-1))
    (hsep : ∀ x∈S, ∀ y∈S, x<y → 1<y-x)
    (hwin : ∀ t∈S, ∀ u∈Icc (t/2+z-R₀) (t/2+z-R₀+2*R₀),
      1/8<orbitCircuitDistance H (nearHilbertContinuousCircuitBudget K) u) :
    let v := fun t => PrecisionReturns.firstVisit H (t-1) s (1/10)
    Set.InjOn v S ∧ ∀ t∈S, v t∈Ioc (t-1) t ∧ v t∈hardMidpointEntries H s z (R₀/2) G := by
  intro v
  have ht (t : ℝ) (hs : t∈S) : v t∈Ioc (t-1) t ∧ Entry (visitSet H s (1/10)) (v t) := by
    obtain ⟨c,hc,C,hC,he⟩ := (hS t hs).1
    exact first_from_outside_unit H s ⟨c,hc,C,hC.trans (Nat.zero_le _),he⟩ (hout t hs)
  have horder {x y : ℝ} (hx : x∈S) (hy : y∈S) (hxy : x<y) : v x<v y := by
    linarith only [(ht x hx).1.2,(ht y hy).1.1,hsep x hx y hy hxy]
  refine ⟨?_,?_⟩
  · intro x hx y hy h
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact ((horder hx hy hlt).ne h).elim
    · exact heq
    · exact ((horder hy hx hgt).ne h.symm).elim
  · intro t hmem
    obtain ⟨hw,hent⟩ := ht t hmem
    have hhard : ∀ u∈Icc (v t/2+z-R₀/2) (v t/2+z-R₀/2+2*(R₀/2)),
        1/8<orbitCircuitDistance H (nearHilbertContinuousCircuitBudget K) u := by
      intro u htime
      exact hwin t hmem u ⟨by linarith only [htime.1,hw.1,hR],by linarith only [htime.2,hw.2,hR]⟩
    exact ⟨hw,hent,hhard,fun j hj => excursion_of_hard_window H hj (by linarith only [hR]) hvisit hhard⟩

/-- Common scalar witnesses yield distinct genuine first visits at every
budget through a fixed factor above one bond sweep. All recovered midpoint
windows stay within long return excursions before the same finite deadline. -/
theorem gaussian_many_positive_first_entries :
    ∃ b > (0:ℝ), ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := 2^K
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      let Q := D/64
      let R := (2:ℝ)^(14*Q)/2
      let G := (2:ℝ)^(D^q)
      ∀ a z : ℝ, ∃ S : Finset ℝ, ∀ s : ℕ, (s:ℝ)≤(1+b)*((k+2:ℕ):ℝ) →
        let v := fun t => PrecisionReturns.firstVisit H (t-1) s (1/10)
        let F := S.image v
        2^(D-1) ≤ 2*F.card ∧ 2^(15*Q)*(2^(D-1)-F.card) ≤ 2^(D-1) ∧
        ∀ w∈F, w∈Ioc a (a+2+2*G) ∧ Entry (visitSet H s (1/10)) w ∧
          IsExcursionWindow H P (w/2+z-R) (2*R) G ∧
          ∃ t ∈ S, Entry (visitSet H 0 (1/10)) t ∧ 3/20 < orbitCircuitDistance H s (t-1) ∧
            w∈Ioc (t-1) t ∧ w=v t := by
  obtain ⟨b,hb,hu⟩ := gaussian_scalar_outside_at_unit_lag
  obtain ⟨q₁,hmany⟩ := gaussian_many_scalar_entry_excursions
  obtain ⟨q₂,hdeadline⟩ := gaussian_full_budget_robust_windows
  refine ⟨b,hb,max q₁ q₂,?_⟩
  filter_upwards [hu,hmany,hdeadline,eventual_unit_separation] with ω hu hm hd hs
  filter_upwards [hu,hm,hd,(tendsto_add_atTop_nat 1).eventually hs] with k hu hm hd hs
  intro K D H P Q R G a z
  let R₀ := (2:ℝ)^(14*Q)
  have hR : 1 ≤ R₀ := one_le_pow₀ (by norm_num)
  have hD : 0<D := Nat.two_pow_pos _
  have hG (q : ℕ) (hq : q ≤ max q₁ q₂) : (2:ℝ)^(D^q)≤G :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right hD hq)
  have hvisit (u : ℝ) : ∃ w∈Icc u (u+G), HasProjectiveCircuitApproximation K (1/10) 0
      (unitaryEvolution H.val w) := by
    obtain ⟨w,hw,hfit⟩ := hd.1 u
    exact ⟨w,⟨hw.1,hw.2.trans (add_le_add le_rfl (hG q₂ (le_max_right ..)))⟩,hfit⟩
  obtain ⟨S,hhalf,hlarge,hS⟩ := hm (a+1) z
  refine ⟨S,?_⟩
  intro s hprice v F
  obtain ⟨hinj,hent⟩ := transfer_scalar_entries H s S (z:=z) hR hvisit (fun t ht => (hS t ht).2.1)
    (fun t ht => (by norm_num : (9:ℝ)/80<3/20).trans (hu s hprice t (hS t ht).2.1.1))
    (fun x hx y hy => (hs (1/10) (show (1/10:ℝ)∈Ioc 0 (1/10) from ⟨by norm_num,le_rfl⟩)).2
      x (hS x hx).2.1.1 y (hS y hy).2.1) (fun t ht => (hS t ht).2.2.1)
  have hf : F.card=S.card := Finset.card_image_of_injOn hinj
  refine ⟨hf.symm ▸ hhalf,hf.symm ▸ hlarge,?_⟩
  intro w hw
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hdate,hscalar,_⟩ := hS t ht
  obtain ⟨hw,hfirst,hwindow⟩ := hent t ht
  change v t∈Ioc (t-1) t at hw
  have hv : v t∈Ioc a (a+2+2*G) :=
    ⟨by linarith only [hw.1,hdate.1],by linarith only [hw.2,hdate.2,hG q₁ (le_max_left ..)]⟩
  exact ⟨hv,hfirst,hwindow,t,ht,hscalar,hu s hprice t hscalar.1,hw,rfl⟩

#print axioms gaussian_many_positive_first_entries
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
