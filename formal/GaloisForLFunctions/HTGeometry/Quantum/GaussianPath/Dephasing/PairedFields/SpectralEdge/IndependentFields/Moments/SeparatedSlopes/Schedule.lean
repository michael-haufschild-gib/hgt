import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.PhysicalTail
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.SeparatedSlopes.NearCollisions

/-! # Scheduled circuit dates and the gradients of the first energy levels

The local Pauli expectations of an energy eigenstate are the gradient of
its energy in the couplings. Every scheduled date fails to be affordable
unless the gradients of the first r levels have near-colliding order-q
multisets of large total weight, outside an event bounded here. -/

open MeasureTheory Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
noncomputable section

theorem firstRanks_card (I : Type*) [Fintype I] (r : ℕ) (hr : r ≤ Fintype.card I) :
    (firstRanks I r hr).card=r := by
  rw [firstRanks,card_map,card_univ,Fintype.card_fin]

/-- The exceptional probability has three parts: the base field has
near-collision weight above c, a net circuit matches the replica diagonal,
the admitted collisions or the Gaussian tail at some date, and the
frozen-basis reading error, paid once. -/
theorem collision_edge_schedule {ι : Type*} [Fintype ι] (n r : ℕ)
    (hr : r ≤ Fintype.card (Fin (n+2) → Bool)) (hr₀ : 0<r) {T L ρ c : ℝ} (δ : ℝ)
    (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (hc : 0 ≤ c) (q : ℕ)
    (s : ι → ℕ) (ε t : ι → ℝ) (ht : ∀ i, |t i| ≤ T) (hε : ∀ i, ε i+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    let τ (i : ι) := 1-(ε i+ρ+1/4)
    pathPauliDisorderLaw.real ((fun ω l => pathPauliDisorderShell ω n l) ⁻¹'
      (⋃ i, BlockDilations.affordableDraw n (s i) (ε i) (t i))) ≤
      (fieldLaw n).real {h | c<nearCollisionWeight (fun _ : R => (r:ℝ)⁻¹) (v h) q δ} +
        (∑ i, atMostQuarterCircuitEntropyBound (n+2) (s i)*
          (fidelityReplicaPermutationFloor (fun _ : R => (r:ℝ)⁻¹) q+c+
            Real.exp (-((t i*(L/T))^2*δ)/2))/τ i^(2*q)) +
        4*Fintype.card (PathLabel n)*(r:ℝ)*L^2/(T*ρ) := by
  classical
  intro R v τ
  let W : ℝ := (r:ℝ)⁻¹
  have hr' : (0:ℝ)<r := Nat.cast_pos.mpr hr₀
  have hW : 0<W := inv_pos.mpr hr'
  let N (i : ι) := atMostQuarterCircuitEntropyBound (n+2) (s i)
  let F := fidelityReplicaPermutationFloor (fun _ : R => W) q
  let p (i : ι) := N i*(F+c+Real.exp (-((t i*(L/T))^2*δ)/2))/τ i^(2*q)
  have hτ (i : ι) : 0<τ i := by dsimp only [τ]; linarith only [hε i]
  have hN (i : ι) : 0 ≤ N i := by
    dsimp only [N]
    unfold atMostQuarterCircuitEntropyBound
    exact sum_nonneg fun k _ => by positivity
  have hF : 0 ≤ F := sum_nonneg fun k _ => fidelityReplicaMultiplicityWeight_nonneg (fun _ => hW.le) k k
  have hp (i : ι) : 0 ≤ p i :=
    div_nonneg (mul_nonneg (hN i) (add_nonneg (add_nonneg hF hc) (Real.exp_pos _).le))
      (pow_pos (hτ i) _).le
  have hone : ∑ _j : R, W=1 := by
    rw [sum_const,card_univ,Fintype.card_coe,firstRanks_card,nsmul_eq_mul]
    exact mul_inv_cancel₀ hr'.ne'
  have h := physical_schedule_twist_tail n r hr hT hL hρ hW s ε t p ht hε hp
  have hprice : 4*(Fintype.card (PathLabel n):ℝ)*(r:ℝ)^2*W*L^2/(T*ρ) =
      4*Fintype.card (PathLabel n)*(r:ℝ)*L^2/(T*ρ) := by
    dsimp only [W]
    field_simp
  rw [←hprice]
  refine h.trans (add_le_add (add_le_add (measureReal_mono ?_) le_rfl) le_rfl)
  intro h hh
  by_contra hnear
  apply hh
  intro i
  refine ⟨q,fun _ => W,fun _ => ⟨hW.le,le_rfl⟩,hone,?_⟩
  have hle : nearCollisionWeight (fun _ : R => W) (v h) q δ ≤ c := not_lt.mp hnear
  calc
    _ ≤ N i*slopeMoment (fun _ : R => W) (v h) q (t i*(L/T)) :=
      affine_trace_price_le n (s i) h R (fun _ => W) (fun _ => hW.le) q _ _ (t i)
    _ ≤ N i*(F+c+Real.exp (-((t i*(L/T))^2*δ)/2)) :=
      mul_le_mul_of_nonneg_left
        ((collision_slope_moment (fun _ => hW.le) hone (v h) q (t i*(L/T)) δ).trans
          (add_le_add (add_le_add le_rfl hle) le_rfl)) (hN i)
    _ = τ i^(2*q)*p i := by
      dsimp only [p]
      field_simp [(pow_pos (hτ i) (2*q)).ne']

/-- Separated gradients have no near-collisions: the exceptional event of
the base field is the failure of the separation. -/
theorem separated_edge_schedule {ι : Type*} [Fintype ι] (n r : ℕ)
    (hr : r ≤ Fintype.card (Fin (n+2) → Bool)) (hr₀ : 0<r) {T L ρ : ℝ} (δ : ℝ)
    (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (q : ℕ)
    (s : ι → ℕ) (ε t : ι → ℝ) (ht : ∀ i, |t i| ≤ T) (hε : ∀ i, ε i+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    let τ (i : ι) := 1-(ε i+ρ+1/4)
    pathPauliDisorderLaw.real ((fun ω l => pathPauliDisorderShell ω n l) ⁻¹'
      (⋃ i, BlockDilations.affordableDraw n (s i) (ε i) (t i))) ≤
      (fieldLaw n).real {h | ¬slopeSeparated (v h) q δ} +
        (∑ i, atMostQuarterCircuitEntropyBound (n+2) (s i)*
          (fidelityReplicaPermutationFloor (fun _ : R => (r:ℝ)⁻¹) q+
            Real.exp (-((t i*(L/T))^2*δ)/2))/τ i^(2*q)) +
        4*Fintype.card (PathLabel n)*(r:ℝ)*L^2/(T*ρ) := by
  intro R v τ
  have h := collision_edge_schedule n r hr hr₀ δ hT hL hρ le_rfl q s ε t ht hε
  simp only [add_zero] at h
  refine h.trans (add_le_add (add_le_add (measureReal_mono ?_) le_rfl) le_rfl)
  intro h hh hsep
  rw [Set.mem_setOf_eq,nearCollisionWeight_of_separated _ hsep] at hh
  exact lt_irrefl _ hh

#print axioms collision_edge_schedule
#print axioms separated_edge_schedule
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
