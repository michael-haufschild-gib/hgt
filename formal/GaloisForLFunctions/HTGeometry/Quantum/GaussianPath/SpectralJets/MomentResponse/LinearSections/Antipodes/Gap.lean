import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Antipodes.Samples

/-! # An entire path with no short opposite lag

The trit lost while crossing an edge is paid for explicitly.
One common lag label and two circuit labels suffice for every
other trit. -/

open Finset Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {K n : ℕ}
open Repulsion UniformResponse Retimed SharpOccupation
open MomentVolume PhaseMiranda
variable {S : Finset (Fin K)}
open private probe_count near_probe sample_time from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Orbit.Windows

abbrev Ticket (K : ℕ) (F : Finset ℂ) :=
  Orbit.probes K × Datum K F × Datum K F

theorem tickets {F : Finset ℂ} (hk : 4096+128*F.card ≤ K)
    (hs : S.card ≤ K/8) :
    K*(3*Fintype.card (Ticket K F)) < 3^Fintype.card (Kept S) := by
  let a := 6+K/64+(1+K/32)
  let d := Fintype.card (Kept S)
  have hd : d = K-S.card := kept_size S
  have hc : (2:ℕ)^(3*(d/2)) ≤ 3^d := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by norm_num : (2:ℕ)^3 ≤ 3^2) _).trans
      (by rw [←pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn : (atMostQuarterCircuitNet K (budget K)).card ≤ 2^a := by
    have hh := (atMostQuarterCircuitNet_card_real_le K (budget K)).trans
      (net_size (by omega) le_rfl (le_refl (budget K)))
    exact_mod_cast hh
  have hf : Fintype.card (Datum K F) ≤ 2^(F.card+a) := by
    simp only [Datum,Fintype.card_prod,Fintype.card_coe,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le hn
  have hT : Fintype.card (Ticket K F) ≤ 2^(K+K/16)*(2^(F.card+a)*2^(F.card+a)) := by
    unfold Ticket
    rw [Fintype.card_prod,Fintype.card_prod]
    exact Nat.mul_le_mul (probe_count (by omega)) (Nat.mul_le_mul hf hf)
  apply lt_of_lt_of_le _ hc
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ K |>.trans (binary_envelope K))
    (Nat.mul_le_mul (by norm_num : 3 ≤ (2:ℕ)^2) hT))
  simp only [←pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by unfold a; omega)

def lagBin (p : Orbit.probes K) :=
  sample_time (fun _ => Orbit.cutoff K) p - Orbit.cutoff K-half K

theorem bin (hk : 0 < K) {a b : ℝ} (h : |a-b| ≤ half K) :
    ∃ p : Orbit.probes K, |b+lagBin p-a| ≤ 1/(40*(K:ℝ)^2) := by
  let d := fun _ : Fin (Orbit.count K) => Orbit.cutoff K
  let j : Fin (Orbit.count K) := ⟨0,by unfold Orbit.count; positivity⟩
  let z := Orbit.cutoff K+(a-b+half K)
  have hz : z ∈ Set.Icc (max (Orbit.cutoff K) (d j)) (max (Orbit.cutoff K) (d j)+Orbit.width K) := by
    rw [show d j = Orbit.cutoff K from rfl,max_self]
    obtain ⟨hl,hu⟩ := abs_le.mp h
    unfold z half
    unfold half at hl hu
    exact ⟨by linarith only [hl],by linarith only [hu]⟩
  obtain ⟨p,_,hp⟩ := near_probe hk d j hz
  refine ⟨p,?_⟩
  rw [show b+lagBin p-a=sample_time d p-z by unfold lagBin z d;ring]
  exact hp

private theorem paired_reads {x : Coeff n} {F : Finset ℂ} (f : Labels n) (hF : hasNet F)
    (hr : ∀ v : Coeff n, rise variation x v ≤ rate n*mass v^2)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2) {T a b : ℝ}
    (hT : late (n+2) ≤ T) (ha : band T a) (hb : band T b)
    {u : Inputs (n+2)} (hu : u ∈ room (n+2))
    (h₁ : Fit (paint x T u) (budget (n+2)) a)
    (h₂ : Fit (paint x T (-u)) (budget (n+2)) b)
    (h : |a-b| ≤ half (n+2)) :
    ∃ p : Ticket (n+2) F, ∀ j d, lineValue x (emit u) (f j) = angle d →
      reads (value x (lagBin p.1) p.2.1 (f j)) (value x 0 p.2.2 (f j)) d := by
  obtain ⟨q,hq⟩ := bin (by omega) h
  obtain ⟨c,hc⟩ := record f hF hr hx hT ha hq hu h₁
  have hz : |b+0-b| ≤ 1/(40*((n+2:ℕ):ℝ)^2) := by rw [add_zero,sub_self,abs_zero]; positivity
  obtain ⟨e,he⟩ := record f hF hr hx hT hb hz (opposite hu) h₂
  refine ⟨(q,c,e),fun j d hj => ⟨turn (energies x (f j)) b,unit_turn ..,
    hc j _ (angle_bound d) hj,he j _ (by rw [abs_neg]; exact angle_bound d) ?_⟩⟩
  rw [←hj,reading,reading]
  simp only [Pi.neg_apply,neg_mul,sum_neg_distrib]

theorem path {x : Coeff n} {F : Finset ℂ} (hF : hasNet F)
    (hk : 4096+128*F.card ≤ n+2)
    (hr : ∀ v : Coeff n, rise variation x v ≤ rate n*mass v^2)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2) (hp : Orbit.prepared n x)
    {T : ℝ} (hT : late (n+2) ≤ T) :
    ∃ u : Fin (n+2) → ℝ → Inputs (n+2),
      (∀ i, Continuous (u i)) ∧
      (∀ i a, a ∈ Set.Icc (0:ℝ) 1 → u i a ∈ room (n+2)) ∧
      (∀ i j : Fin (n+2), i.val+1=j.val → u i 1=u j 0) ∧
      u (Fin.last (n+1)) 1= -u 0 0 ∧
      ∀ i t, t ∈ Set.Icc (0:ℝ) 1 → ∀ a b, band T a → band T b →
        Fit (paint x T (u i t)) (budget (n+2)) a →
        Fit (paint x T (-u i t)) (budget (n+2)) b →
        half (n+2) < |a-b| := by
  obtain ⟨f,_,S,hs,hc⟩ := Orbit.select x hp
  obtain ⟨g,hg⟩ := fields hc
  let R (p : Ticket (n+2) F) (j : Kept S) :=
    reads (value x (lagBin p.1) p.2.1 (f j.val)) (value x 0 p.2.2 (f j.val))
  obtain ⟨w,hw⟩ := avoid R (fun _ _ => reads_unique ..) (tickets hk hs)
  let u (i : Fin (n+2)) (t : ℝ) := write g (blend w i t)
  have h (i : Fin (n+2)) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :=
    hg (blend w i a) (blend_bound w i ha)
  refine ⟨u,fun i => (continuous_write g).comp (show Continuous (blend w i) from ?_),
    fun i a ha => (h i a ha).1,?_,?_,?_⟩
  · exact continuous_pi fun _ =>
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
  · intro i j hij
    unfold u
    congr 1
    funext k
    simp [blend,hij]
  · unfold u
    rw [←write_neg]
    congr 1
    funext j
    simp [blend,stage_last,stage_zero,angle_flip]
  intro i t ht a b ha hb h₁ h₂
  by_contra! he
  obtain ⟨p,hp⟩ := paired_reads f hF hr hx hT ha hb (h i t ht).1 h₁ h₂ he
  apply hw i p
  intro j hj
  exact hp _ _ (((h i t ht).2 j).trans (fixed_blend w i t j hj))

#print axioms path

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
