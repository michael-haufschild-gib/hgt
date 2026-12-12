import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Snapshot

/-! # Excluding close dates at opposite points of an entire path

The grid only resolves the difference of the two dates. Its
polynomial prefactor fits into the trit count even when the
number of controlled levels is a small power of the register. -/

open Matrix Finset Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
open Repulsion UniformResponse SpectralJets.MomentResponse.FiniteDates
open SpectralJets.MomentResponse.LinearSections
variable {n q : ℕ} {B : ℝ}
open Retimed PhaseMiranda MomentVolume
open Antipodes hiding room band
variable {T R : ℝ} {x : Coeff n} {hq : q ≤ n+2}
open SharpOccupation
variable {K s : ℕ} {a b : ℝ} {F : Finset ℂ}

def span (q : ℕ) : ℕ := 2^(q/2)
def delay (q : ℕ) := (span q:ℝ)/2
abbrev Bin (K q : ℕ) := Fin (Orbit.mesh K*span q+1)
def lag (p : Bin K q) := (p.val:ℝ)/Orbit.mesh K - delay q

private theorem grid (hp : 0 < K) (h : |a-b| ≤ delay q) :
    ∃ p : Bin K q, |b+lag p-a| ≤ 1/(40*(K:ℝ)^2) := by
  let m : ℝ := Orbit.mesh K
  have hm : 0 < m := by unfold m Orbit.mesh; positivity
  let z := a-b+delay q
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hz : 0 ≤ z := by unfold z;linarith only [h₁]
  have hl : z ≤ span q := by unfold z delay;unfold delay at h₂;linarith only [h₂]
  let y := m*z
  have hy := mul_nonneg hm.le hz
  have hh : y ≤ ((Orbit.mesh K*span q:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hl hm.le
  let r := ⌊y⌋₊
  have hr : r ≤ Orbit.mesh K*span q := by exact_mod_cast (Nat.floor_le hy).trans hh
  refine ⟨⟨r,Nat.lt_succ_of_le hr⟩,?_⟩
  change |b+((r:ℝ)/m-delay q)-a| ≤ _
  have hb : (r:ℝ)/m ≤ z := (div_le_iff₀' hm).mpr (Nat.floor_le hy)
  have he : z ≤ ((r:ℝ)+1)/m := (le_div_iff₀' hm).mpr (Nat.lt_floor_add_one y).le
  rw [add_div] at he
  have h' : m = 40*(K:ℝ)^2 := by simp only [m,Orbit.mesh,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  unfold z at hb he
  rw [←h',abs_of_nonpos (by linarith only [hb])]
  linarith only [he]

abbrev Pair (K q s : ℕ) (F : Finset ℂ) :=
  Bin K q × Report K s F × Report K s F

private theorem bin_bound (hk : 1 ≤ K) (ht : K ≤ q^32) :
    Fintype.card (Bin K q) ≤ 2^(7+(16+2*(q/256))*32+q/2) := by
  have hh : K^2 ≤ 2^((16+2*(q/256))*32) := by
    refine (Nat.pow_le_pow_left ht 2).trans ?_
    rw [←pow_mul,mul_comm 32 2,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (square_price q) _
  have hp : 0 < Orbit.mesh K*span q := by unfold Orbit.mesh span;positivity
  rw [Fintype.card_fin,pow_add,pow_add]
  have hx : Orbit.mesh K*span q+1 ≤ (128*K^2)*span q := by
    unfold Orbit.mesh at *
    rw [mul_assoc] at hp ⊢
    rw [mul_assoc]
    omega
  exact hx.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))

private theorem cardinal (h : 8192+128*F.card ≤ q) (hk : q ≤ K)
    (ht : K ≤ q^32) (hs : s ≤ allowance K q) :
    q*(3*Fintype.card (Pair K q s F)) < 3^Fintype.card (Kept (∅ : Finset (Fin q))) := by
  let a := 6+q/64+(1+q/32)
  have hn : (atMostQuarterCircuitNet K s).card ≤ 2^a := by
    have hh := (atMostQuarterCircuitNet_card_real_le K s).trans
      (net_size (by omega) hk hs)
    exact_mod_cast hh
  have hf : Fintype.card (Report K s F) ≤ 2^(F.card+a) := by
    simp only [Report,Fintype.card_prod,Fintype.card_coe,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le hn
  have h' := bin_bound (by omega : 1 ≤ K) ht
  rw [kept_size,card_empty,Nat.sub_zero]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) q)
  rw [Fintype.card_prod,Fintype.card_prod]
  apply lt_of_le_of_lt (Nat.mul_le_mul ((Nat.le_succ q).trans (binary_envelope q))
    (Nat.mul_le_mul (by norm_num : 3 ≤ (2:ℕ)^2) (Nat.mul_le_mul h' (Nat.mul_le_mul hf hf))))
  simp only [←pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by unfold a; omega)

def digitTest (x : Coeff n) (f : Fin q → Index n) (p : Pair (n+2) q s F)
    (j : Kept (∅ : Finset (Fin q))) :=
  reads (compareAt x p.2.1 (f j.val) (lag p.1)) (compareAt x p.2.2 (f j.val) 0)

def vector (w : Code (∅ : Finset (Fin q))) (i : Fin q) (t : ℝ) : Inputs q :=
  fun j => blend w i t ⟨j,notMem_empty _⟩

private theorem vector_bound (w : Code (∅ : Finset (Fin q))) (i : Fin q)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : vector w i t ∈ box q 2 :=
  fun _ => blend_bound w i ht _

theorem opposite_path {r : ℕ} (hF : hasNet F) (hx : mass x ≤ ((n+2:ℕ):ℝ)^2)
    (hr : 80 ≤ R) (ht : 0 < T) (hT : 2^(n+2) ≤ T*R)
    (h : 8192+128*F.card ≤ r+1) (hk : r+1 ≤ n+2) (hK : n+2 ≤ (r+1)^32)
    (hs : s ≤ allowance (n+2) (r+1)) (hc : target (r+1) x R) :
    ∃ u : Fin (r+1) → ℝ → Inputs (n+2),
      (∀ i, Continuous (u i)) ∧
      (∀ i a, a ∈ Set.Icc (0:ℝ) 1 → u i a ∈ box (n+2) R) ∧
      (∀ i j : Fin (r+1), i.val+1=j.val → u i 1=u j 0) ∧
      u (Fin.last r) 1= -u 0 0 ∧
      ∀ i t, t ∈ Set.Icc (0:ℝ) 1 → ∀ a b, Antipodes.band T a → Antipodes.band T b →
        Fit (paint x T (u i t)) s a → Fit (paint x T (-u i t)) s b →
        delay (r+1) < |a-b| := by
  obtain ⟨f,g,hg,ho,hw⟩ := hc
  let P := digitTest (s:=s) (F:=F) x f
  obtain ⟨w,havoid⟩ := avoid P (fun _ _ => reads_unique ..) (cardinal h hk hK hs)
  let u (i : Fin (r+1)) (t : ℝ) := g (vector w i t)
  refine ⟨u,fun i => hg.comp (show Continuous (vector w i) from ?_),
    fun i a ha => (hw _ (vector_bound w i ha)).1,?_,?_,?_⟩
  · exact continuous_pi fun _ =>
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
  · intro i j hij
    unfold u
    congr 1
    funext k
    simp [vector,blend,hij]
  · unfold u
    rw [←ho]
    congr 1
    funext j
    simp [vector,blend,stage_last,stage_zero,angle_flip]
  intro i t ht' a b ha hb h₁ h₂
  by_contra! he
  obtain ⟨p,hp⟩ := grid (by omega : 0 < n+2) he
  let v := vector w i t
  have hv : v ∈ box (r+1) 2 := vector_bound w i ht'
  have hv' : -v ∈ box (r+1) 2 := fun j => by rw [Pi.neg_apply,abs_neg];exact hv j
  have hbnd (z : ℝ) (hz : Antipodes.band T z) : |z| ≤ 2*T := by
    rw [abs_of_pos ((half_pos ht).trans_le (band_bounds hz).1)]
    exact (band_bounds hz).2
  have hf : Fit (paint x T (g (-v))) s b := by rw [ho];exact h₂
  obtain ⟨c,hc'⟩ := snapshot hF hx hr ht ha hp h₁ hv ((hw v hv).2 T hT a (hbnd _ ha))
  have hz : |b+0-b| ≤ 1/(40*((n+2:ℕ):ℝ)^2) := by rw [add_zero,sub_self,abs_zero]; positivity
  obtain ⟨d,hd⟩ := snapshot hF hx hr ht hb hz hf hv' ((hw (-v) hv').2 T hT b (hbnd _ hb))
  apply havoid i (p,c,d)
  intro j hj
  have hj' : v j.val=angle (stage w i.val j) := fixed_blend w i t j hj
  refine ⟨turn (energies x (f j.val)) b,unit_turn ..,?_,?_⟩
  · rw [←hj']; exact hc' j.val
  rw [←hj']; exact hd j.val

#print axioms opposite_path

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
