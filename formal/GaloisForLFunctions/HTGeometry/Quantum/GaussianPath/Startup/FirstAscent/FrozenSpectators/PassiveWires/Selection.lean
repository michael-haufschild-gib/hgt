import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.PassiveWires.GoodSites
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.SpinPackets.MaskedGenerator

/-! # Selecting the passive subsystem below one gate per two wires -/

open Finset MeasureTheory Filter Real
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
open SpinPackets Dephasing.GappedSpin.CentralCut
noncomputable section

/-- At a time t, a fixed fraction of unused wires supplies a full turn
with total incident coefficient energy of order 1/t. -/
theorem passive_selection {ρ : ℝ} (hρ : 2*ρ<1) :
    ∃ A>0, ∃ M>0, ∃ B>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let u := pathPauliDisorderShell ω n
      ∀ (D : Finset (Fin (n+2))) (t : ℝ), (D.card:ℝ)≤2*ρ*K → A≤K*t → t≤1 →
        ∃ F : Finset (Fin (n+2)), D⊆Fᶜ ∧
          π<t*∑ i∈F, |u (.inl (i,2))| ∧ t*‖incidentShell u F‖^2≤B ∧
          ∀ i∈F, ∀ l∈pathIncidentLabels i, |u l|≤M := by
  classical
  let η := (1-2*ρ)/2
  have hη : 0<η := half_pos (sub_pos.mpr hρ)
  obtain ⟨a,ha,M,hM,hh⟩ := gaussian_good_sites hη
  let L := 2*π/a+1
  have hL : 0<L := by dsimp only [L]; positivity
  refine ⟨L/η,div_pos hL hη,M,hM,21*M^2*L,by positivity,?_⟩
  filter_upwards [hh] with ω hω
  filter_upwards [hω] with n hn
  intro K u D t hD ht h₁
  have hK : 0<K := by dsimp only [K]; positivity
  have ht' := pos_of_mul_pos_right ((div_pos hL hη).trans_le ht) hK.le
  obtain ⟨G,hG,hgood⟩ := hn
  let R := G \ D
  have hc : (G.card:ℝ)+(Gᶜ.card:ℝ)=K := by
    exact_mod_cast (show G.card+Gᶜ.card=n+2 by rw [card_compl]; have := G.card_le_univ; simp at this; omega)
  have hI : ((G∩D).card:ℝ)≤D.card := Nat.cast_le.mpr (card_le_card inter_subset_right)
  have hdec : (R.card:ℝ)+((G∩D).card:ℝ)=(G.card:ℝ) := by exact_mod_cast card_sdiff_add_card_inter G D
  have hR : η*K≤(R.card:ℝ) := by
    dsimp only [η] at hG ⊢
    linarith only [hG,hD,hI,hdec,hc]
  let m := ⌈(2*π/a)/t⌉₊
  have hlo : 2*π/a≤(m:ℝ)*t := (div_le_iff₀ ht').mp (Nat.le_ceil _)
  have hhi := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0≤(2*π/a)/t)).le ht'.le
  rw [add_mul,div_mul_cancel₀ _ ht'.ne',one_mul] at hhi
  have hm : (m:ℝ)*t≤L := by dsimp only [L]; linarith only [hhi,h₁]
  have hcap : L≤(R.card:ℝ)*t := by
    have h := (div_le_iff₀ hη).mp ht
    nlinarith only [h,mul_le_mul_of_nonneg_right hR ht'.le]
  obtain ⟨F,hF,hmF⟩ := exists_subset_card_eq (s:=R) (Nat.cast_le.mp
    ((mul_le_mul_iff_left₀ ht').mp (hm.trans hcap)) : m≤R.card)
  have hinc (i) (hi : i∈F) := hgood i (mem_sdiff.mp (hF hi)).1
  have hprice : ‖incidentShell u F‖^2≤21*(F.card:ℝ)*M^2 := by
    let E := F.biUnion pathIncidentLabels
    rw [EuclideanSpace.real_norm_sq_eq,←sum_subset (subset_univ E) (fun l _ hl => by
      rw [show incidentShell u F l=0 from restricted_zero u hl,zero_pow (by decide : 2≠0)])]
    have hsq (l) (hl : l∈E) : (incidentShell u F l)^2≤M^2 := by
      obtain ⟨i,hi,hil⟩ := mem_biUnion.mp hl
      rw [show incidentShell u F l=u l from restricted_eq u hl,←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hinc i hi).2 l hil) 2
    apply (sum_le_sum hsq).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pathIncident_union_card F) (sq_nonneg M)
  refine ⟨F,fun i hi => mem_compl.mpr (fun hin => (mem_sdiff.mp (hF hin)).2 hi),?_,?_,
    fun i hi => (hinc i hi).2⟩
  · have hmass := sum_le_sum (s:=F) (fun i hi => (hinc i hi).1)
    rw [sum_const,nsmul_eq_mul,hmF] at hmass
    have h := (div_le_iff₀ ha).mp hlo
    nlinarith only [pi_pos,h,mul_le_mul_of_nonneg_left hmass ht'.le]
  · rw [hmF] at hprice
    have h := mul_le_mul_of_nonneg_left hprice ht'.le
    nlinarith only [h,mul_le_mul_of_nonneg_left hm (by positivity : 0≤21*M^2)]

#print axioms passive_selection
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
