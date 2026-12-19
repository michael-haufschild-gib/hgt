import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.FreeStall.WindowStall
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.TwoSidedCone.LayerCeilings

/-!
# At the free point a fit of spread four is no better than one of spread three

Let G be sites at pairwise distance ≥ 16 with w+6 ≤ n+1, and let the chain be
the free point H = -∑_{w ∈ G} P_w, P_w = ∑_{j ≤ 5} σ¹_{w+j} σ⁰_{w+j+1}: disjoint
free-fermion paths of six bonds, all other couplings zero. Then U_t = e^{-itH}
moves an observable of the window at w by P_w alone, and

* (ceiling) if K t³ ≤ 1/15876000, K = n+2, the Strang product of the pair and
  cross layers is a unitary of spread 3 within 1/5 of U_t;
* (floor) if t ≤ 10⁻⁵ and 400π² ≤ #G · t³, no unitary of spread 4 is within
  2/5 of U_t up to a phase.

In each window the one-window stall gives one of f_0, f_1, g_5, g_6 moved by
t³/120 under conjugation by V instead of U_t; moves of reflections on the
disjoint thickened windows add up (reflection fold), so
(1 - ρ²/2) · #G · t³/120 ≤ 3π². With #G ≍ K both spreads end at t ≍ K^(-1/3).
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.FreeStall
open NonFolding UntouchedSites LocalPatches SpanningDensity.BondTransfer TwoSidedCone
  RepeatedGates.PhysicalBlocks.CollectiveSignals
open private transported_probe from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.CorrectedReporter
open private phase_smul_unitary from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.SqrtTwoRotation
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
local instance instCStarRegFreePoint (N : ℕ) : CStarAlgebra (Reg N) where
variable {n : ℕ}

/-- The free point: paths of six bonds σ¹σ⁰ starting at the sites of G, with
coupling -1, all other couplings zero. -/
def freeShell (G : Finset (Fin (n+2))) : PathShell n := -∑ w ∈ G, refShell w 5

/-- The seven sites of the window starting at w. -/
def windowSites (w : Fin (n+2)) : Finset (Fin (n+2)) := (range 7).image (shift w)

theorem mem_windowSites {w v : Fin (n+2)} (hw : w.val+6 ≤ n+1) (hv : v ∈ windowSites w) :
    w.val ≤ v.val ∧ v.val ≤ w.val+6 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  rw [mem_range] at hi
  rw [shift_val (by omega)]
  omega

/-- The chain of the window acts on the window. -/
theorem pathChain_supported (w : Fin (n+2)) :
    IsSiteSupported (windowSites w) (pathChain (shift w) 5) :=
  isSiteSupported_of_commute fun v hv a => by
    have h : ∀ i, i < 7 → shift w i ≠ v := fun i hi e =>
      hv (mem_image.mpr ⟨i,mem_range.mpr hi,e⟩)
    refine Commute.sum_left _ _ _ fun j hj => ?_
    have hj' := mem_range.mp hj
    exact (spin_comm (h j (by omega)) 1 a).mul_left (spin_comm (h (j+1) (by omega)) 0 a)

private theorem conj_supported {S : Finset (Fin (n+2))} {W o : Reg (n+2)}
    (hW : IsSiteSupported S W) (ho : IsSiteSupported S o) : IsSiteSupported S (star W*o*W) :=
  isSiteSupported_of_commute fun _ hv a =>
    ((commute_spin_of_not_mem hW.conjTranspose hv a).mul_left
      (commute_spin_of_not_mem ho hv a)).mul_left (commute_spin_of_not_mem hW hv a)

section Window
variable {w : Fin (n+2)} (hw : w.val+6 ≤ n+1)
include hw

theorem pathChain_selfAdjoint : IsSelfAdjoint (pathChain (shift w) 5) := by
  rw [← pathHamiltonian_refShell w (by omega)]
  exact isSelfAdjoint_pathHamiltonian _

/-- The window generator is the chain of the window. -/
theorem hopGen_window : hopGen 6 (frontier (shift w))=(-Complex.I) • pathChain (shift w) 5 :=
  hopGen_frontier (R := 5) (shift_injOn (by omega))

/-- The window evolution keeps an observable of the window in the window. -/
theorem transported_window_supported {o : Reg (n+2)} (ho : IsSiteSupported (windowSites w) o)
    (t : ℝ) : IsSiteSupported (windowSites w) (transported (hopGen 6 (frontier (shift w))) t o) := by
  rw [hopGen_window hw,transported_probe _ _ (pathChain_selfAdjoint hw)]
  exact conj_supported (isSiteSupported_unitaryEvolution (pathChain_supported w) t) ho

/-- The four frame vectors used by the stall are Hermitian reflections of the window. -/
theorem frame_props {o : Reg (n+2)}
    (ho : o=frontier (shift w) 0 ∨ o=frontier (shift w) 1 ∨ o=partner (shift w) 5 ∨
      o=partner (shift w) 6) :
    o.IsHermitian ∧ o*o=1 ∧ IsSiteSupported (windowSites w) o ∧ ‖o‖ ≤ 1 := by
  have hx : ∀ i j, i ≤ 5+1 → j ≤ 5+1 → shift w i=shift w j → i=j := shift_injOn (by omega)
  have hF : ∀ j, j ≤ 6 → (range (j+1)).image (shift w) ⊆ windowSites w := fun j hj =>
    image_subset_image (range_subset_range.mpr (by omega))
  have hP : ∀ k, (Icc k 6).image (shift w) ⊆ windowSites w := fun k =>
    image_subset_image fun i hi => mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
  rcases ho with rfl | rfl | rfl | rfl
  · exact ⟨frontier_isHermitian hx (by norm_num),(frontier_isMajorana hx).sq 0 (by norm_num),
      IsSiteSupported.mono (hF 0 (by norm_num)) (frontier_supported 0),(norm_frontier _ 0).le⟩
  · exact ⟨frontier_isHermitian hx (by norm_num),(frontier_isMajorana hx).sq 1 (by norm_num),
      IsSiteSupported.mono (hF 1 (by norm_num)) (frontier_supported 1),(norm_frontier _ 1).le⟩
  · exact ⟨partner_isHermitian' hx (by norm_num),partner_sq' hx (by norm_num),
      IsSiteSupported.mono (hP 5) (partner_supported hx (by norm_num)),norm_partner_le _ 5⟩
  · exact ⟨partner_isHermitian' hx (by norm_num),partner_sq' hx (by norm_num),
      IsSiteSupported.mono (hP 6) (partner_supported hx (by norm_num)),norm_partner_le _ 6⟩

end Window

section FreePoint
variable {G : Finset (Fin (n+2))} (hend : ∀ w ∈ G, w.val+6 ≤ n+1)
  (hsep : ∀ w ∈ G, ∀ w' ∈ G, w ≠ w' → w.val+16 ≤ w'.val ∨ w'.val+16 ≤ w.val)
include hend hsep

omit hsep in
/-- The free chain is the sum of the window chains, with the sign reversed. -/
theorem pathHamiltonian_neg_freeShell :
    pathHamiltonian (-freeShell G)=∑ w ∈ G, pathChain (shift w) 5 := by
  rw [freeShell,neg_neg]
  change pathHamiltonianLM n (∑ w ∈ G, refShell w 5)=_
  rw [map_sum]
  exact sum_congr rfl fun w hw => pathHamiltonian_refShell w (by have := hend w hw; omega)

/-- **The free evolution of a window observable** is the window evolution. -/
theorem free_conj {w : Fin (n+2)} (hw : w ∈ G) {o : Reg (n+2)}
    (ho : IsSiteSupported (windowSites w) o) (t : ℝ) :
    unitaryEvolution (pathHamiltonian (freeShell G)) t*o*
        star (unitaryEvolution (pathHamiltonian (freeShell G)) t)=
      transported (hopGen 6 (frontier (shift w))) t o := by
  obtain ⟨U,hU⟩ : ∃ U : Reg (n+2), U=unitaryEvolution (pathHamiltonian (freeShell G)) t :=
    ⟨_,rfl⟩
  rw [← hU]
  have hneg : unitaryEvolution (pathHamiltonian (-freeShell G)) t=star U := by
    rw [hU,show pathHamiltonian (-freeShell G)= -pathHamiltonian (freeShell G) from
      (pathHamiltonianLM n).map_neg _,
      ←EigenlineSignals.adjoint_evolution ⟨pathHamiltonian (freeShell G),
        isSelfAdjoint_pathHamiltonian _⟩ t]
    simp only [unitaryEvolution,smul_neg,neg_smul,neg_neg]
  obtain ⟨Rest,hRest⟩ : ∃ Rest : Reg (n+2), Rest=∑ w' ∈ G.erase w, pathChain (shift w') 5 :=
    ⟨_,rfl⟩
  have hsplit : pathHamiltonian (-freeShell G)=Rest+pathChain (shift w) 5 := by
    rw [pathHamiltonian_neg_freeShell hend,hRest,sum_erase_add G _ hw]
  have hRsupp : IsSiteSupported (windowSites w)ᶜ Rest := by
    rw [hRest]
    refine Finset.sum_induction _ (IsSiteSupported (windowSites w)ᶜ) (fun _ _ h₁ h₂ => h₁.add h₂)
      (IsSiteSupported.zero _) fun w' hw' => ?_
    obtain ⟨hne,hw'G⟩ := mem_erase.mp hw'
    refine IsSiteSupported.mono (fun v hv => mem_compl.mpr fun hv' => ?_)
      (pathChain_supported w')
    have h1 := mem_windowSites (hend w' hw'G) hv
    have h2 := mem_windowSites (hend w hw) hv'
    have h3 := hsep w' hw'G w hw hne
    omega
  have hPsa := pathChain_selfAdjoint (hend w hw)
  have hRsa : IsSelfAdjoint Rest := by
    rw [hRest]
    exact isSelfAdjoint_sum _ fun w' hw' =>
      pathChain_selfAdjoint (hend w' (mem_erase.mp hw').2)
  obtain ⟨UR,hUR⟩ : ∃ UR : Reg (n+2), UR=unitaryEvolution Rest t := ⟨_,rfl⟩
  obtain ⟨UP,hUP⟩ : ∃ UP : Reg (n+2), UP=unitaryEvolution (pathChain (shift w) 5) t := ⟨_,rfl⟩
  have hfac : star U=UR*UP := by
    rw [← hneg,hsplit,hUR,hUP]
    exact unitaryEvolution_add_of_isSiteSupported_disjoint disjoint_compl_left hRsupp
      (pathChain_supported w) t
  have hURu : UR ∈ unitary (Reg (n+2)) := by
    rw [hUR]
    exact unitaryEvolution_mem_unitary hRsa t
  have hURo : Commute UR o := by
    rw [hUR]
    exact commute_of_isSiteSupported_disjoint disjoint_compl_left
      (isSiteSupported_unitaryEvolution hRsupp t) ho
  have hUU : U=star (star U) := (star_star U).symm
  rw [hopGen_window (hend w hw),transported_probe _ _ hPsa,← hUP]
  calc U*o*star U=star (star U)*o*star U := by rw [← hUU]
    _ = star UP*star UR*o*(UR*UP) := by rw [hfac,star_mul]
    _ = star UP*(star UR*(o*UR))*UP := by simp only [mul_assoc]
    _ = star UP*(star UR*(UR*o))*UP := by rw [hURo.eq]
    _ = star UP*(star UR*UR*o)*UP := by simp only [mul_assoc]
    _ = star UP*o*UP := by rw [Unitary.star_mul_self_of_mem hURu,one_mul]

/-- **The free stall count.** If a unitary V of spread 4 has
‖U_t - zV‖ ≤ ρ ≤ 2/5 at a date 0 ≤ t ≤ 10⁻⁵, then (1 - ρ²/2) · #G · t³/120 ≤ 3π². -/
theorem free_stall_count {t ρ : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1/100000) (hρ : ρ ≤ 2/5)
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread 4 V) {z : ℂ}
    (hz : ‖z‖=1) (hfit : ‖unitaryEvolution (pathHamiltonian (freeShell G)) t-z • V‖ ≤ ρ) :
    (1-ρ^2/2)*((G.card:ℝ)*(t^3/120)) ≤ 3*π^2 := by
  classical
  obtain ⟨U,hU⟩ : ∃ U : Reg (n+2), U=unitaryEvolution (pathHamiltonian (freeShell G)) t :=
    ⟨_,rfl⟩
  rw [← hU] at hfit
  have hUu : U ∈ unitary (Reg (n+2)) := by
    rw [hU]
    exact unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) t
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hfit
  have hδ : 0 ≤ 1-ρ^2/2 := by nlinarith only [hρ,hρ0]
  have hVV : star V*V=1 := Unitary.star_mul_self_of_mem hV
  have hVV' : V*star V=1 := Unitary.mul_star_self_of_mem hV
  have hUU : star U*U=1 := Unitary.star_mul_self_of_mem hUu
  have hUU' : U*star U=1 := Unitary.mul_star_self_of_mem hUu
  have hzz : z*star z=1 := by
    rw [Complex.star_def,Complex.mul_conj',hz]
    norm_num
  have hzz' : star z*z=1 := (mul_comm _ _).trans hzz
  have hzs : ‖star z‖=1 := by rw [norm_star,hz]
  have hUn : ‖star U‖=1 := by
    rw [norm_star]
    exact CStarRing.norm_of_mem_unitary hUu
  have hVn : ‖star V‖=1 := by
    rw [norm_star]
    exact CStarRing.norm_of_mem_unitary hV
  have hWn : ‖z • V‖=1 := CStarRing.norm_of_mem_unitary (phase_smul_unitary hV hz)
  -- the two conjugations of an observable of norm ≤ 1 are 2ρ apart
  have hmoveU : ∀ o : Reg (n+2), ‖o‖ ≤ 1 → ‖U*o*star U-V*o*star V‖ ≤ 2*ρ := fun o hon => by
    have e2 : (z • V)*o*star (z • V)=V*o*star V := by
      rw [star_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hzz,one_smul]
    have e : U*o*star U-V*o*star V=(U-z • V)*o*star U+(z • V)*o*star (U-z • V) := by
      rw [←e2,star_sub]
      noncomm_ring
    have h1 : ‖(U-z • V)*o*star U‖ ≤ ρ := by
      have h := (norm_mul_le ((U-z • V)*o) (star U)).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      rw [hUn,mul_one] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hon (norm_nonneg _)).trans (by
        rw [mul_one]; exact hfit))
    have h2 : ‖(z • V)*o*star (U-z • V)‖ ≤ ρ := by
      have h := (norm_mul_le ((z • V)*o) (star (U-z • V))).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      rw [hWn,one_mul,norm_star] at h
      exact h.trans ((mul_le_mul_of_nonneg_right hon (norm_nonneg _)).trans (by
        rw [one_mul]; exact hfit))
    rw [e]
    exact (norm_add_le _ _).trans (by linarith only [h1,h2])
  -- in each window one frame vector moves by t³/120
  have hpick : ∀ j : {w : Fin (n+2) // w ∈ G}, ∃ o : Reg (n+2),
      (o=frontier (shift j.val) 0 ∨ o=frontier (shift j.val) 1 ∨ o=partner (shift j.val) 5 ∨
        o=partner (shift j.val) 6) ∧ t^3/120 ≤ ‖U*o*star U-V*o*star V‖ := fun j => by
    have hw := hend j.val j.2
    have hmv : ∀ o : Reg (n+2), IsSiteSupported (windowSites j.val) o →
        ‖V*o*star V-transported (hopGen 6 (frontier (shift j.val))) t o‖=
          ‖U*o*star U-V*o*star V‖ := fun o ho => by
      rw [← free_conj hend hsep j.2 ho t,← hU,norm_sub_rev]
    have hs0 := (frame_props hw (o := frontier (shift j.val) 0) (Or.inl rfl)).2.2.1
    have hs1 := (frame_props hw (o := frontier (shift j.val) 1) (Or.inr (Or.inl rfl))).2.2.1
    have hs5 := (frame_props hw (o := partner (shift j.val) 5)
      (Or.inr (Or.inr (Or.inl rfl)))).2.2.1
    have hs6 := (frame_props hw (o := partner (shift j.val) 6)
      (Or.inr (Or.inr (Or.inr rfl)))).2.2.1
    have hst := window_stall hw hV hspread ht0 ht
      (μ := max (max ‖U*frontier (shift j.val) 0*star U-V*frontier (shift j.val) 0*star V‖
          ‖U*frontier (shift j.val) 1*star U-V*frontier (shift j.val) 1*star V‖)
        (max ‖U*partner (shift j.val) 5*star U-V*partner (shift j.val) 5*star V‖
          ‖U*partner (shift j.val) 6*star U-V*partner (shift j.val) 6*star V‖))
      (by rw [hmv _ hs0]; exact (le_max_left _ _).trans (le_max_left _ _))
      (by rw [hmv _ hs1]; exact (le_max_right _ _).trans (le_max_left _ _))
      (by rw [hmv _ hs5]; exact (le_max_left _ _).trans (le_max_right _ _))
      (by rw [hmv _ hs6]; exact (le_max_right _ _).trans (le_max_right _ _))
    rcases le_max_iff.mp hst with h | h <;> rcases le_max_iff.mp h with h' | h'
    · exact ⟨_,Or.inl rfl,h'⟩
    · exact ⟨_,Or.inr (Or.inl rfl),h'⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),h'⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),h'⟩
  choose obs hobs using hpick
  have hprop := fun j : {w : Fin (n+2) // w ∈ G} => frame_props (hend j.val j.2) (hobs j).1
  -- the windows thickened by 4 are disjoint
  obtain ⟨S,hSd⟩ : ∃ S : {w : Fin (n+2) // w ∈ G} → Finset (Fin (n+2)),
      S=fun j => univ.filter fun v : Fin (n+2) => j.val.val ≤ v.val+4 ∧ v.val ≤ j.val.val+10 :=
    ⟨_,rfl⟩
  have hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j) := fun i j hij => by
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have h := hsep i.val i.2 j.val j.2 hne
    refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    rw [hSd] at hv hv'
    simp only [mem_filter,mem_univ,true_and] at hv hv'
    omega
  have hWS : ∀ j, windowSites j.val ⊆ S j := fun j v hv => by
    have h := mem_windowSites (hend j.val j.2) hv
    rw [hSd]
    simp only [mem_filter,mem_univ,true_and]
    omega
  have hc : ∀ j, (V*obs j*star V).IsHermitian := fun j =>
    Matrix.isHermitian_mul_mul_conjTranspose V (hprop j).1
  have hc2 : ∀ j, V*obs j*star V*(V*obs j*star V)=1 := fun j => by
    calc V*obs j*star V*(V*obs j*star V)=V*obs j*(star V*V)*obs j*star V := by
          simp only [mul_assoc]
      _ = 1 := by rw [hVV,mul_one,mul_assoc V (obs j),(hprop j).2.1,mul_one,hVV']
  have hc' : ∀ j, (U*obs j*star U).IsHermitian := fun j =>
    Matrix.isHermitian_mul_mul_conjTranspose U (hprop j).1
  have hc2' : ∀ j, U*obs j*star U*(U*obs j*star U)=1 := fun j => by
    calc U*obs j*star U*(U*obs j*star U)=U*obs j*(star U*U)*obs j*star U := by
          simp only [mul_assoc]
      _ = 1 := by rw [hUU,mul_one,mul_assoc U (obs j),(hprop j).2.1,mul_one,hUU']
  have hcS : ∀ j, IsSiteSupported (S j) (V*obs j*star V) := fun j =>
    IsSiteSupported.mono (fun v hv => by
      obtain ⟨u,hu,h1,h2⟩ := mem_thicken.mp hv
      have h := mem_windowSites (hend j.val j.2) hu
      rw [hSd]
      simp only [mem_filter,mem_univ,true_and]
      omega) (hspread _ _ (hprop j).2.2.1)
  have hcS' : ∀ j, IsSiteSupported (S j) (U*obs j*star U) := fun j => by
    rw [hU,free_conj hend hsep j.2 (hprop j).2.2.1 t]
    exact IsSiteSupported.mono (hWS j)
      (transported_window_supported (hend j.val j.2) (hprop j).2.2.1 t)
  have hd : ∀ j, ‖U*obs j*star U-V*obs j*star V‖ ≤ 1 := fun j =>
    (hmoveU _ (hprop j).2.2.2).trans (by linarith only [hρ])
  -- the reflection fold with exact sums
  obtain ⟨B,hB⟩ : ∃ B : Reg (n+2), B=∑ j, obs j := ⟨_,rfl⟩
  have hBh : B.IsHermitian := by
    rw [hB]
    exact Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ => h₁.add h₂)
      Matrix.isHermitian_zero fun j _ => (hprop j).1
  have hXsa : IsSelfAdjoint (V*B*star V) :=
    (Matrix.isHermitian_iff_isSelfAdjoint.mp hBh).conjugate V
  have hP : star z • (U*star V) ∈ unitary (Reg (n+2)) :=
    phase_smul_unitary (mul_mem hUu (Unitary.star_mem hV)) hzs
  have hconj : star z • (U*star V)*(V*B*star V)*star (star z • (U*star V))=U*B*star U := by
    rw [star_smul,star_star,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hzz',
      one_smul,star_mul,star_star]
    calc U*star V*(V*B*star V)*(V*star U)=U*(star V*V)*B*(star V*V)*star U := by
          simp only [mul_assoc]
      _ = U*B*star U := by rw [hVV,mul_one,mul_one]
  have hdist : ‖1-star z • (U*star V)‖^2 ≤ 2*(1-(1-ρ^2/2)) := by
    have e : 1-star z • (U*star V)= -((star z • (U-z • V))*star V) := by
      rw [smul_sub,smul_smul,hzz',one_smul,sub_mul,Matrix.smul_mul,hVV']
      abel
    have hn : ‖(star z • (U-z • V))*star V‖ ≤ ρ := by
      have h := norm_mul_le (star z • (U-z • V)) (star V)
      rw [norm_smul,hzs,one_mul,hVn,mul_one] at h
      exact h.trans hfit
    rw [e,norm_neg]
    have h := pow_le_pow_left₀ (norm_nonneg _) hn 2
    linarith only [h]
  have hX : ‖V*B*star V-∑ j, V*obs j*star V‖ ≤ 0 := by
    rw [hB,Matrix.mul_sum,Matrix.sum_mul,sub_self,norm_zero]
  have hX' : ‖star z • (U*star V)*(V*B*star V)*star (star z • (U*star V))-
      ∑ j, U*obs j*star U‖ ≤ 0 := by
    rw [hconj,hB,Matrix.mul_sum,Matrix.sum_mul,sub_self,norm_zero]
  have hfold := reflection_fold_bound S hdisj (fun j => V*obs j*star V) (fun j => U*obs j*star U)
    hc hc2 hc' hc2' hcS hcS' hd univ ⟨V*B*star V,hXsa⟩ hP hX hX' hδ hdist (by norm_num)
  have hcard : Fintype.card {w : Fin (n+2) // w ∈ G}=G.card := Fintype.card_coe G
  have hsum : (G.card:ℝ)*(t^3/120) ≤ ∑ j, ‖U*obs j*star U-V*obs j*star V‖ := by
    calc (G.card:ℝ)*(t^3/120)=∑ _j : {w : Fin (n+2) // w ∈ G}, t^3/120 := by
          rw [sum_const,nsmul_eq_mul,card_univ,hcard]
      _ ≤ _ := sum_le_sum fun j _ => (hobs j).2
  exact (mul_le_mul_of_nonneg_left hsum hδ).trans hfold

omit hend in
/-- At the free point every coupling is 0 or -1: the windows do not overlap. -/
theorem abs_freeShell_le (l : PathLabel n) : |freeShell G l| ≤ 1 := by
  have hfe : freeShell G l= -∑ w ∈ G, refShell w 5 l := by simp [freeShell]
  rw [hfe,abs_neg]
  rcases l with x | ⟨e,ab⟩
  · simp only [refShell_inl,sum_const_zero,abs_zero]
    norm_num
  · simp only [refShell_inr]
    rw [sum_boole]
    have hcard : (G.filter fun w => ab=(1,0) ∧ w.val ≤ e.val ∧ e.val ≤ w.val+5).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb => by
        by_contra hab
        simp only [mem_filter] at ha hb
        have := hsep a ha.1 b hb.1 hab
        omega
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hcard

omit hend in
/-- The cubic mass of the free point is extensive. -/
theorem free_cubic_mass : ∑ l, |freeShell G l|^3 ≤ 12*((n:ℝ)+2) := by
  have hc : Fintype.card (PathLabel n)=(n+2)*3+(n+1)*(3*3) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  calc ∑ l, |freeShell G l|^3 ≤ ∑ _l : PathLabel n, (1:ℝ) :=
        sum_le_sum fun l _ => pow_le_one₀ (abs_nonneg _) (abs_freeShell_le hsep l)
    _ = (Fintype.card (PathLabel n):ℝ) := by rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
    _ ≤ 12*((n:ℝ)+2) := by
      rw [hc]
      push_cast
      linarith

omit hend in
/-- **Ceiling.** While K t³ ≤ 1/15876000 the Strang product of the pair and
cross layers, a unitary of spread 3, is within 1/5 of the free evolution. -/
theorem free_strang_ceiling {t : ℝ} (ht0 : 0 ≤ t) (hc : ((n:ℝ)+2)*t^3 ≤ 1/15876000) :
    ∃ V : Reg (n+2), V ∈ unitary (Reg (n+2)) ∧ HasSpread 3 V ∧
      ‖unitaryEvolution (pathHamiltonian (freeShell G)) t-V‖ ≤ 1/5 :=
  ⟨_,mul_mem (mul_mem (unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) (t/2))
      (unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) t))
      (unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) (t/2)),
    (((pairTerms_spread _ (t/2)).mul (crossTerms_spread _ t)).mul
      (pairTerms_spread _ (t/2))).mono' le_rfl,
    fit_strang _ ht0 (by norm_num : (0:ℝ) ≤ 12) (free_cubic_mass hsep) hc (by norm_num)⟩

/-- **Floor.** Once 400π² ≤ #G · t³ (t ≤ 10⁻⁵), no unitary of spread 4 is
within 2/5 of the free evolution up to a phase. -/
theorem free_spread_four_floor {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1/100000)
    (hC : 400*π^2 ≤ (G.card:ℝ)*t^3) {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2)))
    (hspread : HasSpread 4 V) {z : ℂ} (hz : ‖z‖=1) :
    2/5 < ‖unitaryEvolution (pathHamiltonian (freeShell G)) t-z • V‖ := by
  by_contra hcon
  push Not at hcon
  have h := free_stall_count hend hsep ht0 ht le_rfl hV hspread hz hcon
  have hpi : 0 < π^2 := by positivity
  nlinarith only [h,hC,hpi]

end FreePoint

/-- Windows every 16 sites. -/
def freeWindows (n : ℕ) : Finset (Fin (n+2)) :=
  univ.filter fun w : Fin (n+2) => w.val % 16=0 ∧ w.val+6 ≤ n+1

theorem freeWindows_end : ∀ w ∈ freeWindows n, w.val+6 ≤ n+1 := fun _ hw =>
  (mem_filter.mp hw).2.2

theorem freeWindows_sep : ∀ w ∈ freeWindows n, ∀ w' ∈ freeWindows n, w ≠ w' →
    w.val+16 ≤ w'.val ∨ w'.val+16 ≤ w.val := fun w hw w' hw' hne => by
  have h1 := (mem_filter.mp hw).2
  have h2 := (mem_filter.mp hw').2
  have h3 : w.val ≠ w'.val := fun h => hne (Fin.ext h)
  omega

/-- There are about K/16 windows. -/
theorem freeWindows_card : n+2 ≤ 16*(freeWindows n).card+31 := by
  have h := Finset.card_le_card_of_injOn (fun i => shift (0:Fin (n+2)) (16*i))
    (s := range ((n+2)/16-1)) (t := freeWindows n)
    (fun i hi => by
      have hi' := mem_range.mp hi
      have hv : (shift (0:Fin (n+2)) (16*i)).val=16*i := by
        rw [shift_val (s := 0) (j := 16*i) (by simp; omega)]
        simp
      show shift (0:Fin (n+2)) (16*i) ∈ freeWindows n
      simp only [freeWindows,mem_filter,mem_univ,true_and,hv]
      omega)
    (fun i hi j hj hij => by
      have hi' := mem_range.mp (Finset.mem_coe.mp hi)
      have hj' := mem_range.mp (Finset.mem_coe.mp hj)
      have h : (shift (0:Fin (n+2)) (16*i)).val=(shift (0:Fin (n+2)) (16*j)).val :=
        congrArg Fin.val hij
      rw [shift_val (s := 0) (j := 16*i) (by simp; omega),
        shift_val (s := 0) (j := 16*j) (by simp; omega)] at h
      simp only [Fin.val_zero,zero_add] at h
      omega)
  rw [card_range] at h
  omega

/-- **At the free point spread 4 is no better than spread 3.** For the chain
of disjoint free paths of six bonds every 16 sites, at dates 0 ≤ t ≤ 10⁻⁵:
if K t³ ≤ 1/15876000 a unitary of spread 3 is within 1/5 of exp(-itH), and if
6500π² ≤ K t³ no unitary of spread 4 is within 2/5 of it up to a phase. Both
spreads end at t ≍ K^(-1/3). -/
theorem free_point_horizon (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    ((((n:ℝ)+2)*t^3 ≤ 1/15876000 → ∃ V : Reg (n+2), V ∈ unitary (Reg (n+2)) ∧ HasSpread 3 V ∧
        ‖unitaryEvolution (pathHamiltonian (freeShell (freeWindows n))) t-V‖ ≤ 1/5) ∧
      (t ≤ 1/100000 → 6500*π^2 ≤ ((n:ℝ)+2)*t^3 → ∀ V : Reg (n+2), V ∈ unitary (Reg (n+2)) →
        HasSpread 4 V → ∀ z : ℂ, ‖z‖=1 →
          2/5 < ‖unitaryEvolution (pathHamiltonian (freeShell (freeWindows n))) t-z • V‖)) := by
  refine ⟨free_strang_ceiling freeWindows_sep ht0,fun ht hC V hV hspread z hz => ?_⟩
  refine free_spread_four_floor freeWindows_end freeWindows_sep ht0 ht ?_ hV hspread hz
  have hcard : ((n:ℝ)+2) ≤ 16*((freeWindows n).card:ℝ)+31 := by exact_mod_cast freeWindows_card
  have ht3 : 0 ≤ t^3 := by positivity
  have ht31 : t^3 ≤ 1 := pow_le_one₀ ht0 (by linarith only [ht])
  have hm := mul_le_mul_of_nonneg_right hcard ht3
  have hpi : 9 ≤ π^2 := by nlinarith only [Real.pi_gt_three]
  nlinarith only [hm,hC,ht31,hpi]

#print axioms free_point_horizon
end
end GaloisForLFunctions.HTGeometry.ShallowTargets.FreeStall
