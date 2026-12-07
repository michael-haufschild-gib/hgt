import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.LocalizedCuts.Propagation.FinitePatch
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.CorrectedReporter
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Disorder.Rows.Incidence

/-!
# Truncated single-site probes and their response to a change of couplings

The probe σ^α_s evolves under the chain H(u) to U* σ^α_s U. Keeping only the
interactions that meet the sites within p interaction steps of s gives a
truncated chain supported on the window of s, the sites within p+1 steps,
and a truncated probe c_s(u): a Hermitian unitary supported on that window.
For couplings bounded by b and 0 ≤ t with 42(2p+1)bt ≤ 1/4,

  ‖U* σ U - c_s(u)‖ ≤ 2·2^(-p).

Windows of sites at distance at least 2p+3 are disjoint.

For a second chain H(u') put w = u' - u. To first order in t the truncated
probe moves by -it[σ, H(w)]: the remainder is at most

  t² (84 b ω + 42(2p+1) b ‖[σ, H(w)]‖),

where ω is the ℓ¹ mass of w on the interactions meeting the core. Hence

  (t/2) ‖[σ, H(w)]‖ ≤ ‖c_s(u') - c_s(u)‖ + 84 t² b ω,   ‖c_s(u') - c_s(u)‖ ≤ 1.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.NonFolding
open LocalPatches SpanningDensity.BondTransfer RepeatedGates.PhysicalBlocks.CollectiveSignals
open private transported_probe from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.CorrectedReporter
open private discard_exterior from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.LocalizedCuts.Propagation.FinitePatch
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ
local instance (N : ℕ) : CStarAlgebra (Reg N) where
variable {n : ℕ}

/-- The Pauli matrix of direction α at the site s. -/
def probe (s : Fin (n+2)) (α : Fin 3) : Reg (n+2) := finitePauliMatrix (onsiteWord s α)

/-- The sites within p interaction steps of s. -/
def probeCore (s : Fin (n+2)) (p : ℕ) : Finset (Fin (n+2)) := incidentSites^[p] {s}

/-- The sites within p+1 interaction steps of s. -/
def probeWindow (s : Fin (n+2)) (p : ℕ) : Finset (Fin (n+2)) := incidentSites (probeCore s p)

/-- The interactions of the chain that meet the core of s. -/
def coreHamiltonian (u : PathShell n) (s : Fin (n+2)) (p : ℕ) : Reg (n+2) :=
  pathHamiltonian u-pathHamiltonianOnSites (probeCore s p)ᶜ u

/-- The probe evolved by the truncated chain. -/
def localProbe (u : PathShell n) (s : Fin (n+2)) (α : Fin 3) (p : ℕ) (t : ℝ) : Reg (n+2) :=
  star (unitaryEvolution (coreHamiltonian u s p) t)*probe s α*
    unitaryEvolution (coreHamiltonian u s p) t

section Geometry

/-- One interaction step moves a site by at most one. -/
theorem incidentSites_near {S : Finset (Fin (n+2))} {v : Fin (n+2)} (hv : v ∈ incidentSites S) :
    ∃ w ∈ S, v.val ≤ w.val+1 ∧ w.val ≤ v.val+1 := by
  classical
  rcases mem_union.mp hv with h|h
  · exact ⟨v,h,Nat.le_succ _,Nat.le_succ _⟩
  · obtain ⟨l,hl,hv'⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,hl'⟩ := mem_biUnion.mp hl
    have h₂ := source_row_at_site (mem_filter.mp hl').2
    have h₃ := source_row_at_site (v:=v) (l:=l) (by
      by_contra hn
      exact (mem_labelSupport.mp hv') (pathWord_none_of_not_incidentSite v l hn))
    exact ⟨w,hw,by omega,by omega⟩

theorem probeCore_range (s : Fin (n+2)) (p : ℕ) {v : Fin (n+2)} (hv : v ∈ probeCore s p) :
    s.val ≤ v.val+p ∧ v.val ≤ s.val+p := by
  induction p generalizing v with
  | zero =>
    change v ∈ ({s} : Finset (Fin (n+2))) at hv
    obtain rfl : v=s := mem_singleton.mp hv
    exact ⟨le_rfl,le_rfl⟩
  | succ p ih =>
    change v ∈ incidentSites^[p+1] _ at hv
    rw [Function.iterate_succ_apply'] at hv
    obtain ⟨w,hw,h1,h2⟩ := incidentSites_near hv
    have := ih hw
    omega

theorem self_mem_probeCore (s : Fin (n+2)) (p : ℕ) : s ∈ probeCore s p := by
  induction p with
  | zero => exact mem_singleton_self s
  | succ p ih =>
    change s ∈ incidentSites^[p+1] _
    rw [Function.iterate_succ_apply']
    exact mem_union_left _ ih

theorem probeCore_card (s : Fin (n+2)) (p : ℕ) : (probeCore s p).card ≤ 2*p+1 := by
  have h : (probeCore s p).card ≤ (range (2*p+1)).card := by
    apply card_le_card_of_injOn (fun v : Fin (n+2) => v.val+p-s.val)
    · intro v hv
      have := probeCore_range s p hv
      exact mem_range.mpr (show v.val+p-s.val<2*p+1 by omega)
    · intro v hv w hw h
      have := probeCore_range s p hv
      have := probeCore_range s p hw
      exact Fin.ext (by change v.val+p-s.val=w.val+p-s.val at h; omega)
  rwa [card_range] at h

theorem probeWindow_range (s : Fin (n+2)) (p : ℕ) {v : Fin (n+2)} (hv : v ∈ probeWindow s p) :
    s.val ≤ v.val+(p+1) ∧ v.val ≤ s.val+(p+1) := by
  obtain ⟨w,hw,h1,h2⟩ := incidentSites_near hv
  have := probeCore_range s p hw
  omega

/-- Windows of sites at distance at least 2p+3 are disjoint. -/
theorem probeWindow_disjoint {s s' : Fin (n+2)} {p : ℕ}
    (h : s.val+(2*p+3) ≤ s'.val ∨ s'.val+(2*p+3) ≤ s.val) :
    Disjoint (probeWindow s p) (probeWindow s' p) :=
  disjoint_left.mpr fun v hv hv' => by
    have := probeWindow_range s p hv
    have := probeWindow_range s' p hv'
    omega

/-- The couplings meeting the core have total size at most 21(2p+1)b. -/
theorem core_mass_le (u : PathShell n) {b : ℝ} (hb : ∀ l, |u l| ≤ b) (s : Fin (n+2)) (p : ℕ) :
    ∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u l| ≤ 21*(2*(p:ℝ)+1)*b := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb (.inl (0,0)))
  have hc : ((probeCore s p).biUnion pathIncidentLabels).card ≤ 21*(2*p+1) :=
    (pathIncident_union_card _).trans (Nat.mul_le_mul_left 21 (probeCore_card s p))
  calc
    _ ≤ ∑ _l ∈ (probeCore s p).biUnion pathIncidentLabels, b := sum_le_sum fun l _ => hb l
    _ = (((probeCore s p).biUnion pathIncidentLabels).card:ℝ)*b := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb0

end Geometry

section Probes
variable (s : Fin (n+2)) (α : Fin 3)

theorem probe_isHermitian : (probe s α).IsHermitian := finitePauliMatrix_isHermitian _

theorem probe_mul_self : probe s α*probe s α=1 := finitePauliMatrix_mul_self _

theorem norm_probe : ‖probe s α‖=1 := norm_finitePauliMatrix _

theorem probe_supported : IsSiteSupported {s} (probe s α) :=
  finitePauliMatrix_isSiteSupported_of_eq_none _ _ fun v hv => by
    have hne : v ≠ s := by simpa using hv
    simp [onsiteWord,hne]

end Probes

private theorem skew_of_selfAdjoint {H : Reg (n+2)} (hH : IsSelfAdjoint H) :
    (-Complex.I) • H ∈ skewAdjoint (Reg (n+2)) := by
  change star ((-Complex.I) • H)= -((-Complex.I) • H)
  rw [star_smul,hH.star_eq,star_neg,Complex.star_def,Complex.conj_I,neg_neg,neg_smul,neg_neg]

private theorem onSites_sub (S : Finset (Fin (n+2))) (u u' : PathShell n) :
    pathHamiltonianOnSites S (u'-u)=pathHamiltonianOnSites S u'-pathHamiltonianOnSites S u := by
  unfold pathHamiltonianOnSites
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [←sub_smul,←Complex.ofReal_sub]
  congr 2
  by_cases h : PathWordSupportedIn S l <;> simp [h]

section Core
variable (u : PathShell n) (s : Fin (n+2)) (p : ℕ)

theorem coreHamiltonian_selfAdjoint : IsSelfAdjoint (coreHamiltonian u s p) :=
  (isSelfAdjoint_pathHamiltonian u).sub (isSelfAdjoint_pathHamiltonianOnSites _ u)

theorem coreHamiltonian_supported : IsSiteSupported (probeWindow s p) (coreHamiltonian u s p) :=
  incident_difference_supported u (probeCore s p)

theorem norm_coreHamiltonian_le :
    ‖coreHamiltonian u s p‖ ≤ ∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u l| :=
  FirstAscent.incident_deletion (probeCore s p) u

/-- The truncated chain is linear in the couplings. -/
theorem coreHamiltonian_sub (u' : PathShell n) :
    coreHamiltonian (u'-u) s p=coreHamiltonian u' s p-coreHamiltonian u s p := by
  unfold coreHamiltonian
  rw [onSites_sub,show pathHamiltonian (u'-u)=pathHamiltonian u'-pathHamiltonian u from
    (pathHamiltonianLM n).map_sub u' u]
  abel

end Core

section LocalProbe
variable (u : PathShell n) (s : Fin (n+2)) (α : Fin 3) (p : ℕ) (t : ℝ)

theorem localProbe_isHermitian : (localProbe u s α p t).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul _ (probe_isHermitian s α)

theorem localProbe_mul_self : localProbe u s α p t*localProbe u s α p t=1 := by
  have hV := unitaryEvolution_mem_unitary (coreHamiltonian_selfAdjoint u s p) t
  obtain ⟨V,hVd⟩ : ∃ V : Reg (n+2), V=unitaryEvolution (coreHamiltonian u s p) t := ⟨_,rfl⟩
  rw [localProbe,←hVd]
  rw [←hVd] at hV
  have h1 : V*star V=1 := Unitary.mul_star_self_of_mem hV
  have h2 : star V*V=1 := Unitary.star_mul_self_of_mem hV
  calc star V*probe s α*V*(star V*probe s α*V)
      =star V*probe s α*(V*star V)*probe s α*V := by simp only [mul_assoc]
    _ = star V*(probe s α*probe s α)*V := by
      rw [h1,mul_one]
      simp only [mul_assoc]
    _ = 1 := by rw [probe_mul_self,mul_one,h2]

theorem localProbe_supported : IsSiteSupported (probeWindow s p) (localProbe u s α p t) := by
  have hV := isSiteSupported_unitaryEvolution (coreHamiltonian_supported u s p) t
  have hx : IsSiteSupported (probeWindow s p) (probe s α) :=
    IsSiteSupported.mono (singleton_subset_iff.mpr (mem_union_left _ (self_mem_probeCore s p)))
      (probe_supported s α)
  exact (hV.conjTranspose.matrix_mul hx).matrix_mul hV

/-- The truncated probe is within 2·2^(-p) of the evolved probe. -/
theorem localProbe_error {b : ℝ} (hb : ∀ l, |u l| ≤ b) (ht : 0 ≤ t)
    (hM : 42*(2*(p:ℝ)+1)*b*t ≤ 1/4) :
    ‖star (unitaryEvolution (pathHamiltonian u) t)*probe s α*
        unitaryEvolution (pathHamiltonian u) t-localProbe u s α p t‖ ≤ 2*(1/2)^p := by
  have he := local_transport_error u ({s}:Finset (Fin (n+2))) (probe_supported s α) p t ht
  change ‖transported ((-Complex.I) • pathHamiltonian u) t (probe s α)-
    transported ((-Complex.I) • coreHamiltonian u s p) t (probe s α)‖ ≤
      2*((2*(∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u l|))^p*‖probe s α‖)*t^p at he
  obtain ⟨E,hE⟩ : ∃ E : ℝ, E=∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u l| := ⟨_,rfl⟩
  rw [transported_probe _ _ (isSelfAdjoint_pathHamiltonian u),
    transported_probe _ _ (coreHamiltonian_selfAdjoint u s p),norm_probe,mul_one,←hE] at he
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have hEb : E ≤ 21*(2*(p:ℝ)+1)*b := by
    rw [hE]
    exact core_mass_le u hb s p
  have h2 : 2*E*t ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_right hEb ht
    linarith only [h,hM]
  have hpow : (2*E)^p*t^p ≤ (1/2)^p := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) h2 p
  unfold localProbe
  calc _ ≤ 2*(2*E)^p*t^p := he
    _ = 2*((2*E)^p*t^p) := by ring
    _ ≤ 2*(1/2)^p := by linarith only [hpow]

end LocalProbe

section Response
variable (u u' : PathShell n) (s : Fin (n+2)) (α : Fin 3) (p : ℕ)

/-- The first step of the truncated chain on the probe is the commutator
with the whole chain. -/
theorem bracket_core_eq :
    bracketStep ((-Complex.I) • coreHamiltonian u s p) (probe s α)=
      (-Complex.I) • (probe s α*pathHamiltonian u-pathHamiltonian u*probe s α) := by
  have hxT : IsSiteSupported (probeCore s p) (probe s α) :=
    IsSiteSupported.mono (singleton_subset_iff.mpr (self_mem_probeCore s p)) (probe_supported s α)
  have h1 := discard_exterior u (probeCore s p) hxT
  change bracketStep (incidentGenerator u (probeCore s p)) (probe s α)=_
  rw [←h1,bracketStep,Matrix.mul_smul,Matrix.smul_mul,←smul_sub]

/-- The commutator of the probe with a chain is at most twice the size of
the couplings meeting the core. -/
theorem norm_probe_commutator_le :
    ‖probe s α*pathHamiltonian u-pathHamiltonian u*probe s α‖ ≤
      2*∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u l| := by
  have h := congrArg norm (bracket_core_eq u s α p)
  rw [norm_smul,norm_neg,Complex.norm_I,one_mul] at h
  rw [←h,bracketStep]
  have h1 := (norm_sub_le (probe s α*((-Complex.I) • coreHamiltonian u s p))
    ((-Complex.I) • coreHamiltonian u s p*probe s α)).trans
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have h2 : ‖(-Complex.I) • coreHamiltonian u s p‖=‖coreHamiltonian u s p‖ := by
    rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
  rw [h2,norm_probe,one_mul,mul_one] at h1
  linarith only [h1,norm_coreHamiltonian_le u s p]

variable {b t : ℝ}

/-- **First-order response.** The truncated probe of the chain u' differs
from that of u by -it[σ, H(u'-u)] up to a remainder of second order in t. -/
theorem localProbe_first_order (hb : ∀ l, |u l| ≤ b) (hb' : ∀ l, |u' l| ≤ b) (ht : 0 ≤ t) :
    ‖localProbe u' s α p t-localProbe u s α p t-
        t • ((-Complex.I) • (probe s α*pathHamiltonian (u'-u)-
          pathHamiltonian (u'-u)*probe s α))‖ ≤
      t^2*(84*b*(∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u' l-u l|)+
        42*(2*(p:ℝ)+1)*b*‖probe s α*pathHamiltonian (u'-u)-pathHamiltonian (u'-u)*probe s α‖) := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb (.inl (0,0)))
  have hxS := probe_supported s α
  have hxT : IsSiteSupported (probeCore s p) (probe s α) :=
    IsSiteSupported.mono (singleton_subset_iff.mpr (self_mem_probeCore s p)) hxS
  obtain ⟨ω,hω⟩ : ∃ ω : ℝ, ω=∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u' l-u l| :=
    ⟨_,rfl⟩
  obtain ⟨β,hβ⟩ : ∃ β : ℝ,
      β=‖probe s α*pathHamiltonian (u'-u)-pathHamiltonian (u'-u)*probe s α‖ := ⟨_,rfl⟩
  rw [←hω,←hβ]
  have hω0 : 0 ≤ ω := by
    rw [hω]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have ha := skew_of_selfAdjoint (coreHamiltonian_selfAdjoint u s p)
  have hj := skew_of_selfAdjoint (coreHamiltonian_selfAdjoint (u'-u) s p)
  have h := relative_remainder ((-Complex.I) • coreHamiltonian u s p)
    ((-Complex.I) • coreHamiltonian (u'-u) s p) (probe s α) ha hj t ht
  have hadd : (-Complex.I) • coreHamiltonian u s p+(-Complex.I) • coreHamiltonian (u'-u) s p=
      (-Complex.I) • coreHamiltonian u' s p := by
    rw [←smul_add,coreHamiltonian_sub,add_sub_cancel]
  rw [hadd,transported_probe _ _ (coreHamiltonian_selfAdjoint u' s p),
    transported_probe _ _ (coreHamiltonian_selfAdjoint u s p),bracket_core_eq (u'-u) s α p] at h
  -- size of the difference of the truncated chains
  have hjn : ‖(-Complex.I) • coreHamiltonian (u'-u) s p‖ ≤ ω := by
    rw [norm_smul,norm_neg,Complex.norm_I,one_mul,hω]
    exact norm_coreHamiltonian_le (u'-u) s p
  -- initial speed of the probe under the chain u
  have hax : ‖bracketStep ((-Complex.I) • coreHamiltonian u s p) (probe s α)‖ ≤ 42*b := by
    have h1 := discard_exterior u (probeCore s p) hxT
    have h2 := incident_speed u {s} (probe s α) hxS
    have hc : ∑ l ∈ ({s}:Finset (Fin (n+2))).biUnion pathIncidentLabels, |u l| ≤ 21*b := by
      rw [singleton_biUnion]
      calc
        _ ≤ ∑ _l ∈ pathIncidentLabels s, b := sum_le_sum fun l _ => hb l
        _ = ((pathIncidentLabels s).card:ℝ)*b := by rw [sum_const,nsmul_eq_mul]
        _ ≤ 21*b := mul_le_mul_of_nonneg_right (by exact_mod_cast pathIncidentLabels_card s) hb0
    change ‖bracketStep (incidentGenerator u (probeCore s p)) (probe s α)‖ ≤ _
    rw [←h1]
    rw [norm_probe] at h2
    linarith only [h2,hc]
  -- second commutator
  have hsec : ‖bracketStep ((-Complex.I) • coreHamiltonian u' s p)
      ((-Complex.I) • (probe s α*pathHamiltonian (u'-u)-pathHamiltonian (u'-u)*probe s α))‖ ≤
        2*(21*(2*(p:ℝ)+1)*b)*β := by
    have h1 := (norm_sub_le
      (((-Complex.I) • (probe s α*pathHamiltonian (u'-u)-pathHamiltonian (u'-u)*probe s α))*
        ((-Complex.I) • coreHamiltonian u' s p))
      ((-Complex.I) • coreHamiltonian u' s p*
        ((-Complex.I) • (probe s α*pathHamiltonian (u'-u)-pathHamiltonian (u'-u)*probe s α)))).trans
        (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have h2 : ‖(-Complex.I) • coreHamiltonian u' s p‖ ≤ 21*(2*(p:ℝ)+1)*b := by
      rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
      exact (norm_coreHamiltonian_le u' s p).trans (core_mass_le u' hb' s p)
    have h3 : ‖(-Complex.I) • (probe s α*pathHamiltonian (u'-u)-
        pathHamiltonian (u'-u)*probe s α)‖=β := by
      rw [norm_smul,norm_neg,Complex.norm_I,one_mul,hβ]
    rw [h3] at h1
    have hβ0 : 0 ≤ β := by
      rw [hβ]
      exact norm_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h2 hβ0
    rw [bracketStep]
    linarith only [h1,h4]
  unfold localProbe
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t))
  have h5 := mul_le_mul hjn hax (norm_nonneg _) hω0
  linarith only [h5,hsec]

/-- **Response of the truncated probe.** For 42(2p+1)bt ≤ 1/4 the move of
the truncated probe is at most one and at least (t/2)‖[σ, H(u'-u)]‖ minus
84t²b times the size of the coupling change near the core. -/
theorem localProbe_move (hb : ∀ l, |u l| ≤ b) (hb' : ∀ l, |u' l| ≤ b) (ht : 0 ≤ t)
    (hM : 42*(2*(p:ℝ)+1)*b*t ≤ 1/4) :
    t/2*‖probe s α*pathHamiltonian (u'-u)-pathHamiltonian (u'-u)*probe s α‖ ≤
        ‖localProbe u' s α p t-localProbe u s α p t‖+
          84*t^2*b*∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u' l-u l| ∧
      ‖localProbe u' s α p t-localProbe u s α p t‖ ≤ 1 := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb (.inl (0,0)))
  have h0 := localProbe_first_order u u' s α p hb hb' ht
  have hβω := norm_probe_commutator_le (u'-u) s α p
  have hωM : ∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u' l-u l| ≤
      21*(2*(p:ℝ)+1)*(2*b) :=
    core_mass_le (u'-u) (b := 2*b) (fun l => by
      have h := abs_sub (u' l) (u l)
      have e : (u'-u) l=u' l-u l := rfl
      rw [e]
      linarith only [h,hb l,hb' l]) s p
  obtain ⟨ω,hω⟩ : ∃ ω : ℝ, ω=∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u' l-u l| :=
    ⟨_,rfl⟩
  obtain ⟨β,hβ⟩ : ∃ β : ℝ,
      β=‖probe s α*pathHamiltonian (u'-u)-pathHamiltonian (u'-u)*probe s α‖ := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d : Reg (n+2), d=localProbe u' s α p t-localProbe u s α p t := ⟨_,rfl⟩
  obtain ⟨M,hMd⟩ : ∃ M : ℝ, M=42*(2*(p:ℝ)+1)*b := ⟨_,rfl⟩
  have hβω' : β ≤ 2*ω := by
    rw [hβ,hω]
    exact hβω
  rw [←hω,←hβ,←hd] at h0 ⊢
  rw [←hω] at hωM
  rw [←hMd] at hM
  have hω0 : 0 ≤ ω := by
    rw [hω]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    exact norm_nonneg _
  have hM0 : 0 ≤ M := by
    rw [hMd]
    positivity
  have hωM' : ω ≤ M := by
    rw [hMd]
    linarith only [hωM]
  have hbM : 84*b ≤ 2*M := by
    rw [hMd]
    nlinarith only [hb0,Nat.cast_nonneg (α := ℝ) p]
  have h0' : ‖d-t • ((-Complex.I) • (probe s α*pathHamiltonian (u'-u)-
      pathHamiltonian (u'-u)*probe s α))‖ ≤ t^2*(84*b*ω+M*β) := by
    rw [hMd]
    exact h0
  have hY : ‖t • ((-Complex.I) • (probe s α*pathHamiltonian (u'-u)-
      pathHamiltonian (u'-u)*probe s α))‖=t*β := by
    rw [norm_smul,norm_smul,norm_neg,Complex.norm_I,one_mul,Real.norm_eq_abs,abs_of_nonneg ht,hβ]
  constructor
  · have h1 := norm_sub_norm_le (t • ((-Complex.I) • (probe s α*pathHamiltonian (u'-u)-
      pathHamiltonian (u'-u)*probe s α))) d
    rw [hY,norm_sub_rev] at h1
    have h2 := mul_le_mul_of_nonneg_left hM (mul_nonneg ht hβ0)
    linarith only [h1,h0',h2,mul_nonneg ht hβ0]
  · have h1 := norm_sub_norm_le d (t • ((-Complex.I) • (probe s α*pathHamiltonian (u'-u)-
      pathHamiltonian (u'-u)*probe s α)))
    rw [hY] at h1
    have a1 := mul_le_mul_of_nonneg_left (hβω'.trans (mul_le_mul_of_nonneg_left hωM' zero_le_two)) ht
    have a2 := mul_le_mul_of_nonneg_left
      (mul_le_mul hbM hωM' hω0 (mul_nonneg zero_le_two hM0)) (sq_nonneg t)
    have a3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hβω'.trans (mul_le_mul_of_nonneg_left hωM' zero_le_two)) hM0)
      (sq_nonneg t)
    have a4 := mul_le_mul hM hM (mul_nonneg hM0 ht) (by norm_num : (0:ℝ) ≤ 1/4)
    nlinarith only [h1,h0',a1,a2,a3,a4,hM]

end Response

#print axioms localProbe_error
#print axioms localProbe_move
end
end GaloisForLFunctions.HTGeometry.NonFolding
