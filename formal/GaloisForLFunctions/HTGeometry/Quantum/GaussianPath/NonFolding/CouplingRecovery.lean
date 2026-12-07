import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NonFolding.ProbeWindows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.ReflectionSignals
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.BoundedChange

/-!
# Chains with nearby evolutions at a short date have nearby couplings

Let u, u' be two chains on K sites with couplings bounded by b, let p be a
radius with 32K² ≤ 2^p, and let 0 ≤ t with 10584(2p+3)bt ≤ 1. If the
evolutions at the date t are at squared distance 2(1-δ) up to a phase,

  ‖U_t(u') - z U_t(u)‖² ≤ 2(1-δ),

then the couplings are close in ℓ¹:

  δ t ∑_l |u'_l - u_l| ≤ 378π²(2p+3).

The evolution moves couplings by at most t∑|u'_l - u_l| in operator norm, so
on this window of dates the map u ↦ U_t(u) does not fold: once the couplings
differ by more than a multiple of log K/t in ℓ¹, the two evolutions are
almost as far apart as two unitaries can be without being orthogonal.

Proof. The unitary P = z U_t(u')* U_t(u) carries the evolved probes of u to
those of u'. For the single-site Paulis of one direction on the sites of
one residue class modulo 2p+3, the truncated probes are reflections on
disjoint windows, so their moves add up to at most 3π²/δ. To first order
the move of a truncated probe is t‖[σ, H(u'-u)]‖, and the commutators of
the single-site Paulis with a chain control the ℓ¹ norm of its couplings:
each term is reversed by some single-site Pauli, and reversed couplings are
bounded by 21 times the operator distance.
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.NonFolding
open ShallowTargets SparseWords UntouchedSites.ErrorLaw
open private phase_smul_unitary from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.SqrtTwoRotation
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ
variable {n : ℕ}

section Flips

/-- A single-site Pauli reverses every chain term carrying another letter
at its site. -/
theorem flipSign_onsiteWord {v : Fin (n+2)} {α β : Fin 3} {l : PathLabel n}
    (hl : pathWord l v=some β) (hβ : α ≠ β) : flipSign (onsiteWord v α) l= -1 := by
  have he : finitePauliConjugationSign (onsiteWord v α) (pathWord l)= -1 := by
    unfold finitePauliConjugationSign
    rw [prod_eq_single v]
    · simp [onsiteWord,boolPauliConjugationSign,hl,hβ]
    · intro i _ hi
      simp [onsiteWord,hi,boolPauliConjugationSign]
    · simp
  norm_num [flipSign,he]

/-- Every chain term is reversed by some single-site Pauli. -/
theorem exists_reversing_probe (l : PathLabel n) :
    ∃ s : Fin (n+2), ∃ α : Fin 3, flipSign (onsiteWord s α) l= -1 := by
  have hne : ∀ β : Fin 3, β+1 ≠ β := by decide
  rcases l with ⟨s,β⟩|⟨e,β,γ⟩
  · exact ⟨s,β+1,flipSign_onsiteWord (β := β) (by simp [pathWord,onsiteWord]) (hne β)⟩
  · exact ⟨e.castSucc,β+1,
      flipSign_onsiteWord (β := β) (by simp [pathWord,couplingWord]) (hne β)⟩

/-- The couplings reversed by a single-site Pauli are bounded by 21 times
its commutator with the chain. -/
theorem flip_l1_le_commutator (w : PathShell n) (s : Fin (n+2)) (α : Fin 3) :
    ∑ l, |flipShell (onsiteWord s α) w l-w l| ≤
      21*‖probe s α*pathHamiltonian w-pathHamiltonian w*probe s α‖ := by
  have h := l1_le_pathHamiltonian_dist (flipShell (onsiteWord s α) w) w
  have hc := conj_shell (onsiteWord s α) w
  rw [(finitePauliMatrix_isHermitian (onsiteWord s α)).isSelfAdjoint.star_eq] at hc
  have hU : probe s α ∈ unitary (Reg (n+2)) :=
    reflection_mem_unitary (probe_isHermitian s α) (probe_mul_self s α)
  have e : pathHamiltonian (flipShell (onsiteWord s α) w)-pathHamiltonian w=
      (probe s α*pathHamiltonian w-pathHamiltonian w*probe s α)*probe s α := by
    rw [←hc,sub_mul,mul_assoc (pathHamiltonian w),probe_mul_self,mul_one]
    rfl
  rw [e,CStarRing.norm_mul_mem_unitary _ hU] at h
  exact h

/-- The commutators of the single-site Paulis with a chain control the ℓ¹
norm of its couplings. -/
theorem l1_le_probe_commutators (w : PathShell n) :
    2*∑ l, |w l| ≤ 21*∑ α : Fin 3, ∑ s : Fin (n+2),
      ‖probe s α*pathHamiltonian w-pathHamiltonian w*probe s α‖ := by
  choose φs φα hφ using exists_reversing_probe (n := n)
  have hterm (l : PathLabel n) : 2*|w l| ≤
      ∑ α : Fin 3, ∑ s : Fin (n+2), |flipShell (onsiteWord s α) w l-w l| := by
    have h1 : 2*|w l|=|flipShell (onsiteWord (φs l) (φα l)) w l-w l| := by
      rw [flipShell_apply,hφ l,show -1*w l-w l= -(2*w l) by ring,abs_neg,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [h1]
    exact (single_le_sum (f := fun s => |flipShell (onsiteWord s (φα l)) w l-w l|)
      (fun _ _ => abs_nonneg _) (mem_univ (φs l))).trans
      (single_le_sum (f := fun α => ∑ s : Fin (n+2), |flipShell (onsiteWord s α) w l-w l|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ (φα l)))
  calc 2*∑ l, |w l|=∑ l, 2*|w l| := by rw [mul_sum]
    _ ≤ ∑ l, ∑ α : Fin 3, ∑ s : Fin (n+2), |flipShell (onsiteWord s α) w l-w l| :=
      sum_le_sum fun l _ => hterm l
    _ = ∑ α : Fin 3, ∑ s : Fin (n+2), ∑ l, |flipShell (onsiteWord s α) w l-w l| := by
      rw [sum_comm]
      exact sum_congr rfl fun α _ => sum_comm
    _ ≤ ∑ α : Fin 3, ∑ s : Fin (n+2),
        21*‖probe s α*pathHamiltonian w-pathHamiltonian w*probe s α‖ :=
      sum_le_sum fun α _ => sum_le_sum fun s _ => flip_l1_le_commutator w s α
    _ = _ := by simp only [mul_sum]

end Flips

section Masses

/-- A chain term meets the cores of at most 2p+2 sites. -/
theorem card_cores_le (l : PathLabel n) (p : ℕ) :
    (univ.filter fun s : Fin (n+2) =>
      l ∈ (probeCore s p).biUnion pathIncidentLabels).card ≤ 2*p+2 := by
  obtain ⟨r,hr⟩ : ∃ r : ℕ, r=(pathPauliSourceCoordinate l).1 := ⟨_,rfl⟩
  have hrange (s : Fin (n+2)) (hs : l ∈ (probeCore s p).biUnion pathIncidentLabels) :
      r ≤ s.val+p ∧ s.val ≤ r+1+p := by
    classical
    obtain ⟨v,hv,hl⟩ := mem_biUnion.mp hs
    have h1 := probeCore_range s p hv
    have h2 : r ≤ v.val ∧ v.val ≤ r+1 := by
      rw [hr]
      exact source_row_at_site (mem_filter.mp hl).2
    omega
  have h : (univ.filter fun s : Fin (n+2) =>
      l ∈ (probeCore s p).biUnion pathIncidentLabels).card ≤ (range (2*p+2)).card := by
    apply card_le_card_of_injOn (fun s : Fin (n+2) => s.val+p-r)
    · intro s hs
      have := hrange s (mem_filter.mp (mem_coe.mp hs)).2
      exact mem_range.mpr (show s.val+p-r<2*p+2 by omega)
    · intro s hs s' hs' h
      have := hrange s (mem_filter.mp (mem_coe.mp hs)).2
      have := hrange s' (mem_filter.mp (mem_coe.mp hs')).2
      exact Fin.ext (by change s.val+p-r=s'.val+p-r at h; omega)
  rwa [card_range] at h

/-- Summed over all sites, the couplings meeting the cores have size at
most 2p+2 times the ℓ¹ norm. -/
theorem sum_core_mass_le (w : PathShell n) (p : ℕ) :
    ∑ s : Fin (n+2), ∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |w l| ≤
      (2*(p:ℝ)+2)*∑ l, |w l| := by
  calc ∑ s : Fin (n+2), ∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |w l|
      =∑ s : Fin (n+2), ∑ l,
        if l ∈ (probeCore s p).biUnion pathIncidentLabels then |w l| else 0 := by
        refine sum_congr rfl fun s _ => ?_
        rw [sum_ite_mem,univ_inter]
    _ = ∑ l, ∑ s : Fin (n+2),
        if l ∈ (probeCore s p).biUnion pathIncidentLabels then |w l| else 0 := sum_comm
    _ = ∑ l, ((univ.filter fun s : Fin (n+2) =>
        l ∈ (probeCore s p).biUnion pathIncidentLabels).card:ℝ)*|w l| := by
        refine sum_congr rfl fun l _ => ?_
        rw [←sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ ∑ l, (2*(p:ℝ)+2)*|w l| := sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_cores_le l p) (abs_nonneg _)
    _ = _ := by rw [mul_sum]

end Masses

/-- Sites of one residue class modulo 2p+3. -/
private abbrev SiteClass (n p r : ℕ) := {s : Fin (n+2) // s.val % (2*p+3)=r}

/-- Distinct numbers in one residue class modulo q differ by at least q. -/
private theorem class_separation {a c q : ℕ} (hmod : a % q=c % q) (hne : a ≠ c) :
    a+q ≤ c ∨ c+q ≤ a := by
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · left
    have h1 : (c-a) % q=0 := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
    have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
    omega
  · right
    have h1 : (a-c) % q=0 := Nat.sub_mod_eq_zero_of_mod_eq hmod
    have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
    omega

section Recovery
variable (u u' : PathShell n) {b t δ : ℝ} (p : ℕ)

/-- **One class of probes.** The truncated probes of one direction on the
sites of one residue class modulo 2p+3 move by at most 3π²/δ in total. -/
theorem class_move_le (α : Fin 3) (r : ℕ) (hb : ∀ l, |u l| ≤ b) (hb' : ∀ l, |u' l| ≤ b)
    (ht : 0 ≤ t) (hM : 42*(2*(p:ℝ)+1)*b*t ≤ 1/4) (hp : 32*((n:ℝ)+2)^2 ≤ 2^p) (z : ℂ)
    (hz : ‖z‖=1) (hδ : 0 ≤ δ)
    (hfit : ‖unitaryEvolution (pathHamiltonian u') t-
      z • unitaryEvolution (pathHamiltonian u) t‖^2 ≤ 2*(1-δ)) :
    δ*∑ s ∈ univ.filter (fun s : Fin (n+2) => s.val % (2*p+3)=r),
      ‖localProbe u' s α p t-localProbe u s α p t‖ ≤ 3*π^2 := by
  have hsum : ∑ s ∈ univ.filter (fun s : Fin (n+2) => s.val % (2*p+3)=r),
      ‖localProbe u' s α p t-localProbe u s α p t‖=
        ∑ j : SiteClass n p r, ‖localProbe u' j.val α p t-localProbe u j.val α p t‖ :=
    sum_subtype (univ.filter fun s : Fin (n+2) => s.val % (2*p+3)=r) (fun s => by simp)
      (fun s => ‖localProbe u' s α p t-localProbe u s α p t‖)
  rw [hsum]
  have hdisj : ∀ i j : SiteClass n p r, i ≠ j →
      Disjoint (probeWindow i.val p) (probeWindow j.val p) := fun i j hij =>
    probeWindow_disjoint (class_separation (i.2.trans j.2.symm)
      fun h => hij (Subtype.ext (Fin.ext h)))
  obtain ⟨U,hU⟩ : ∃ U : Reg (n+2), U=unitaryEvolution (pathHamiltonian u) t := ⟨_,rfl⟩
  obtain ⟨U',hU'⟩ : ∃ U' : Reg (n+2), U'=unitaryEvolution (pathHamiltonian u') t := ⟨_,rfl⟩
  rw [←hU,←hU'] at hfit
  have hUu : U ∈ unitary (Reg (n+2)) := by
    rw [hU]
    exact unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u) t
  have hUu' : U' ∈ unitary (Reg (n+2)) := by
    rw [hU']
    exact unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u') t
  obtain ⟨B,hB⟩ : ∃ B : Reg (n+2), B=∑ j : SiteClass n p r, probe j.val α := ⟨_,rfl⟩
  have hBh : B.IsHermitian := by
    rw [hB]
    exact Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ => h₁.add h₂)
      Matrix.isHermitian_zero fun j _ => probe_isHermitian j.val α
  have hXsa : IsSelfAdjoint (star U*B*U) :=
    (Matrix.isHermitian_iff_isSelfAdjoint.mp hBh).conjugate' U
  -- the unitary carrying the evolved probes of u to those of u'
  have hP : z • (star U'*U) ∈ unitary (Reg (n+2)) :=
    phase_smul_unitary (mul_mem (Unitary.star_mem hUu') hUu) hz
  have hzz : z*star z=1 := by
    rw [Complex.star_def,Complex.mul_conj',hz]
    norm_num
  have hUU : U*star U=1 := Unitary.mul_star_self_of_mem hUu
  have hconj : z • (star U'*U)*(star U*B*U)*star (z • (star U'*U))=star U'*B*U' := by
    rw [star_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hzz,one_smul,
      star_mul,star_star]
    calc star U'*U*(star U*B*U)*(star U*U')=star U'*(U*star U)*B*(U*star U)*U' := by
          simp only [mul_assoc]
      _ = star U'*B*U' := by rw [hUU,mul_one,mul_one]
  have hdist : ‖1-z • (star U'*U)‖^2 ≤ 2*(1-δ) := by
    have e : 1-z • (star U'*U)=star U'*(U'-z • U) := by
      rw [mul_sub,Unitary.star_mul_self_of_mem hUu',Matrix.mul_smul]
    rw [e,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hUu')]
    exact hfit
  -- truncation errors
  obtain ⟨m,hm⟩ : ∃ m : ℝ, m=((univ : Finset (SiteClass n p r)).card:ℝ) := ⟨_,rfl⟩
  obtain ⟨ε,hε⟩ : ∃ ε : ℝ, ε=(1/2:ℝ)^p := ⟨_,rfl⟩
  have hX : ‖star U*B*U-∑ j : SiteClass n p r, localProbe u j.val α p t‖ ≤ m*(2*ε) := by
    have e1 : star U*B*U-∑ j : SiteClass n p r, localProbe u j.val α p t=
        ∑ j : SiteClass n p r, (star U*probe j.val α*U-localProbe u j.val α p t) := by
      rw [hB,Matrix.mul_sum,Matrix.sum_mul,←sum_sub_distrib]
    rw [e1]
    calc ‖∑ j : SiteClass n p r, (star U*probe j.val α*U-localProbe u j.val α p t)‖
        ≤ ∑ j : SiteClass n p r, ‖star U*probe j.val α*U-localProbe u j.val α p t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : SiteClass n p r, 2*ε := sum_le_sum fun j _ => by
          rw [hU,hε]
          exact localProbe_error u j.val α p t hb ht hM
      _ = m*(2*ε) := by rw [sum_const,nsmul_eq_mul,hm]
  have hX' : ‖z • (star U'*U)*(star U*B*U)*star (z • (star U'*U))-
      ∑ j : SiteClass n p r, localProbe u' j.val α p t‖ ≤ m*(2*ε) := by
    have e1 : star U'*B*U'-∑ j : SiteClass n p r, localProbe u' j.val α p t=
        ∑ j : SiteClass n p r, (star U'*probe j.val α*U'-localProbe u' j.val α p t) := by
      rw [hB,Matrix.mul_sum,Matrix.sum_mul,←sum_sub_distrib]
    rw [hconj,e1]
    calc ‖∑ j : SiteClass n p r, (star U'*probe j.val α*U'-localProbe u' j.val α p t)‖
        ≤ ∑ j : SiteClass n p r, ‖star U'*probe j.val α*U'-localProbe u' j.val α p t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : SiteClass n p r, 2*ε := sum_le_sum fun j _ => by
          rw [hU',hε]
          exact localProbe_error u' j.val α p t hb' ht hM
      _ = m*(2*ε) := by rw [sum_const,nsmul_eq_mul,hm]
  -- the truncation error is negligible for 32K² ≤ 2^p
  have hcond : 8*(m*(2*ε))+2*(m*(2*ε))*(2*((univ : Finset (SiteClass n p r)).card:ℝ)+m*(2*ε)) ≤
      1 := by
    rw [←hm]
    obtain ⟨K,hK⟩ : ∃ K : ℝ, K=(n:ℝ)+2 := ⟨_,rfl⟩
    rw [←hK] at hp
    have hK2 : 2 ≤ K := by
      rw [hK]
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hm0 : 0 ≤ m := by
      rw [hm]
      exact Nat.cast_nonneg _
    have hmK : m ≤ K := by
      have h : (univ : Finset (SiteClass n p r)).card ≤ n+2 := by
        rw [card_univ]
        exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
      rw [hm,hK]
      exact_mod_cast h
    have hε0 : 0 ≤ ε := by
      rw [hε]
      positivity
    have hε1 : ε ≤ 1 := by
      rw [hε]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hεp : ε*2^p=1 := by
      rw [hε,←mul_pow]
      norm_num
    have hKε : 32*(K*K*ε) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hp hε0
      rw [mul_comm ((2:ℝ)^p) ε,hεp] at h
      linarith only [h]
    have hK0 : 0 ≤ K := by linarith only [hK2]
    have hmε : m*ε ≤ K*ε := mul_le_mul_of_nonneg_right hmK hε0
    have hm2 : m*m*ε ≤ K*K*ε := mul_le_mul_of_nonneg_right (mul_le_mul hmK hmK hm0 hK0) hε0
    have hKK : 2*(K*ε) ≤ K*K*ε := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hK2) (mul_nonneg hK0 hε0)]
    have hεε : m*m*ε*ε ≤ m*m*ε := by
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hm0 hm0) hε0) (sub_nonneg.mpr hε1)]
    nlinarith only [hmε,hm2,hKK,hεε,hKε]
  exact reflection_fold_bound (fun j : SiteClass n p r => probeWindow j.val p) hdisj
    (fun j => localProbe u j.val α p t) (fun j => localProbe u' j.val α p t)
    (fun j => localProbe_isHermitian u j.val α p t) (fun j => localProbe_mul_self u j.val α p t)
    (fun j => localProbe_isHermitian u' j.val α p t)
    (fun j => localProbe_mul_self u' j.val α p t)
    (fun j => localProbe_supported u j.val α p t) (fun j => localProbe_supported u' j.val α p t)
    (fun j => (localProbe_move u u' j.val α p hb hb' ht hM).2) univ ⟨star U*B*U,hXsa⟩ hP hX hX'
    hδ hdist hcond

/-- **Evolutions do not fold.** Two chains with couplings bounded by b whose
evolutions at a date t with 10584(2p+3)bt ≤ 1 are at squared distance 2(1-δ)
up to a phase have couplings at ℓ¹ distance at most 378π²(2p+3)/(δt), for any
radius p with 32K² ≤ 2^p. -/
theorem coupling_l1_of_evolution_fit (hb : ∀ l, |u l| ≤ b) (hb' : ∀ l, |u' l| ≤ b)
    (hp : 32*(n+2)^2 ≤ 2^p) (ht : 0 ≤ t) (hbt : 10584*(2*(p:ℝ)+3)*b*t ≤ 1) (z : ℂ)
    (hz : ‖z‖=1) (hδ : 0 ≤ δ)
    (hfit : ‖unitaryEvolution (pathHamiltonian u') t-
      z • unitaryEvolution (pathHamiltonian u) t‖^2 ≤ 2*(1-δ)) :
    δ*t*∑ l, |u' l-u l| ≤ 378*π^2*(2*(p:ℝ)+3) := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb (.inl (0,0)))
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have hbt0 : 0 ≤ b*t := mul_nonneg hb0 ht
  have hpbt : 0 ≤ (p:ℝ)*(b*t) := mul_nonneg hp0 hbt0
  have hM : 42*(2*(p:ℝ)+1)*b*t ≤ 1/4 := by linarith only [hbt,hbt0,hpbt]
  have hpR : 32*((n:ℝ)+2)^2 ≤ 2^p := by exact_mod_cast hp
  obtain ⟨Ω,hΩ⟩ : ∃ Ω : ℝ, Ω=∑ l, |u' l-u l| := ⟨_,rfl⟩
  rw [←hΩ]
  have hΩ0 : 0 ≤ Ω := by
    rw [hΩ]
    exact sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨W,hW⟩ : ∃ W : ℝ,
      W=∑ s : Fin (n+2), ∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u' l-u l| := ⟨_,rfl⟩
  obtain ⟨Sβ,hSβ⟩ : ∃ Sβ : ℝ, Sβ=∑ α : Fin 3, ∑ s : Fin (n+2),
      ‖probe s α*pathHamiltonian (u'-u)-pathHamiltonian (u'-u)*probe s α‖ := ⟨_,rfl⟩
  obtain ⟨Sm,hSm⟩ : ∃ Sm : ℝ, Sm=∑ α : Fin 3, ∑ s : Fin (n+2),
      ‖localProbe u' s α p t-localProbe u s α p t‖ := ⟨_,rfl⟩
  -- the ℓ¹ norm is controlled by the commutators with the probes
  have hl1 : 2*Ω ≤ 21*Sβ := by
    rw [hΩ,hSβ]
    exact l1_le_probe_commutators (u'-u)
  have hcore : W ≤ (2*(p:ℝ)+2)*Ω := by
    rw [hW,hΩ]
    exact sum_core_mass_le (u'-u) p
  -- first-order response of every probe
  have hresp : t/2*Sβ ≤ Sm+84*t^2*b*(3*W) := by
    rw [hSβ,hSm,hW]
    calc t/2*∑ α : Fin 3, ∑ s : Fin (n+2),
          ‖probe s α*pathHamiltonian (u'-u)-pathHamiltonian (u'-u)*probe s α‖
        =∑ α : Fin 3, ∑ s : Fin (n+2),
          t/2*‖probe s α*pathHamiltonian (u'-u)-pathHamiltonian (u'-u)*probe s α‖ := by
          simp only [mul_sum]
      _ ≤ ∑ α : Fin 3, ∑ s : Fin (n+2), (‖localProbe u' s α p t-localProbe u s α p t‖+
          84*t^2*b*∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u' l-u l|) :=
          sum_le_sum fun α _ => sum_le_sum fun s _ =>
            (localProbe_move u u' s α p hb hb' ht hM).1
      _ = ∑ α : Fin 3, (∑ s : Fin (n+2), ‖localProbe u' s α p t-localProbe u s α p t‖+
          84*t^2*b*∑ s : Fin (n+2),
            ∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u' l-u l|) :=
          sum_congr rfl fun α _ => by rw [sum_add_distrib,←mul_sum]
      _ = _ := by
          rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          push_cast
          ring
  -- the moves of each direction, class by class
  have hclass (α : Fin 3) :
      δ*∑ s : Fin (n+2), ‖localProbe u' s α p t-localProbe u s α p t‖ ≤
        (2*(p:ℝ)+3)*(3*π^2) := by
    have hfib : ∑ s : Fin (n+2), ‖localProbe u' s α p t-localProbe u s α p t‖=
        ∑ r ∈ range (2*p+3), ∑ s ∈ univ.filter (fun s : Fin (n+2) => s.val % (2*p+3)=r),
          ‖localProbe u' s α p t-localProbe u s α p t‖ :=
      (sum_fiberwise_of_maps_to (fun s _ => mem_range.mpr (Nat.mod_lt _ (by omega))) _).symm
    rw [hfib,mul_sum]
    refine (sum_le_sum fun r _ =>
      class_move_le u u' p α r hb hb' ht hM hpR z hz hδ hfit).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring
  have hall : δ*Sm ≤ 9*π^2*(2*(p:ℝ)+3) := by
    rw [hSm,mul_sum]
    refine (sum_le_sum fun α _ => hclass α).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  -- assembly
  have hA := mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ t/42)
  have hB := mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ 84*t^2*b*3)
  have hD : 252*(2*(p:ℝ)+2)*(b*t) ≤ 1/42 := by linarith only [hbt,hbt0,hpbt]
  have hC := mul_le_mul_of_nonneg_right hD (mul_nonneg ht hΩ0)
  have hkey : t*Ω/42 ≤ Sm := by linarith only [hA,hB,hC,hresp]
  have hE := mul_le_mul_of_nonneg_left hkey hδ
  linarith only [hE,hall]

end Recovery

#print axioms l1_le_probe_commutators
#print axioms coupling_l1_of_evolution_fit
end
end GaloisForLFunctions.HTGeometry.NonFolding
