import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeTail.FrontierSeries
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.BallisticWindows.MajoranaChain
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.GaussianThreshold
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.PacketSplit
import GaloisForLFunctions.HTGeometry.Quantum.LocalPacketComparison

/-!
# The tail of the light cone in a window of bonds

Let H be a nearest-neighbour chain and s a site. Cut the chain between the
sites s+k and s+k+1: its terms act on the sites up to s+k, across the cut,
or beyond s+k. Operators acting on the sites up to s+k form the level k of a
frontier: the first terms keep the level, the terms across the cut move it to
the level k+1, the last terms commute with it, and σ¹ at s+R+1 commutes with
the levels k ≤ R.

If the terms across the cuts k ≤ R are within δ of the bonds σ¹_{s+k} σ⁰_{s+k+1},
the nested brackets with them are within (R+1)(2(1+δ))^(R+1)·2δ of
2^(R+1) f_{R+1}, f the frontier words, and [f_{R+1}, σ¹_{s+R+1}] has norm 2.
With M bounding the norm of the chain, the probe σ⁰_s evolved for the time t
satisfies

  ‖[σ⁰_s(t), σ¹_{s+R+1}]‖ ≥ t^(R+1)/(R+1)! · (2^(R+2) - 4(R+1)(2(1+δ))^(R+1) δ)
      - 2 (2(1+δ)t)^(R+1)/(R+1)! · (e^{2(M+1+δ)t} - 1).

For δ of order 1/R and t of order 1/M the signal at distance R+1 is at least
(2t)^(R+1)/(R+1)!: the tail of the light cone is seen at dates of order 1/R
in windows known to relative accuracy 1/R.
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites LocalPatches SpanningDensity.BondTransfer
  RepeatedGates.PhysicalBlocks.CollectiveSignals Dephasing.GappedSpin.CentralCut
open private transported_probe from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.CorrectedReporter
open private restricted_supported from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.PacketSplit
open private bondAt bondAt_val bondAt_castSucc bondAt_succ from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.GaussianThreshold
open private skew_of_selfAdjoint from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NonFolding.ProbeWindows
open private comm_norm from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeTail.FrontierSeries
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
local instance instCStarRegWindowTail (N : ℕ) : CStarAlgebra (Reg N) where

section Words
variable {K : ℕ} {x : ℕ → Fin K} {R : ℕ} (hx : ∀ i j, i ≤ R+1 → j ≤ R+1 → x i=x j → i=j)
include hx

/-- **Nested brackets with the bonds of a path are the frontier words.** -/
theorem advance_bonds : ∀ k, k ≤ R+1 →
    advance (fun j => (-Complex.I) • pathBond x j) (spin (x 0) 0) k=(2:ℂ)^k • frontier x k
  | 0, _ => by
    rw [pow_zero,one_smul]
    exact (one_mul _).symm
  | k+1, hk => by
    have ih := advance_bonds k (by omega)
    have hf := frontier_isMajorana hx
    have hb := frontier_bond hx (j := k) (by omega)
    have hsq := hf.sq k (by omega)
    have hanti := hf.anti k (k+1) (by omega) (by omega) (by omega)
    obtain ⟨f,hfd⟩ : ∃ f : Reg K, f=frontier x k := ⟨_,rfl⟩
    obtain ⟨g,hgd⟩ : ∃ g : Reg K, g=frontier x (k+1) := ⟨_,rfl⟩
    rw [←hfd,←hgd] at hb hanti
    rw [←hfd] at hsq ih
    have e : f*(f*g)-f*g*f=(2:ℂ) • g := by
      rw [←mul_assoc,hsq,one_mul,hanti,neg_mul,mul_assoc,hsq,mul_one,sub_neg_eq_add,two_smul]
    change bracketStep ((-Complex.I) • pathBond x k)
      (advance (fun j => (-Complex.I) • pathBond x j) (spin (x 0) 0) k)=_
    rw [ih,←hb,←hgd,bracketStep,smul_mul_assoc,mul_smul_comm,←smul_sub,e,smul_smul,pow_succ]

/-- The frontier word at the end of the path anticommutes with σ¹ there. -/
theorem frontier_end_commutator :
    ‖frontier x (R+1)*spin (x (R+1)) 1-spin (x (R+1)) 1*frontier x (R+1)‖=2 := by
  have cP : Commute (prefixWord x (R+1)) (spin (x (R+1)) 1) :=
    prefix_comm_spin hx le_rfl le_rfl 1
  have hb := spin_bracket (x (R+1)) 0
  simp only [zero_add] at hb
  have hu : prefixWord x (R+1)*spin (x (R+1)) 2 ∈ unitary (Reg K) :=
    prefixWord_mem_unitary (x := x) (R+2)
  obtain ⟨P,hPd⟩ : ∃ P : Reg K, P=prefixWord x (R+1) := ⟨_,rfl⟩
  rw [←hPd] at cP hu
  have e : P*spin (x (R+1)) 0*spin (x (R+1)) 1-spin (x (R+1)) 1*(P*spin (x (R+1)) 0)=
      (2*Complex.I) • (P*spin (x (R+1)) 2) := by
    rw [←mul_assoc,←cP.eq,mul_assoc,mul_assoc,←mul_sub,hb,mul_smul_comm]
  rw [frontier,←hPd,e,norm_smul,CStarRing.norm_of_mem_unitary hu,mul_one,norm_mul,
    Complex.norm_two,Complex.norm_I,mul_one]

end Words

variable {n : ℕ}

section Cuts

/-- First site of a term of the chain. -/
def labelLo : PathLabel n → ℕ
  | .inl (x,_) => x.val
  | .inr (e,_) => e.val

/-- Last site of a term of the chain. -/
def labelHi : PathLabel n → ℕ
  | .inl (x,_) => x.val
  | .inr (e,_) => e.val+1

/-- Terms acting on the sites up to c. -/
def Behind (c : ℕ) (l : PathLabel n) : Prop := labelHi l ≤ c

/-- Terms across the cut between the sites c and c+1. -/
def Across (c : ℕ) (l : PathLabel n) : Prop := labelLo l ≤ c ∧ c < labelHi l

/-- Terms acting on the sites beyond c. -/
def Ahead (c : ℕ) (l : PathLabel n) : Prop := c < labelLo l

theorem labelLo_le_hi (l : PathLabel n) : labelLo l ≤ labelHi l := by
  rcases l with ⟨x,a⟩ | ⟨e,ab⟩
  · exact le_rfl
  · exact Nat.le_succ _

theorem labelHi_le (l : PathLabel n) : labelHi l ≤ labelLo l+1 := by
  rcases l with ⟨x,a⟩ | ⟨e,ab⟩
  · exact Nat.le_succ _
  · exact le_rfl

/-- A term is the identity before its first and after its last site. -/
theorem pathWord_none (l : PathLabel n) (i : Fin (n+2))
    (h : i.val < labelLo l ∨ labelHi l < i.val) : pathWord l i=none := by
  rcases l with ⟨j,a⟩ | ⟨e,ab⟩
  · have hne : i ≠ j := fun he => by
      rw [he] at h
      change j.val < j.val ∨ j.val < j.val at h
      omega
    simp [pathWord,onsiteWord,hne]
  · change i.val < e.val ∨ e.val+1 < i.val at h
    have h₁ : i ≠ e.castSucc := fun he => by
      have hh : i.val=e.val := by rw [he,Fin.val_castSucc]
      omega
    have h₂ : i ≠ e.succ := fun he => by
      have hh : i.val=e.val+1 := by rw [he,Fin.val_succ]
      omega
    simp [pathWord,couplingWord,h₁,h₂]

/-- The sites up to c. -/
def sitesUpTo (c : ℕ) : Finset (Fin (n+2)) := univ.filter fun i => i.val ≤ c

theorem mem_sitesUpTo {c : ℕ} {i : Fin (n+2)} : i ∈ sitesUpTo c ↔ i.val ≤ c := by
  rw [sitesUpTo,mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

theorem sitesUpTo_mono {c d : ℕ} (h : c ≤ d) : sitesUpTo (n := n) c ⊆ sitesUpTo d :=
  fun _ hi => mem_sitesUpTo.mpr ((mem_sitesUpTo.mp hi).trans h)

/-- **The three parts of the chain at a cut.** -/
theorem cut_split (v : PathShell n) (c : ℕ) :
    pathHamiltonian v=pathHamiltonian (restricted (Behind c) v)+
      pathHamiltonian (restricted (Across c) v)+pathHamiltonian (restricted (Ahead c) v) := by
  classical
  simp only [pathHamiltonian_eq_sum,←sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  have hlh := labelLo_le_hi l
  by_cases h1 : labelHi l ≤ c
  · have h2 : ¬Across c l := fun h => absurd h.2 (by omega)
    have h3 : ¬Ahead c l := fun h => by
      change c < labelLo l at h
      omega
    rw [restricted_eq (P := Behind c) v h1,restricted_zero (P := Across c) v h2,
      restricted_zero (P := Ahead c) v h3,Complex.ofReal_zero,zero_smul,add_zero,add_zero]
  · by_cases h2 : labelLo l ≤ c
    · have h3 : ¬Ahead c l := fun h => by
        change c < labelLo l at h
        omega
      rw [restricted_zero (P := Behind c) v h1,restricted_eq (P := Across c) v ⟨h2,by omega⟩,
        restricted_zero (P := Ahead c) v h3,Complex.ofReal_zero,zero_smul,add_zero,zero_add]
    · have h3 : ¬Across c l := fun h => h2 h.1
      rw [restricted_zero (P := Behind c) v h1,restricted_zero (P := Across c) v h3,
        restricted_eq (P := Ahead c) v (show c < labelLo l by omega),Complex.ofReal_zero,
        zero_smul,zero_add,zero_add]

theorem behind_supported (v : PathShell n) (c : ℕ) :
    IsSiteSupported (sitesUpTo c) (pathHamiltonian (restricted (Behind c) v)) :=
  restricted_supported _ _ v fun l hl i hi => pathWord_none l i (Or.inr (by
    have h : ¬i.val ≤ c := fun h => hi (mem_sitesUpTo.mpr h)
    have hl' : labelHi l ≤ c := hl
    omega))

theorem across_supported (v : PathShell n) (c : ℕ) :
    IsSiteSupported (sitesUpTo (c+1)) (pathHamiltonian (restricted (Across c) v)) :=
  restricted_supported _ _ v fun l hl i hi => pathWord_none l i (Or.inr (by
    have h : ¬i.val ≤ c+1 := fun h => hi (mem_sitesUpTo.mpr h)
    have h1 : labelLo l ≤ c := hl.1
    have h2 := labelHi_le l
    omega))

theorem ahead_supported (v : PathShell n) (c : ℕ) :
    IsSiteSupported (sitesUpTo c)ᶜ (pathHamiltonian (restricted (Ahead c) v)) :=
  restricted_supported _ _ v fun l hl i hi => pathWord_none l i (Or.inl (by
    have h : i.val ≤ c := by
      by_contra hc
      exact hi (mem_compl.mpr fun hm => hc (mem_sitesUpTo.mp hm))
    have hl' : c < labelLo l := hl
    omega))

private theorem bracket_supported {S : Finset (Fin (n+2))} {b y : Reg (n+2)}
    (hb : IsSiteSupported S b) (hy : IsSiteSupported S y) :
    IsSiteSupported S (bracketStep b y) := by
  rw [bracketStep,sub_eq_add_neg]
  exact (hy.matrix_mul hb).add (hb.matrix_mul hy).neg

/-- **The cuts to the right of a site form a frontier.** -/
theorem window_isFrontier (v : PathShell n) (s : Fin (n+2)) {R : ℕ} (hs : s.val+R+1 ≤ n+1) :
    IsFrontier R ((-Complex.I) • pathHamiltonian v)
      (fun k => (-Complex.I) • pathHamiltonian (restricted (Across (s.val+k)) v))
      (fun k => (-Complex.I) • pathHamiltonian (restricted (Ahead (s.val+k)) v))
      (fun (k : ℕ) (y : Reg (n+2)) => IsSiteSupported (sitesUpTo (s.val+k)) y)
      (probe s 0) (probe (shift s (R+1)) 1) where
  zero k := IsSiteSupported.zero _
  add k y z hy hz := hy.add hz
  start := (probe_supported s 0).mono fun i hi => mem_sitesUpTo.mpr (by
    rw [mem_singleton.mp hi]
    omega)
  stay k hk y hy := by
    have e : (-Complex.I) • pathHamiltonian v-
        (-Complex.I) • pathHamiltonian (restricted (Across (s.val+k)) v)-
        (-Complex.I) • pathHamiltonian (restricted (Ahead (s.val+k)) v)=
          (-Complex.I) • pathHamiltonian (restricted (Behind (s.val+k)) v) := by
      rw [cut_split v (s.val+k),smul_add,smul_add]
      abel
    have h := bracket_supported ((behind_supported v (s.val+k)).complex_smul (-Complex.I)) hy
    rw [←e] at h
    exact h
  step k hk y hy := by
    change IsSiteSupported (sitesUpTo (s.val+k+1))
      (bracketStep ((-Complex.I) • pathHamiltonian (restricted (Across (s.val+k)) v)) y)
    exact bracket_supported ((across_supported v (s.val+k)).complex_smul (-Complex.I))
      (hy.mono (sitesUpTo_mono (Nat.le_succ _)))
  far k hk y hy := sub_eq_zero.mpr (commute_of_isSiteSupported_disjoint disjoint_compl_right hy
    ((ahead_supported v (s.val+k)).complex_smul (-Complex.I))).eq
  blind k hk y hy := (commute_of_isSiteSupported_disjoint
    (Finset.disjoint_singleton_right.mpr fun hmem => by
      have h := mem_sitesUpTo.mp hmem
      rw [shift_val (by omega)] at h
      omega) hy (probe_supported _ _)).eq

end Cuts

section Reference

/-- Across a cut of the reference chain there is one bond. -/
theorem across_refShell (s : Fin (n+2)) {R k : ℕ} (hk : k ≤ R) (hs : s.val+R+1 ≤ n+1) :
    pathHamiltonian (restricted (Across (s.val+k)) (refShell s R))=pathBond (shift s) k := by
  classical
  have hval := bondAt_val (s := s) (j := k) (by omega)
  have hA0 : Across (s.val+k) (Sum.inr (bondAt s k,((1:Fin 3),(0:Fin 3))) : PathLabel n) :=
    ⟨hval.le,by
      change s.val+k < (bondAt s k).val+1
      omega⟩
  rw [pathHamiltonian_eq_sum,
    Finset.sum_eq_single (Sum.inr (bondAt s k,((1:Fin 3),(0:Fin 3))) : PathLabel n)]
  · rw [restricted_eq (P := Across (s.val+k)) _ hA0,refShell_inr,
      if_pos ⟨rfl,by omega,by omega⟩,Complex.ofReal_one,one_smul,pathBond,
      ←bondAt_castSucc (s := s) (j := k) (by omega),←bondAt_succ (s := s) (j := k) (by omega)]
    exact spin_pair (fun h => by
      have := congrArg Fin.val h
      simp at this) 1 0
  · intro l _ hl
    have h0 : restricted (Across (s.val+k)) (refShell s R) l=0 := by
      by_cases hA : Across (s.val+k) l
      · rw [restricted_eq (P := Across (s.val+k)) _ hA]
        rcases l with x | ⟨e,ab⟩
        · rfl
        · rw [refShell_inr]
          refine if_neg fun ⟨h1,h2,h3⟩ => hl ?_
          have h4 : e.val ≤ s.val+k := hA.1
          have h5 : s.val+k < e.val+1 := hA.2
          have he : bondAt s k=e := Fin.ext (by
            rw [hval]
            omega)
          rw [←he,h1]
      · exact restricted_zero _ hA
    rw [h0,Complex.ofReal_zero,zero_smul]
  · intro h
    exact absurd (mem_univ _) h

/-- At most nine terms cross a cut. -/
theorem across_card (c : ℕ) [DecidablePred fun l : PathLabel n => Across c l] :
    (univ.filter fun l : PathLabel n => Across c l).card ≤ 9 := by
  classical
  have hsub : (univ.filter fun l : PathLabel n => Across c l) ⊆
      (univ : Finset (Fin 3 × Fin 3)).image fun ab =>
        (Sum.inr ((⟨min c n,by omega⟩ : Fin (n+1)),ab) : PathLabel n) := by
    intro l hl
    have hA := (mem_filter.mp hl).2
    rcases l with ⟨x,a⟩ | ⟨e,ab⟩
    · have h1 : x.val ≤ c := hA.1
      have h2 : c < x.val := hA.2
      exact absurd h2 (by omega)
    · have h1 : e.val ≤ c := hA.1
      have h2 : c < e.val+1 := hA.2
      refine mem_image.mpr ⟨ab,mem_univ _,?_⟩
      have he : (⟨min c n,by omega⟩ : Fin (n+1))=e := Fin.ext (by
        have := e.isLt
        change min c n=e.val
        omega)
      rw [he]
  calc _ ≤ ((univ : Finset (Fin 3 × Fin 3)).image fun ab =>
        (Sum.inr ((⟨min c n,by omega⟩ : Fin (n+1)),ab) : PathLabel n)).card := card_le_card hsub
    _ ≤ (univ : Finset (Fin 3 × Fin 3)).card := card_image_le
    _ = 9 := by rw [card_univ,Fintype.card_prod,Fintype.card_fin]

/-- The couplings of the terms meeting the sites within p steps of s. -/
def coreShell (w : PathShell n) (s : Fin (n+2)) (p : ℕ) : PathShell n :=
  w-pathShellOnSites (probeCore s p)ᶜ w

theorem pathHamiltonian_coreShell (w : PathShell n) (s : Fin (n+2)) (p : ℕ) :
    pathHamiltonian (coreShell w s p)=coreHamiltonian w s p := by
  rw [coreShell,show pathHamiltonian (w-pathShellOnSites (probeCore s p)ᶜ w)=
    pathHamiltonian w-pathHamiltonian (pathShellOnSites (probeCore s p)ᶜ w) from
      (pathHamiltonianLM n).map_sub _ _,
    ←pathHamiltonianOnSites_eq_pathHamiltonian_pathShellOnSites]
  rfl

theorem coreShell_of_incident (w : PathShell n) {s : Fin (n+2)} {p : ℕ} {l : PathLabel n}
    (hl : l ∈ (probeCore s p).biUnion pathIncidentLabels) : coreShell w s p l=w l := by
  classical
  obtain ⟨x,hx,hxl⟩ := mem_biUnion.mp hl
  have hinc : pathIncident x l := by
    unfold pathIncidentLabels at hxl
    exact (mem_filter.mp hxl).2
  have hns : ¬PathWordSupportedIn (probeCore s p)ᶜ l := fun hsup =>
    pathWord_ne_none_of_incident hinc (hsup x (by simpa using hx))
  have h0 : pathShellOnSites (probeCore s p)ᶜ w l=0 := if_neg hns
  rw [coreShell,PiLp.sub_apply,h0,sub_zero]

/-- The terms across the first cuts to the right of s meet the core of s. -/
theorem across_mem_incident (s : Fin (n+2)) {p k : ℕ} (hkp : k ≤ p) {l : PathLabel n}
    (hl : Across (s.val+k) l) : l ∈ (probeCore s p).biUnion pathIncidentLabels := by
  classical
  rcases l with ⟨x,a⟩ | ⟨e,ab⟩
  · have h1 : x.val ≤ s.val+k := hl.1
    have h2 : s.val+k < x.val := hl.2
    exact absurd h2 (by omega)
  · have h1 : e.val ≤ s.val+k := hl.1
    have h2 : s.val+k < e.val+1 := hl.2
    have hlt := e.isLt
    have he : e.castSucc=shift s k := Fin.ext (by
      rw [Fin.val_castSucc,shift_val (by omega)]
      omega)
    refine mem_biUnion.mpr ⟨shift s k,
      probeCore_mono s hkp (shift_mem_probeCore s k (by omega)),?_⟩
    unfold pathIncidentLabels
    exact mem_filter.mpr ⟨mem_univ _,Or.inl he⟩

/-- **Accuracy of a cut.** If the couplings near s are within η of the
reference, the terms across the cut k steps to the right of s are within 9η
of the bond σ¹_{s+k} σ⁰_{s+k+1}. -/
theorem across_close (w : PathShell n) (s : Fin (n+2)) {R p k : ℕ} (hk : k ≤ R) (hkp : k ≤ p)
    (hs : s.val+R+1 ≤ n+1) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ l ∈ (probeCore s p).biUnion pathIncidentLabels, |w l-refShell s R l| ≤ η) :
    ‖pathHamiltonian (restricted (Across (s.val+k)) (coreShell w s p))-pathBond (shift s) k‖ ≤
      9*η := by
  classical
  rw [←across_refShell s hk hs]
  have hterm : ∀ l : PathLabel n, |restricted (Across (s.val+k)) (coreShell w s p) l-
      restricted (Across (s.val+k)) (refShell s R) l| ≤
        if Across (s.val+k) l then η else 0 := fun l => by
    by_cases hA : Across (s.val+k) l
    · have hmem := across_mem_incident s hkp hA
      rw [if_pos hA,restricted_eq (P := Across (s.val+k)) _ hA,
        restricted_eq (P := Across (s.val+k)) _ hA,coreShell_of_incident w hmem]
      exact h l hmem
    · rw [if_neg hA,restricted_zero (P := Across (s.val+k)) _ hA,
        restricted_zero (P := Across (s.val+k)) _ hA,sub_zero,abs_zero]
  have e : pathHamiltonian (restricted (Across (s.val+k)) (coreShell w s p))-
      pathHamiltonian (restricted (Across (s.val+k)) (refShell s R))=
        ∑ l : PathLabel n, (((restricted (Across (s.val+k)) (coreShell w s p) l-
          restricted (Across (s.val+k)) (refShell s R) l : ℝ)) : ℂ) •
            finitePauliMatrix (pathWord l) := by
    rw [pathHamiltonian_eq_sum,pathHamiltonian_eq_sum,←sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [Complex.ofReal_sub,sub_smul]
  rw [e]
  calc _ ≤ ∑ l : PathLabel n, |restricted (Across (s.val+k)) (coreShell w s p) l-
          restricted (Across (s.val+k)) (refShell s R) l| := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
        rw [norm_smul,norm_finitePauliMatrix,mul_one,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ∑ l : PathLabel n, (if Across (s.val+k) l then η else 0) :=
        sum_le_sum fun l _ => hterm l
    _ = ((univ.filter fun l : PathLabel n => Across (s.val+k) l).card:ℝ)*η := by
        rw [←sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ 9*η := mul_le_mul_of_nonneg_right (by exact_mod_cast across_card (s.val+k)) hη

end Reference

section Signal

/-- **Signal at the front of a window.** If the terms across the cuts k ≤ R
to the right of s are within δ of the bonds of the path, the evolved σ⁰_s
fails to commute with σ¹_{s+R+1} by its leading Taylor term up to the
relative errors 2(R+1)(1+δ)^(R+1) δ and (1+δ)^(R+1) (e^{2(M+1+δ)t} - 1). -/
theorem window_tail_signal (v : PathShell n) (s : Fin (n+2)) {R : ℕ} (hs : s.val+R+1 ≤ n+1)
    {M δ t : ℝ} (ht : 0 ≤ t) (hM : ‖pathHamiltonian v‖ ≤ M)
    (hbond : ∀ k, k ≤ R →
      ‖pathHamiltonian (restricted (Across (s.val+k)) v)-pathBond (shift s) k‖ ≤ δ) :
    t^(R+1)/((R+1).factorial:ℝ)*(2^(R+2)-4*((R:ℝ)+1)*(2*(1+δ))^(R+1)*δ)-
        2*((2*(1+δ)*t)^(R+1)/((R+1).factorial:ℝ)*(Real.exp (2*(M+(1+δ))*t)-1)) ≤
      ‖transported ((-Complex.I) • pathHamiltonian v) t (probe s 0)*probe (shift s (R+1)) 1-
        probe (shift s (R+1)) 1*
          transported ((-Complex.I) • pathHamiltonian v) t (probe s 0)‖ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hbond 0 (Nat.zero_le R))
  have hF := window_isFrontier v s hs
  obtain ⟨adv,hadv⟩ : ∃ adv : ℕ → Reg (n+2), adv=fun k =>
      (-Complex.I) • pathHamiltonian (restricted (Across (s.val+k)) v) := ⟨_,rfl⟩
  obtain ⟨adv',hadv'⟩ : ∃ adv' : ℕ → Reg (n+2), adv'=fun k =>
      (-Complex.I) • pathBond (shift s) k := ⟨_,rfl⟩
  rw [←hadv] at hF
  have hadvk : ∀ k, adv k=(-Complex.I) • pathHamiltonian (restricted (Across (s.val+k)) v) :=
    fun k => by rw [hadv]
  have hadvk' : ∀ k, adv' k=(-Complex.I) • pathBond (shift s) k := fun k => by rw [hadv']
  have hI : ∀ y : Reg (n+2), ‖(-Complex.I) • y‖=‖y‖ := fun y => by
    rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
  have hd : ∀ k, k ≤ R → ‖adv k-adv' k‖ ≤ δ := fun k hk => by
    rw [hadvk,hadvk',←smul_sub,hI]
    exact hbond k hk
  have hb1 : ∀ k, ‖adv' k‖ ≤ 1 := fun k => by
    rw [hadvk',hI]
    exact (CStarRing.norm_of_mem_unitary
      (mul_mem (spin_mem_unitary (shift s k) 1) (spin_mem_unitary (shift s (k+1)) 0))).le
  have hβ : ∀ k, k ≤ R → ‖adv k‖ ≤ 1+δ := fun k hk => by
    have h := norm_add_le (adv' k) (adv k-adv' k)
    rw [add_sub_cancel] at h
    linarith only [h,hb1 k,hd k hk]
  have hskew : (-Complex.I) • pathHamiltonian v ∈ skewAdjoint (Reg (n+2)) :=
    skew_of_selfAdjoint (isSelfAdjoint_pathHamiltonian v)
  have hMa : ‖(-Complex.I) • pathHamiltonian v‖ ≤ M := by
    rw [hI]
    exact hM
  have href : advance adv' (probe s 0) (R+1)=(2:ℂ)^(R+1) • frontier (shift s) (R+1) := by
    have h := advance_bonds (shift_injOn hs) (R+1) le_rfl
    rw [shift_zero] at h
    rw [hadv']
    exact h
  have hfront : ‖frontier (shift s) (R+1)*probe (shift s (R+1)) 1-
      probe (shift s (R+1)) 1*frontier (shift s) (R+1)‖=2 :=
    frontier_end_commutator (shift_injOn hs)
  obtain ⟨q,hq⟩ : ∃ q : Reg (n+2), q=probe (shift s (R+1)) 1 := ⟨_,rfl⟩
  rw [←hq] at hF hfront ⊢
  have hq1 : ‖q‖ ≤ 1 := by rw [hq,norm_probe]
  have hsig := hF.signal_ge hskew hMa hβ hq1 ht
  rw [norm_probe,mul_one] at hsig
  -- comparison with the path of bonds
  have hΔ := advance_sub_le adv adv' (probe s 0) (β := 1+δ) (δ := δ) (by linarith only [hδ0])
    (R+1) (fun k hk => hβ k (by omega)) (fun k _ => (hb1 k).trans (by linarith only [hδ0]))
    (fun k hk => hd k (by omega))
  rw [norm_probe,mul_one] at hΔ
  push_cast at hΔ
  obtain ⟨N,hN⟩ : ∃ N : Reg (n+2), N=advance adv (probe s 0) (R+1) := ⟨_,rfl⟩
  obtain ⟨N',hN'⟩ : ∃ N' : Reg (n+2), N'=advance adv' (probe s 0) (R+1) := ⟨_,rfl⟩
  rw [←hN] at hsig
  rw [←hN,←hN'] at hΔ
  have hN'n : ‖N'*q-q*N'‖=2^(R+2) := by
    rw [hN',href,smul_mul_assoc,mul_smul_comm,←smul_sub,norm_smul,hfront,norm_pow,
      Complex.norm_two]
    ring
  have hmain : 2^(R+2)-2*(((R:ℝ)+1)*(2*(1+δ))^(R+1)*(2*δ)) ≤ ‖N*q-q*N‖ := by
    have e : N'*q-q*N'=(N*q-q*N)-((N-N')*q-q*(N-N')) := by noncomm_ring
    have h1 := norm_sub_le (N*q-q*N) ((N-N')*q-q*(N-N'))
    rw [←e,hN'n] at h1
    have h2 := comm_norm (N-N') q hq1
    linarith only [h1,h2,hΔ]
  have h5 := mul_le_mul_of_nonneg_left hmain
    (by positivity : (0:ℝ) ≤ t^(R+1)/((R+1).factorial:ℝ))
  linarith only [hsig,h5]

/-- **Tail of the light cone in a window.** If the couplings near s are
within η of the reference chain of R'+1 bonds, the probe evolved by the terms
meeting the sites within p steps of s has the signal of the path at every
distance R+1 ≤ R'+1, up to the relative errors of accuracy 9η. -/
theorem localProbe_tail_signal (w : PathShell n) (s : Fin (n+2)) {R R' p : ℕ} (hR : R ≤ R')
    (hRp : R ≤ p) (hs : s.val+R'+1 ≤ n+1) {M η t : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η)
    (hM : ‖coreHamiltonian w s p‖ ≤ M)
    (h : ∀ l ∈ (probeCore s p).biUnion pathIncidentLabels, |w l-refShell s R' l| ≤ η) :
    t^(R+1)/((R+1).factorial:ℝ)*(2^(R+2)-4*((R:ℝ)+1)*(2*(1+9*η))^(R+1)*(9*η))-
        2*((2*(1+9*η)*t)^(R+1)/((R+1).factorial:ℝ)*(Real.exp (2*(M+(1+9*η))*t)-1)) ≤
      ‖localProbe w s 0 p t*probe (shift s (R+1)) 1-
        probe (shift s (R+1)) 1*localProbe w s 0 p t‖ := by
  have hflow : localProbe w s 0 p t=
      transported ((-Complex.I) • pathHamiltonian (coreShell w s p)) t (probe s 0) := by
    rw [pathHamiltonian_coreShell,transported_probe _ _ (coreHamiltonian_selfAdjoint w s p)]
    rfl
  rw [hflow]
  refine window_tail_signal (coreShell w s p) s (by omega) ht (by
    rw [pathHamiltonian_coreShell]
    exact hM) fun k hk => ?_
  exact across_close w s (hk.trans hR) (hk.trans hRp) hs hη h

end Signal

#print axioms window_tail_signal
#print axioms localProbe_tail_signal
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
