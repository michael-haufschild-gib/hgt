import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeCeiling.DecoupledSpread
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeCeiling.ThreeLayers
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EigenlineSignals.AnalyticSignal

/-!
# Fits of spread O(w) by three layers of block evolutions

Mark the sites jw, of type A for j even and C for j odd; the sites between
two marks form the buffers B. Let H_b be the chain without the bonds meeting
a mark, H_p = H_b + (bonds meeting A), H_c = H_b + (bonds meeting C). The
three evolutions decouple into blocks: H_p between consecutive C marks, H_b
between consecutive marks, H_c between consecutive A marks. Hence

  V = e^{-itH_p} e^{itH_b} e^{-itH_c}

has spread at most 5w. The three-layer estimate bounds ‖U_t - V‖ by t² times
the commutators of the bonds at the two ends of a buffer through the
evolution under H_b; by the Lieb–Robinson bound of the chain each is at most
2(18M)^w σ^(w-2)/(w-2)! when all couplings are at most M in modulus, and the
bonds at the ends of different buffers commute at all times (a vanishing cut
lies between them). With at most 2(n+2) adjacent pairs:

  ‖U_t - V‖ ≤ 4 (n+2) (18 M t)^w / (w-2)!.
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites LocalPatches SpanningDensity.BondTransfer
  Dephasing.GappedSpin.CentralCut
open private transported_probe from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.CorrectedReporter
open private skew_of_selfAdjoint from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NonFolding.ProbeWindows
open private restricted_supported from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.PacketSplit
open NormedSpace
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
local instance instCStarRegBlockFit (N : ℕ) : CStarAlgebra (Reg N) where

variable {n : ℕ}

section Marks

/-- Marks of type A: the sites jw with j even. -/
def IsA (w j : ℕ) : Prop := j % w=0 ∧ (j/w) % 2=0

/-- Marks of type C: the sites jw with j odd. -/
def IsC (w j : ℕ) : Prop := j % w=0 ∧ (j/w) % 2=1

/-- Bonds meeting a mark of type A. -/
def ABond (w : ℕ) (l : PathLabel n) : Prop :=
  labelLo l < labelHi l ∧ (IsA w (labelLo l) ∨ IsA w (labelHi l))

/-- Bonds meeting a mark of type C. -/
def CBond (w : ℕ) (l : PathLabel n) : Prop :=
  labelLo l < labelHi l ∧ (IsC w (labelLo l) ∨ IsC w (labelHi l))

/-- Bonds meeting the site a. -/
def BondAt (a : ℕ) (l : PathLabel n) : Prop := labelLo l < labelHi l ∧ (labelLo l=a ∨ labelHi l=a)

/-- The buffers: no bond meeting a mark. -/
def bShell (w : ℕ) (u : PathShell n) : PathShell n := restricted (fun l => ¬ABond w l ∧ ¬CBond w l) u

/-- The buffers and the marks of type A. -/
def pShell (w : ℕ) (u : PathShell n) : PathShell n := restricted (fun l => ¬CBond w l) u

/-- The buffers and the marks of type C. -/
def cShell (w : ℕ) (u : PathShell n) : PathShell n := restricted (fun l => ¬ABond w l) u

theorem marked_succ {w j : ℕ} (hw : 2 ≤ w) (h : j % w=0) : (j+1) % w ≠ 0 := by
  rw [Nat.add_mod,h,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : 1 < w)]
  exact one_ne_zero

theorem labelHi_lt (l : PathLabel n) : labelHi l < n+2 := by
  rcases l with ⟨x,a⟩ | ⟨e,ab⟩
  · exact x.isLt
  · have := e.isLt
    change e.val+1 < n+2
    omega

private theorem bond_hi {l : PathLabel n} (h : labelLo l < labelHi l) : labelHi l=labelLo l+1 := by
  have := labelHi_le l
  omega

theorem not_ABond_and_CBond {w : ℕ} (hw : 2 ≤ w) (l : PathLabel n) (hA : ABond w l)
    (hC : CBond w l) : False := by
  obtain ⟨hb,hA⟩ := hA
  obtain ⟨-,hC⟩ := hC
  have hh := bond_hi hb
  rcases hA with hA | hA <;> rcases hC with hC | hC
  · exact absurd (hA.2.symm.trans hC.2) (by norm_num)
  · exact marked_succ hw hA.1 (by rw [←hh]; exact hC.1)
  · exact marked_succ hw hC.1 (by rw [←hh]; exact hA.1)
  · exact absurd (hA.2.symm.trans hC.2) (by norm_num)

theorem across_marked {w : ℕ} {s : ℕ} (hs : s % w=0) {l : PathLabel n} (hl : Across s l) :
    ABond w l ∨ CBond w l := by
  obtain ⟨h1,h2⟩ := hl
  have hb : labelLo l < labelHi l := by omega
  have hlo : labelLo l=s := by
    have := bond_hi hb
    omega
  rcases Nat.mod_two_eq_zero_or_one (s/w) with h | h
  · exact Or.inl ⟨hb,Or.inl ⟨by rw [hlo]; exact hs,by rw [hlo]; exact h⟩⟩
  · exact Or.inr ⟨hb,Or.inl ⟨by rw [hlo]; exact hs,by rw [hlo]; exact h⟩⟩

theorem abs_restricted_le (P : PathLabel n → Prop) (u : PathShell n) (l : PathLabel n) :
    |restricted P u l| ≤ |u l| := by
  by_cases h : P l
  · rw [restricted_eq _ h]
  · rw [restricted_zero _ h,abs_zero]
    exact abs_nonneg _

/-- The buffers do not cross a mark. -/
theorem bShell_across_marked {w : ℕ} (u : PathShell n) {s : ℕ} (hs : s % w=0) :
    ‖pathHamiltonian (restricted (Across s) (bShell w u))‖=0 := by
  classical
  apply le_antisymm _ (norm_nonneg _)
  have h := norm_restricted_le (Across s) (bShell w u) (M := 0) fun l hl => by
    rw [bShell,restricted_zero _ (fun h => (across_marked hs hl).elim h.1 h.2),abs_zero]
  rwa [mul_zero] at h

theorem bondAt_left (u : PathShell n) (a : ℕ) :
    IsSiteSupported (sitesUpTo (a+1)) (pathHamiltonian (restricted (BondAt a) u)) :=
  restricted_supported _ _ u fun l hl i hi => pathWord_none l i (Or.inr (by
    have h : ¬i.val ≤ a+1 := fun h => hi (mem_sitesUpTo.mpr h)
    have := bond_hi hl.1
    rcases hl.2 with h' | h' <;> omega))

theorem bondAt_right (u : PathShell n) {a : ℕ} (ha : 2 ≤ a) :
    IsSiteSupported (sitesUpTo (a-2))ᶜ (pathHamiltonian (restricted (BondAt a) u)) :=
  restricted_supported _ _ u fun l hl i hi => pathWord_none l i (Or.inl (by
    have h : i.val ≤ a-2 := by
      by_contra hc
      exact hi (mem_compl.mpr fun hm => hc (mem_sitesUpTo.mp hm))
    have := bond_hi hl.1
    rcases hl.2 with h' | h' <;> omega))

theorem bondAt_norm (u : PathShell n) (a : ℕ) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ l, |u l| ≤ M) :
    ‖pathHamiltonian (restricted (BondAt a) u)‖ ≤ 18*M := by
  classical
  have hcard : (univ.filter (BondAt (n := n) a)).card ≤ 18 := by
    have hsub : univ.filter (BondAt (n := n) a) ⊆
        univ.filter (fun l : PathLabel n => Across (a-1) l) ∪
          univ.filter (fun l : PathLabel n => Across a l) := by
      intro l hl
      have hl' := (mem_filter.mp hl).2
      have hh := bond_hi hl'.1
      rcases hl'.2 with h | h
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,⟨by omega,by omega⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,⟨by omega,by omega⟩⟩)
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ 9+9 := add_le_add (across_card _) (across_card _)
  exact (norm_restricted_le _ u fun l _ => hu l).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM)

end Marks

section Pairs

/-- **Two bonds at marks, through the buffers.** The bond at the mark x0,
evolved under the buffers for the time s, against the bond at the mark
y0 > x0: at most 2(18M)^w |s|^(w-2)/(w-2)! for consecutive marks, zero
otherwise. -/
theorem pair_bound (u : PathShell n) {w : ℕ} (hw : 3 ≤ w) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ l, |u l| ≤ M) {x0 y0 : ℕ} (hx0 : x0 % w=0) (hy0 : y0 % w=0) (hxy : x0 < y0)
    {z q : Reg (n+2)} (hz : IsSiteSupported (sitesUpTo (x0+1)) z)
    (hq : IsSiteSupported (sitesUpTo (y0-2))ᶜ q) (hzn : ‖z‖ ≤ 18*M) (hqn : ‖q‖ ≤ 18*M) (s : ℝ) :
    ‖star (unitaryEvolution (pathHamiltonian (bShell w u)) s)*z*
        unitaryEvolution (pathHamiltonian (bShell w u)) s*q-
      q*(star (unitaryEvolution (pathHamiltonian (bShell w u)) s)*z*
        unitaryEvolution (pathHamiltonian (bShell w u)) s)‖ ≤
      if y0=x0+w then 2*(18*M)^w*(|s|^(w-2)/((w-2).factorial:ℝ)) else 0 := by
  obtain ⟨p,hp⟩ : ∃ p, x0=w*p := ⟨x0/w,(Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx0)).symm⟩
  obtain ⟨r,hr⟩ : ∃ r, y0=w*r := ⟨y0/w,(Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hy0)).symm⟩
  have hpr : p < r := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_left w h
    omega
  have hgap : x0+w ≤ y0 := by
    have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hpr)
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨R,hR⟩ : ∃ R, R=y0-x0-3 := ⟨_,rfl⟩
  have hcut : x0+1+R=y0-2 := by omega
  have h := chain_commutator_le_abs (bShell w u) (x0+1) R hz (by rw [hcut]; exact hq) s
  have hβ (k : ℕ) : 0 ≤ 2*‖pathHamiltonian (restricted (Across (x0+1+k)) (bShell w u))‖ := by
    positivity
  have hF : 0 ≤ |s|^(w-2)/((w-2).factorial:ℝ) := by positivity
  have h18 : 0 ≤ 18*M := by linarith only [hM]
  split_ifs with hadj
  · have hRw : R+1=w-2 := by omega
    rw [hRw] at h
    have hprod : ∏ k ∈ range (w-2),
        2*‖pathHamiltonian (restricted (Across (x0+1+k)) (bShell w u))‖ ≤ (18*M)^(w-2) := by
      calc _ ≤ ∏ _k ∈ range (w-2), 18*M := prod_le_prod (fun k _ => hβ k) (fun k _ => by
            have := across_norm_le (bShell w u) (x0+1+k) hM
              (fun l => (abs_restricted_le _ u l).trans (hu l))
            linarith only [this])
        _ = (18*M)^(w-2) := by rw [prod_const,card_range]
    have e : (18*M)^w=(18*M)*(18*M)*(18*M)^(w-2) := by
      rw [←pow_two,←pow_add]
      congr 1
      omega
    refine h.trans ?_
    rw [e]
    have h1 : 2*‖z‖*‖q‖ ≤ 2*(18*M)*(18*M) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hzn (by norm_num)) hqn (norm_nonneg _)
        (mul_nonneg (by norm_num) h18)
    have h2 := mul_le_mul_of_nonneg_right hprod hF
    calc _ ≤ 2*(18*M)*(18*M)*((18*M)^(w-2)*(|s|^(w-2)/((w-2).factorial:ℝ))) :=
          mul_le_mul h1 h2 (mul_nonneg (prod_nonneg fun k _ => hβ k) hF)
            (mul_nonneg (mul_nonneg (by norm_num) h18) h18)
      _ = _ := by ring
  · have hgap2 : x0+2*w ≤ y0 := by
      have hr' : p+2 ≤ r := by
        by_contra hc
        have hr1 : r=p+1 := by omega
        apply hadj
        rw [hr,hp,hr1,Nat.mul_succ]
      have := Nat.mul_le_mul_left w hr'
      rw [Nat.mul_add] at this
      omega
    have hk : w-1 ∈ range (R+1) := mem_range.mpr (by omega)
    have hs : (x0+1+(w-1)) % w=0 := by
      rw [show x0+1+(w-1)=x0+w by omega,Nat.add_mod_right]
      exact hx0
    have hzero : ∏ k ∈ range (R+1),
        2*‖pathHamiltonian (restricted (Across (x0+1+k)) (bShell w u))‖=0 :=
      prod_eq_zero hk (by rw [bShell_across_marked u hs,mul_zero])
    rw [hzero,zero_mul,mul_zero] at h
    exact h

end Pairs

section Classes

theorem div_succ_of_not_mark {w j : ℕ} (h : (j+1) % w ≠ 0) : (j+1)/w=j/w := by
  rw [Nat.succ_div,if_neg fun hd => h (Nat.mod_eq_zero_of_dvd hd),add_zero]

theorem div_succ_of_mark {w j : ℕ} (h : (j+1) % w=0) : (j+1)/w=j/w+1 := by
  rw [Nat.succ_div,if_pos (Nat.dvd_of_mod_eq_zero h)]

/-- Sites at most one cell of width w apart lie within 2w. -/
theorem le_of_cells {w i j : ℕ} (hw : 0 < w) (h : j/w ≤ i/w+1) : j ≤ i+2*w := by
  have h1 := Nat.div_add_mod j w
  have h2 := Nat.div_add_mod i w
  have h3 := Nat.mod_lt j hw
  have h4 := Nat.mul_le_mul_left w h
  rw [Nat.mul_add,mul_one] at h4
  omega

/-- A shell vanishing off P couples only sites of one class when no bond in P
crosses a class boundary. -/
private theorem shell_coupled (κ : ℕ → ℕ) (v : PathShell n) (P : PathLabel n → Prop)
    (hv : ∀ l, ¬P l → v l=0)
    (hκ : ∀ l, P l → labelLo l < labelHi l → κ (labelLo l)=κ (labelLo l+1)) :
    ∀ l, v l ≠ 0 → κ (labelLo l)=κ (labelHi l) := by
  intro l hl
  have hP : P l := by
    by_contra h
    exact hl (hv l h)
  rcases Nat.lt_or_ge (labelLo l) (labelHi l) with h | h
  · rw [bond_hi h]
    exact hκ l hP h
  · rw [le_antisymm (labelLo_le_hi l) h]

/-- The buffers couple only sites of one cell between consecutive marks. -/
theorem bShell_coupled (u : PathShell n) (w : ℕ) :
    ∀ l, bShell w u l ≠ 0 → labelLo l/w=labelHi l/w := by
  refine shell_coupled (fun j => j/w) _ (fun l => ¬ABond w l ∧ ¬CBond w l)
    (fun l h => restricted_zero (P := fun l => ¬ABond w l ∧ ¬CBond w l) u h) fun l hP hb => ?_
  show labelLo l/w=(labelLo l+1)/w
  by_cases hm : (labelLo l+1) % w=0
  · exfalso
    have hh := bond_hi hb
    rcases Nat.mod_two_eq_zero_or_one ((labelLo l+1)/w) with h | h
    · exact hP.1 ⟨hb,Or.inr (by rw [hh]; exact ⟨hm,h⟩)⟩
    · exact hP.2 ⟨hb,Or.inr (by rw [hh]; exact ⟨hm,h⟩)⟩
  · rw [div_succ_of_not_mark hm]

/-- Without the bonds at C marks only sites between consecutive C marks are
coupled. -/
theorem pShell_coupled (u : PathShell n) (w : ℕ) :
    ∀ l, pShell w u l ≠ 0 → (labelLo l/w+1)/2=(labelHi l/w+1)/2 := by
  refine shell_coupled (fun j => (j/w+1)/2) _ (fun l => ¬CBond w l)
    (fun l h => restricted_zero (P := fun l => ¬CBond w l) u h) fun l hP hb => ?_
  show (labelLo l/w+1)/2=((labelLo l+1)/w+1)/2
  by_cases hm : (labelLo l+1) % w=0
  · have hh := bond_hi hb
    have hc : ¬((labelLo l+1)/w) % 2=1 := fun h => hP ⟨hb,Or.inr (by rw [hh]; exact ⟨hm,h⟩)⟩
    rw [div_succ_of_mark hm] at hc ⊢
    omega
  · rw [div_succ_of_not_mark hm]

/-- Without the bonds at A marks only sites between consecutive A marks are
coupled. -/
theorem cShell_coupled (u : PathShell n) (w : ℕ) :
    ∀ l, cShell w u l ≠ 0 → labelLo l/w/2=labelHi l/w/2 := by
  refine shell_coupled (fun j => j/w/2) _ (fun l => ¬ABond w l)
    (fun l h => restricted_zero (P := fun l => ¬ABond w l) u h) fun l hP hb => ?_
  show labelLo l/w/2=(labelLo l+1)/w/2
  by_cases hm : (labelLo l+1) % w=0
  · have hh := bond_hi hb
    have hc : ¬((labelLo l+1)/w) % 2=0 := fun h => hP ⟨hb,Or.inr (by rw [hh]; exact ⟨hm,h⟩)⟩
    rw [div_succ_of_mark hm] at hc ⊢
    omega
  · rw [div_succ_of_not_mark hm]

theorem bClass_diam {w : ℕ} (hw : 0 < w) (i j : Fin (n+2)) (h : i.val/w=j.val/w) :
    i.val ≤ j.val+2*w := le_of_cells hw (by omega)

theorem pClass_diam {w : ℕ} (hw : 0 < w) (i j : Fin (n+2)) (h : (i.val/w+1)/2=(j.val/w+1)/2) :
    i.val ≤ j.val+2*w := le_of_cells hw (by omega)

theorem cClass_diam {w : ℕ} (hw : 0 < w) (i j : Fin (n+2)) (h : i.val/w/2=j.val/w/2) :
    i.val ≤ j.val+2*w := le_of_cells hw (by omega)

/-- The buffers decouple into the cells between consecutive marks. -/
theorem bShell_spread (u : PathShell n) {w : ℕ} (hw : 0 < w) (t : ℝ) :
    HasSpread (2*w) (unitaryEvolution (pathHamiltonian (bShell w u)) t) :=
  decoupled_spread _ (fun j => j/w) (2*w) (bClass_diam hw) (bShell_coupled u w) t

/-- Without the bonds at C marks the chain decouples into the blocks between
consecutive C marks. -/
theorem pShell_spread (u : PathShell n) {w : ℕ} (hw : 0 < w) (t : ℝ) :
    HasSpread (2*w) (unitaryEvolution (pathHamiltonian (pShell w u)) t) :=
  decoupled_spread _ (fun j => (j/w+1)/2) (2*w) (pClass_diam hw) (pShell_coupled u w) t

/-- Without the bonds at A marks the chain decouples into the blocks between
consecutive A marks. -/
theorem cShell_spread (u : PathShell n) {w : ℕ} (hw : 0 < w) (t : ℝ) :
    HasSpread (2*w) (unitaryEvolution (pathHamiltonian (cShell w u)) t) :=
  decoupled_spread _ (fun j => j/w/2) (2*w) (cClass_diam hw) (cShell_coupled u w) t

end Classes

section Splits

theorem pShell_split (u : PathShell n) {w : ℕ} (hw : 2 ≤ w) :
    pathHamiltonian (pShell w u)=
      pathHamiltonian (bShell w u)+pathHamiltonian (restricted (ABond w) u) := by
  unfold pShell bShell
  exact restricted_add u (fun l => ⟨fun h => (em (ABond w l)).elim Or.inr fun hA => Or.inl ⟨hA,h⟩,
    fun h => h.elim (·.2) fun hA hC => not_ABond_and_CBond hw l hA hC⟩) fun l h1 h2 => h1.1 h2

theorem cShell_split (u : PathShell n) {w : ℕ} (hw : 2 ≤ w) :
    pathHamiltonian (cShell w u)=
      pathHamiltonian (bShell w u)+pathHamiltonian (restricted (CBond w) u) := by
  unfold cShell bShell
  exact restricted_add u (fun l => ⟨fun h => (em (CBond w l)).elim Or.inr fun hC => Or.inl ⟨h,hC⟩,
    fun h => h.elim (·.1) fun hC hA => not_ABond_and_CBond hw l hA hC⟩) fun l h1 h2 => h1.2 h2

theorem full_split (u : PathShell n) (w : ℕ) :
    pathHamiltonian u=pathHamiltonian (pShell w u)+pathHamiltonian (restricted (CBond w) u) := by
  conv_lhs => rw [←restricted_true u]
  unfold pShell
  exact restricted_add u (fun l => ⟨fun _ => (em (CBond w l)).elim Or.inr Or.inl,fun _ => trivial⟩)
    fun l h1 h2 => h1 h2

/-- The bonds at the marks of one type, as a sum over the marks. -/
theorem marks_sum (u : PathShell n) {w : ℕ} (hw : 2 ≤ w) (T : ℕ → Prop) [DecidablePred T]
    (hT : ∀ j, T j → j % w=0) (B : PathLabel n → Prop)
    (hB : ∀ l, B l ↔ labelLo l < labelHi l ∧ (T (labelLo l) ∨ T (labelHi l))) :
    pathHamiltonian (restricted B u)=
      ∑ a ∈ (range (n+2)).filter T, pathHamiltonian (restricted (BondAt a) u) := by
  refine restricted_sum _ u ?_ ?_ ?_
  · intro l hl
    obtain ⟨hb,hT'⟩ := (hB l).mp hl
    have h1 := labelHi_lt l
    rcases hT' with h | h
    · exact ⟨labelLo l,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩,hb,Or.inl rfl⟩
    · exact ⟨labelHi l,mem_filter.mpr ⟨mem_range.mpr h1,h⟩,hb,Or.inr rfl⟩
  · intro l i hi j hj hqi hqj
    have hi' := hT i (mem_filter.mp hi).2
    have hj' := hT j (mem_filter.mp hj).2
    have hh := bond_hi hqi.1
    rcases hqi.2 with h1 | h1 <;> rcases hqj.2 with h2 | h2
    · omega
    · exact absurd (show (i+1) % w=0 by rw [show i+1=j by omega]; exact hj') (marked_succ hw hi')
    · exact absurd (show (j+1) % w=0 by rw [show j+1=i by omega]; exact hi') (marked_succ hw hj')
    · omega
  · intro i hi l hq
    have hTi := (mem_filter.mp hi).2
    refine (hB l).mpr ⟨hq.1,?_⟩
    rcases hq.2 with h | h
    · left
      rw [h]
      exact hTi
    · right
      rw [h]
      exact hTi

end Splits

section Commutators

private theorem comm_sum_le {ι κ E : Type*} [NormedRing E] (s : Finset ι) (s' : Finset κ)
    (f : ι → E) (g : κ → E) :
    ‖(∑ i ∈ s, f i)*(∑ j ∈ s', g j)-(∑ j ∈ s', g j)*(∑ i ∈ s, f i)‖ ≤
      ∑ i ∈ s, ∑ j ∈ s', ‖f i*g j-g j*f i‖ := by
  rw [sum_mul_sum,sum_mul_sum,sum_comm (s := s'),←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [←sum_sub_distrib]
  exact norm_sum_le _ _

/-- **Two bonds at marks, in either order**: the bond at x0 against the
bond at y0 evolved under the buffers. -/
theorem pair_bound_sym (u : PathShell n) {w : ℕ} (hw : 3 ≤ w) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ l, |u l| ≤ M) {x0 y0 : ℕ} (hx0 : x0 % w=0) (hy0 : y0 % w=0) (hxy : x0 ≠ y0) (s : ℝ) :
    ‖pathHamiltonian (restricted (BondAt x0) u)*
        (star (unitaryEvolution (pathHamiltonian (bShell w u)) s)*
          pathHamiltonian (restricted (BondAt y0) u)*unitaryEvolution (pathHamiltonian (bShell w u)) s)-
      (star (unitaryEvolution (pathHamiltonian (bShell w u)) s)*
          pathHamiltonian (restricted (BondAt y0) u)*unitaryEvolution (pathHamiltonian (bShell w u)) s)*
        pathHamiltonian (restricted (BondAt x0) u)‖ ≤
      if y0=x0+w ∨ x0=y0+w then 2*(18*M)^w*(|s|^(w-2)/((w-2).factorial:ℝ)) else 0 := by
  have hB : 0 ≤ 2*(18*M)^w*(|s|^(w-2)/((w-2).factorial:ℝ)) := by positivity
  have hU : unitaryEvolution (pathHamiltonian (bShell w u)) s ∈ unitary (Reg (n+2)) :=
    unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) s
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · have hp := pair_bound u hw hM hu hx0 hy0 h (bondAt_left u x0)
      (bondAt_right u (show 2 ≤ y0 by
        have : w ≤ y0 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hy0)
        omega))
      (bondAt_norm u x0 hM hu) (bondAt_norm u y0 hM hu) (-s)
    rw [EigenlineSignals.adjoint_evolution ⟨_,isSelfAdjoint_pathHamiltonian (bShell w u)⟩ s,
      star_star,abs_neg] at hp
    set U := unitaryEvolution (pathHamiltonian (bShell w u)) s
    set F := pathHamiltonian (restricted (BondAt x0) u)
    set G := pathHamiltonian (restricted (BondAt y0) u)
    have h1 : star U*U=1 := Unitary.star_mul_self_of_mem hU
    have e : F*(star U*G*U)-(star U*G*U)*F=star U*(U*F*star U*G-G*(U*F*star U))*U := by
      calc F*(star U*G*U)-(star U*G*U)*F=
            (star U*U)*F*(star U*G*U)-(star U*G*U)*F*(star U*U) := by rw [h1,one_mul,mul_one]
        _ = _ := by noncomm_ring
    rw [e,CStarRing.norm_mul_mem_unitary _ hU,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)]
    refine hp.trans ?_
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (Or.inl h2) h3
    · exact hB
    · exact le_rfl
  · have hp := pair_bound u hw hM hu hy0 hx0 h (bondAt_left u y0)
      (bondAt_right u (show 2 ≤ x0 by
        have : w ≤ x0 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hx0)
        omega))
      (bondAt_norm u y0 hM hu) (bondAt_norm u x0 hM hu) s
    rw [norm_sub_rev]
    refine hp.trans ?_
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (Or.inr h2) h3
    · exact hB
    · exact le_rfl

/-- **The commutator of the two boundaries** of all buffers: the bonds at A
marks against the bonds at C marks evolved under the buffers. Only adjacent
marks contribute, at most two for each A mark. -/
theorem marks_commutator_le (u : PathShell n) {w : ℕ} (hw : 3 ≤ w) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ l, |u l| ≤ M) (s : ℝ) :
    ‖pathHamiltonian (restricted (ABond w) u)*
        (star (unitaryEvolution (pathHamiltonian (bShell w u)) s)*
          pathHamiltonian (restricted (CBond w) u)*unitaryEvolution (pathHamiltonian (bShell w u)) s)-
      (star (unitaryEvolution (pathHamiltonian (bShell w u)) s)*
          pathHamiltonian (restricted (CBond w) u)*unitaryEvolution (pathHamiltonian (bShell w u)) s)*
        pathHamiltonian (restricted (ABond w) u)‖ ≤
      4*((n:ℝ)+2)*((18*M)^w*(|s|^(w-2)/((w-2).factorial:ℝ))) := by
  classical
  rw [marks_sum u (by omega) (IsA w) (fun j h => h.1) (ABond w) (fun l => Iff.rfl),
    marks_sum u (by omega) (IsC w) (fun j h => h.1) (CBond w) (fun l => Iff.rfl)]
  set U := unitaryEvolution (pathHamiltonian (bShell w u)) s
  set B := 2*(18*M)^w*(|s|^(w-2)/((w-2).factorial:ℝ)) with hBdef
  have hB : 0 ≤ B := by positivity
  have hY : star U*(∑ c ∈ (range (n+2)).filter (IsC w), pathHamiltonian (restricted (BondAt c) u))*U=
      ∑ c ∈ (range (n+2)).filter (IsC w), star U*pathHamiltonian (restricted (BondAt c) u)*U := by
    rw [mul_sum,sum_mul]
  rw [hY]
  refine (comm_sum_le _ _ _ _).trans ?_
  calc _ ≤ ∑ a ∈ (range (n+2)).filter (IsA w), ∑ c ∈ (range (n+2)).filter (IsC w),
        (if c=a+w ∨ a=c+w then B else 0) := sum_le_sum fun a ha => sum_le_sum fun c hc => by
          have hA := (mem_filter.mp ha).2
          have hC := (mem_filter.mp hc).2
          exact pair_bound_sym u hw hM hu hA.1 hC.1 (fun e => by
            rw [e] at hA
            have := hA.2.symm.trans hC.2
            omega) s
    _ ≤ ∑ _a ∈ (range (n+2)).filter (IsA w), 2*B := sum_le_sum fun a _ => by
          rw [←sum_filter,sum_const,nsmul_eq_mul]
          have hsub : ((range (n+2)).filter (IsC w)).filter (fun c => c=a+w ∨ a=c+w) ⊆
              {a+w,a-w} := fun c hc => by
            rcases (mem_filter.mp hc).2 with h | h
            · exact mem_insert.mpr (Or.inl h)
            · exact mem_insert_of_mem (mem_singleton.mpr (by omega))
          have hcard := (card_le_card hsub).trans card_le_two
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
    _ ≤ ((n:ℝ)+2)*(2*B) := by
          rw [sum_const,nsmul_eq_mul]
          have h := (card_filter_le (range (n+2)) (IsA w)).trans (card_range (n+2)).le
          have h' : (((range (n+2)).filter (IsA w)).card:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast h
          exact mul_le_mul_of_nonneg_right h' (by positivity)
    _ = _ := by rw [hBdef]; ring

end Commutators

/-- **The error of the three layers.** For couplings at most M in modulus,
marks every w ≥ 3 sites and t ≥ 0,
‖U_t - e^{-itH_p} e^{itH_b} e^{-itH_c}‖ ≤ 4(n+2)(18Mt)^w/(w-2)!. -/
theorem three_layer_error (u : PathShell n) {w : ℕ} (hw : 3 ≤ w) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ l, |u l| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖unitaryEvolution (pathHamiltonian u) t-
        unitaryEvolution (pathHamiltonian (pShell w u)) t*
          unitaryEvolution (pathHamiltonian (bShell w u)) (-t)*
            unitaryEvolution (pathHamiltonian (cShell w u)) t‖ ≤
        4*((n:ℝ)+2)*(18*M*t)^w/((w-2).factorial:ℝ) := by
  have hsk (v : PathShell n) := skew_of_selfAdjoint (isSelfAdjoint_pathHamiltonian v)
  have h := three_layers_le (a := (-Complex.I) • pathHamiltonian u)
    (p := (-Complex.I) • pathHamiltonian (pShell w u))
    (b := (-Complex.I) • pathHamiltonian (bShell w u))
    (c := (-Complex.I) • pathHamiltonian (cShell w u))
    (g := (-Complex.I) • pathHamiltonian (restricted (CBond w) u)) (g' := 0)
    (f := (-Complex.I) • pathHamiltonian (restricted (ABond w) u)) (f' := 0)
    (hsk u) (hsk _) (hsk _) (hsk _)
    (by rw [full_split u w,smul_add,add_zero]) (by rw [cShell_split u (by omega),smul_add,add_zero])
    (by rw [pShell_split u (by omega),smul_add,add_zero])
    (Commute.zero_left _) (Commute.zero_left _) (Commute.zero_left _) (Commute.zero_left _) ht
    (L := 4*((n:ℝ)+2)*((18*M)^w*(t^(w-2)/((w-2).factorial:ℝ)))) (fun σ hσ hσt => by
      rw [transported_probe _ _ (isSelfAdjoint_pathHamiltonian _) σ]
      simp only [smul_mul_assoc,mul_smul_comm,smul_smul,←smul_sub,norm_smul,norm_mul,norm_neg,
        Complex.norm_I,one_mul]
      refine (marks_commutator_le u hw hM hu σ).trans ?_
      have hσ' : |σ| ≤ t := by rwa [abs_of_nonneg hσ]
      gcongr)
  have e2 : exp (t • -((-Complex.I) • pathHamiltonian (bShell w u)))=
      unitaryEvolution (pathHamiltonian (bShell w u)) (-t) := by
    show _=exp ((-t) • ((-Complex.I) • pathHamiltonian (bShell w u)))
    rw [smul_neg,←neg_smul]
  rw [e2] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_pow (18*M) t w,show t^w=t^2*t^(w-2) by rw [←pow_add,Nat.add_sub_cancel' (by omega)]]
  ring

/-- **Three-layer fit of a bounded chain.** The product of the three block
evolutions is a unitary of spread 6w within 4(n+2)(18Mt)^w/(w-2)! of U_t. -/
theorem block_fit (u : PathShell n) {w : ℕ} (hw : 3 ≤ w) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ l, |u l| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ∃ V : Reg (n+2), V ∈ unitary (Reg (n+2)) ∧ HasSpread (6*w) V ∧
      ‖unitaryEvolution (pathHamiltonian u) t-V‖ ≤
        4*((n:ℝ)+2)*(18*M*t)^w/((w-2).factorial:ℝ) := by
  have hu' (v : PathShell n) := unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian v)
  exact ⟨_,mul_mem (mul_mem (hu' _ t) (hu' _ _)) (hu' _ t),
    (((pShell_spread u (by omega) t).mul (bShell_spread u (by omega) _)).mul
      (cShell_spread u (by omega) t)).mono' (by omega),three_layer_error u hw hM hu ht⟩

#print axioms block_fit
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
