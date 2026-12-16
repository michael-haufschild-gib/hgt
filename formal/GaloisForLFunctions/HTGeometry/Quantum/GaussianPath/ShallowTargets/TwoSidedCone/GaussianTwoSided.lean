import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.TwoSidedCone.TwoSidedThreshold
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.GaussianThreshold

/-!
# Gaussian chains: unitaries of spread R fit only up to t ≍ K^(-1/R)

Cut the rows of the disorder into blocks of 6r+11 consecutive sites. A block
is in the box when its couplings are within η_r of the reference: -1 on the
letters σ¹σ⁰ of the 2r+2 bonds from the site s of row 2r+4 to y = s+2r+2, and 0
elsewhere. Then the terms of -H meeting the sites within 2r+3 steps of s, and
those meeting the sites within 2r+3 steps of y, are both within ε_r of the path
of bonds from s to y, so s is a good site of the two-sided floor. Blocks are
independent, so almost surely a fixed fraction of the blocks of a long chain
are in the box, and there is c with

  almost surely, for all large K: for 0 < t ≤ t_r with c ≤ K t^(r+1), every
  unitary V of spread r+1 has ‖exp(-itH) - zV‖ > 2/5 for all phases z.

So a unitary of spread R fits only up to t ≍ K^(-1/R).
-/

open Matrix Finset Real MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
open NonFolding UntouchedSites RepeatedGates.PhysicalBlocks.CollectiveSignals
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

section Reference
variable {n : ℕ}

/-- The site j steps to the left of c (cut off at 0). -/
def leftOf (c : Fin (n+2)) (j : ℕ) : Fin (n+2) :=
  ⟨c.val-j,lt_of_le_of_lt (Nat.sub_le _ _) c.isLt⟩

theorem leftOf_val (c : Fin (n+2)) (j : ℕ) : (leftOf c j).val=c.val-j := rfl

/-- The sites to the left of c within j steps are reached by j interaction steps. -/
theorem leftOf_mem_probeCore (c : Fin (n+2)) : ∀ j, j ≤ c.val → leftOf c j ∈ probeCore c j
  | 0, _ => by
    have e : leftOf c 0=c := Fin.ext (Nat.sub_zero _)
    rw [e]
    exact self_mem_probeCore c 0
  | j+1, h => by
    classical
    have ih := leftOf_mem_probeCore c j (by omega)
    have hlt : c.val-(j+1) < n+1 := by
      have := c.isLt
      omega
    obtain ⟨e,he⟩ : ∃ e : Fin (n+1), e.val=c.val-(j+1) := ⟨⟨c.val-(j+1),hlt⟩,rfl⟩
    have hc : e.castSucc=leftOf c (j+1) := Fin.ext (by rw [Fin.val_castSucc,he,leftOf_val])
    have hsucc : e.succ=leftOf c j := Fin.ext (by
      rw [Fin.val_succ,he,leftOf_val]
      omega)
    change leftOf c (j+1) ∈ incidentSites^[j+1] {c}
    rw [Function.iterate_succ_apply']
    refine mem_union_right _ (mem_biUnion.mpr ⟨Sum.inr (e,(0,0)),
      mem_biUnion.mpr ⟨leftOf c j,ih,?_⟩,?_⟩)
    · unfold pathIncidentLabels
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr hsucc⟩
    · exact mem_labelSupport.mpr (pathWord_ne_none_of_incident
        (show pathIncident (leftOf c (j+1)) (Sum.inr (e,(0,0))) from Or.inl hc))

/-- If every bond of the reference chain from s meets the core at c, the
truncated reference chain at c is the whole reference chain. -/
theorem coreHamiltonian_refShell_of_mem (s c : Fin (n+2)) (R p : ℕ)
    (hmem : ∀ e : Fin (n+1), s.val ≤ e.val → e.val ≤ s.val+R → e.castSucc ∈ probeCore c p) :
    coreHamiltonian (refShell s R) c p=pathHamiltonian (refShell s R) := by
  classical
  have h0 : pathHamiltonianOnSites (probeCore c p)ᶜ (refShell s R)=0 := by
    unfold pathHamiltonianOnSites
    refine Finset.sum_eq_zero fun l _ => ?_
    have hz : (if PathWordSupportedIn (probeCore c p)ᶜ l then refShell s R l else 0)=0 := by
      rcases l with x | ⟨e,ab⟩
      · rw [refShell_inl,ite_self]
      · by_cases hsup : PathWordSupportedIn (probeCore c p)ᶜ (Sum.inr (e,ab))
        · rw [if_pos hsup,refShell_inr]
          refine if_neg fun ⟨_,h2,h3⟩ => ?_
          have hnone := hsup e.castSucc (by simpa using hmem e h2 h3)
          exact pathWord_ne_none_of_incident
            (show pathIncident e.castSucc (Sum.inr (e,ab)) from Or.inl rfl) hnone
        · rw [if_neg hsup]
    rw [hz,Complex.ofReal_zero,zero_smul]
  rw [coreHamiltonian,h0,sub_zero]

/-- **Good cores away from the start of the chain.** If every bond of the
reference chain from s meets the core at c and every coupling meeting that core
is within η of minus the reference, the truncated chain of -H at c is within
21(2p+1)η of the path of bonds from s. -/
theorem good_of_couplings_at (u : PathShell n) (s c : Fin (n+2)) {R p : ℕ}
    (hs : s.val+R+1 ≤ n+1)
    (hmem : ∀ e : Fin (n+1), s.val ≤ e.val → e.val ≤ s.val+R → e.castSucc ∈ probeCore c p)
    {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ l ∈ (probeCore c p).biUnion pathIncidentLabels, |u l+refShell s R l| ≤ η) :
    ‖coreHamiltonian (-u) c p-pathChain (shift s) R‖ ≤ 21*(2*(p:ℝ)+1)*η := by
  rw [←pathHamiltonian_refShell s hs,←coreHamiltonian_refShell_of_mem s c R p hmem,
    ←coreHamiltonian_sub]
  have hc : ((probeCore c p).biUnion pathIncidentLabels).card ≤ 21*(2*p+1) :=
    (pathIncident_union_card _).trans (Nat.mul_le_mul_left 21 (probeCore_card c p))
  calc ‖coreHamiltonian (-u-refShell s R) c p‖
      ≤ ∑ l ∈ (probeCore c p).biUnion pathIncidentLabels, |(-u-refShell s R) l| :=
        norm_coreHamiltonian_le _ c p
    _ ≤ ∑ _l ∈ (probeCore c p).biUnion pathIncidentLabels, η := sum_le_sum fun l hl => by
        have e : (-u-refShell s R) l= -(u l+refShell s R l) := by
          rw [PiLp.sub_apply,PiLp.neg_apply]
          ring
        rw [e,abs_neg]
        exact h l hl
    _ = (((probeCore c p).biUnion pathIncidentLabels).card:ℝ)*η := by
        rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hη

/-- The bonds from s to y = s+2r+2 meet the core of y of radius 2r+3. -/
theorem bond_mem_right_core (s : Fin (n+2)) (r : ℕ) (hs : s.val+2*r+2 ≤ n+1) :
    ∀ e : Fin (n+1), s.val ≤ e.val → e.val ≤ s.val+(2*r+1) →
      e.castSucc ∈ probeCore (shift s (2*r+2)) (2*r+3) := fun e _ he2 => by
  have hy : (shift s (2*r+2)).val=s.val+(2*r+2) := shift_val (by omega)
  have hcs : e.castSucc=leftOf (shift s (2*r+2)) ((shift s (2*r+2)).val-e.val) :=
    Fin.ext (by
      rw [Fin.val_castSucc,leftOf_val]
      omega)
  rw [hcs]
  exact probeCore_mono _ (show (shift s (2*r+2)).val-e.val ≤ 2*r+3 by omega)
    (leftOf_mem_probeCore _ _ (by omega))

end Reference

section Blocks

/-- Coordinates of the k-th block of 6r+11 consecutive rows of the disorder. -/
def twoBlockCoord (r : ℕ) (x : ℕ × (Fin (6*r+11) × PathPauliDirections)) :
    ℕ × PathPauliDirections := ((6*r+11)*x.1+x.2.1.val,x.2.2)

theorem twoBlockCoord_injective (r : ℕ) : Function.Injective (twoBlockCoord r) := by
  rintro ⟨k,i,d⟩ ⟨k',i',d'⟩ h
  simp only [twoBlockCoord,Prod.mk.injEq] at h
  obtain ⟨h1,h2⟩ := h
  have hi := i.isLt
  have hi' := i'.isLt
  have hk : k=k' := by
    have e1 : ((6*r+11)*k+i.val)/(6*r+11)=k := by
      rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hi,add_zero]
    have e2 : ((6*r+11)*k'+i'.val)/(6*r+11)=k' := by
      rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hi',add_zero]
    rw [←e1,←e2,h1]
  subst hk
  have hii : i=i' := Fin.ext (by omega)
  subst hii
  rw [h2]

/-- Centre of the box: -1 on the letters σ¹σ⁰ of the 2r+2 bonds from row 2r+4
of the block, 0 on every other coupling. -/
def twoBoxCentre (r : ℕ) (j : Fin (6*r+11) × PathPauliDirections) : ℝ :=
  if j.2=Sum.inr (1,0) ∧ 2*r+4 ≤ j.1.val ∧ j.1.val ≤ 4*r+5 then -1 else 0

/-- Half-width of the box. -/
def twoBoxRadius (r : ℕ) : ℝ := twoEps r/(21*(2*(2*(r:ℝ)+3)+1))

theorem twoBoxRadius_pos (r : ℕ) : 0 < twoBoxRadius r :=
  div_pos (twoEps_pos r) (by positivity)

variable {n : ℕ}

/-- The left end of the reference path of the k-th block. -/
def twoSite (r k : ℕ) : Fin (n+2) := ⟨min ((6*r+11)*k+(2*r+4)) (n+1),by omega⟩

theorem twoSite_val {r k : ℕ} (h : (6*r+11)*(k+1) ≤ n+2) :
    (twoSite (n := n) r k).val=(6*r+11)*k+(2*r+4) := by
  have e : (6*r+11)*(k+1)=(6*r+11)*k+(6*r+11) := by ring
  exact min_eq_left (by omega)

/-- **A block in the box has good cores.** If the couplings of the block are
within η of the centre of the box, so are the couplings meeting the core of
radius 2r+3 of any site c whose core lies inside the block. -/
theorem couplings_of_twoBox (ω : PathPauliDisorder) {r k : ℕ} {η : ℝ}
    (hk : (6*r+11)*(k+1) ≤ n+2)
    (hbox : ∀ j, ω (twoBlockCoord r (k,j)) ∈
      Set.Icc (twoBoxCentre r j-η) (twoBoxCentre r j+η))
    (c : Fin (n+2)) (hc1 : (6*r+11)*k+(2*r+4) ≤ c.val)
    (hc2 : c.val+(2*r+4) ≤ (6*r+11)*k+(6*r+11)) :
    ∀ l ∈ (probeCore c (2*r+3)).biUnion pathIncidentLabels,
      |pathPauliDisorderShell ω n l+refShell (twoSite (n := n) r k) (2*r+1) l| ≤ η := by
  classical
  intro l hl
  obtain ⟨v,hv,hlv⟩ := mem_biUnion.mp hl
  have hinc : pathIncident v l := by
    unfold pathIncidentLabels at hlv
    exact (Finset.mem_filter.mp hlv).2
  have hrange := probeCore_range _ _ hv
  have hsv := twoSite_val (n := n) hk
  rw [pathPauliDisorderShell_apply_source]
  rcases l with ⟨w,a⟩ | ⟨e',ab⟩
  · have hrow := source_row_at_site hinc
    change w.val ≤ v.val ∧ v.val ≤ w.val+1 at hrow
    have hlt : w.val-(6*r+11)*k < 6*r+11 := by omega
    have hbx := hbox (⟨w.val-(6*r+11)*k,hlt⟩,Sum.inl a)
    have hcoord : twoBlockCoord r (k,(⟨w.val-(6*r+11)*k,hlt⟩,Sum.inl a))=(w.val,Sum.inl a) := by
      refine Prod.ext ?_ rfl
      change (6*r+11)*k+(w.val-(6*r+11)*k)=w.val
      omega
    have htgt : twoBoxCentre r (⟨w.val-(6*r+11)*k,hlt⟩,Sum.inl a)=0 :=
      if_neg fun h => Sum.inl_ne_inr h.1
    rw [hcoord,htgt] at hbx
    rw [refShell_inl,add_zero]
    change |ω (w.val,Sum.inl a)| ≤ η
    exact abs_le.mpr ⟨by linarith only [hbx.1],by linarith only [hbx.2]⟩
  · have hrow := source_row_at_site hinc
    change e'.val ≤ v.val ∧ v.val ≤ e'.val+1 at hrow
    have hlt : e'.val-(6*r+11)*k < 6*r+11 := by omega
    have hbx := hbox (⟨e'.val-(6*r+11)*k,hlt⟩,Sum.inr ab)
    have hcoord : twoBlockCoord r (k,(⟨e'.val-(6*r+11)*k,hlt⟩,Sum.inr ab))=
        (e'.val,Sum.inr ab) := by
      refine Prod.ext ?_ rfl
      change (6*r+11)*k+(e'.val-(6*r+11)*k)=e'.val
      omega
    rw [hcoord] at hbx
    change |ω (e'.val,Sum.inr ab)+refShell (twoSite (n := n) r k) (2*r+1) (Sum.inr (e',ab))| ≤ η
    rw [refShell_inr]
    by_cases hc : ab=(1,0) ∧ (twoSite (n := n) r k).val ≤ e'.val ∧
        e'.val ≤ (twoSite (n := n) r k).val+(2*r+1)
    · have htgt : twoBoxCentre r (⟨e'.val-(6*r+11)*k,hlt⟩,Sum.inr ab)= -1 := by
        refine if_pos ⟨by rw [hc.1],?_,?_⟩
        · change 2*r+4 ≤ e'.val-(6*r+11)*k
          omega
        · change e'.val-(6*r+11)*k ≤ 4*r+5
          omega
      rw [htgt] at hbx
      rw [if_pos hc]
      exact abs_le.mpr ⟨by linarith only [hbx.1],by linarith only [hbx.2]⟩
    · have htgt : twoBoxCentre r (⟨e'.val-(6*r+11)*k,hlt⟩,Sum.inr ab)=0 := by
        refine if_neg fun ⟨h1,h2,h3⟩ => hc ⟨Sum.inr.inj h1,?_,?_⟩
        · change 2*r+4 ≤ e'.val-(6*r+11)*k at h2
          omega
        · change e'.val-(6*r+11)*k ≤ 4*r+5 at h3
          omega
      rw [htgt] at hbx
      rw [if_neg hc,add_zero]
      exact abs_le.mpr ⟨by linarith only [hbx.1],by linarith only [hbx.2]⟩

/-- **Two-sided floor from blocks in the box.** -/
theorem two_sided_floor_of_boxes (ω : PathPauliDisorder) (r : ℕ) (S : Finset ℕ)
    (hS : ∀ k ∈ S, (6*r+11)*(k+1) ≤ n+2 ∧ ∀ j, ω (twoBlockCoord r (k,j)) ∈
      Set.Icc (twoBoxCentre r j-twoBoxRadius r) (twoBoxCentre r j+twoBoxRadius r))
    {t : ℝ} (ht : 0 < t) (ht₀ : t ≤ twoTime r)
    (hcard : 2*twoCount r ≤ (S.card:ℝ)*t^(r+1))
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread (r+1) V) {z : ℂ}
    (hz : ‖z‖=1) :
    2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  classical
  have hval (k : ℕ) (hk : k ∈ S) := twoSite_val (n := n) (hS k hk).1
  have hstep (k : ℕ) : (6*r+11)*(k+1)=(6*r+11)*k+(6*r+11) := by ring
  have hinj : Set.InjOn (twoSite (n := n) r) (S : Set ℕ) := by
    intro k hk k' hk' h
    have h' := congrArg Fin.val h
    rw [hval k hk,hval k' hk'] at h'
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6*r+11) (by omega)
  have hGcard : (S.image (twoSite (n := n) r)).card=S.card := Finset.card_image_of_injOn hinj
  have e : 21*(2*((2*r+3:ℕ):ℝ)+1)*twoBoxRadius r=twoEps r := by
    rw [twoBoxRadius]
    push_cast
    field_simp
  refine two_sided_floor (pathPauliDisorderShell ω n) r ht ht₀ (S.image (twoSite (n := n) r))
    ?_ ?_ ?_ ?_ (by rw [hGcard]; exact hcard) hV hspread hz
  · intro s hs s' hs' hne
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    obtain ⟨k',hk',rfl⟩ := mem_image.mp hs'
    rw [hval k hk,hval k' hk']
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    rcases Nat.lt_or_gt_of_ne hkk with h | h
    · left
      have h1 : (6*r+11)*k+(6*r+11) ≤ (6*r+11)*k' := by
        rw [←hstep k]
        exact Nat.mul_le_mul_left (6*r+11) h
      omega
    · right
      have h1 : (6*r+11)*k'+(6*r+11) ≤ (6*r+11)*k := by
        rw [←hstep k']
        exact Nat.mul_le_mul_left (6*r+11) h
      omega
  · intro s hs
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    have h1 := (hS k hk).1
    have h2 := hstep k
    rw [hval k hk]
    omega
  · intro s hs
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    have h1 := (hS k hk).1
    have h2 := hstep k
    have hsv := hval k hk
    have h := good_of_couplings (pathPauliDisorderShell ω n) (twoSite r k) (R := 2*r+1)
      (p := 2*r+3) (by omega) (by omega) (twoBoxRadius_pos r).le
      (couplings_of_twoBox ω h1 (hS k hk).2 _ (by omega) (by omega))
    rw [e] at h
    exact h
  · intro s hs
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    have h1 := (hS k hk).1
    have h2 := hstep k
    have hsv := hval k hk
    have hy : (shift (twoSite (n := n) r k) (2*r+2)).val=(twoSite (n := n) r k).val+(2*r+2) :=
      shift_val (by omega)
    have h := good_of_couplings_at (pathPauliDisorderShell ω n) (twoSite r k)
      (shift (twoSite r k) (2*r+2)) (R := 2*r+1) (p := 2*r+3) (by omega)
      (bond_mem_right_core _ r (by omega)) (twoBoxRadius_pos r).le
      (couplings_of_twoBox ω h1 (hS k hk).2 _ (by omega) (by omega))
    rw [e] at h
    exact h

end Blocks

/-- **Gaussian two-sided floor.** For each r there is c > 0 such that almost
surely, for all large chains of K = n+2 sites and every date 0 < t ≤ t_r with
c ≤ n t^(r+1), no unitary of spread r+1 is within 2/5 of exp(-itH) up to a
phase. -/
theorem gaussian_two_sided_floor (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℝ, 0 < t →
      t ≤ twoTime r → c ≤ (n:ℝ)*t^(r+1) → ∀ V : Reg (n+2), V ∈ unitary (Reg (n+2)) →
        HasSpread (r+1) V → ∀ z : ℂ, ‖z‖=1 →
          2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  obtain ⟨hq,hae⟩ := gaussian_disjoint_box_half_mass (twoBlockCoord r) (twoBlockCoord_injective r)
    (fun j => twoBoxCentre r j-twoBoxRadius r) (fun j => twoBoxCentre r j+twoBoxRadius r)
    (fun j => by linarith only [twoBoxRadius_pos r])
  obtain ⟨q,hqd⟩ : ∃ q : ℝ, q=gaussianBoxMass (fun j => twoBoxCentre r j-twoBoxRadius r)
      (fun j => twoBoxCentre r j+twoBoxRadius r)/2 := ⟨_,rfl⟩
  rw [←hqd] at hq hae
  have hc₁ := twoCount_pos r
  refine ⟨4*(6*(r:ℝ)+11)*twoCount r/q,by positivity,?_⟩
  filter_upwards [hae] with ω hω
  have htend : Filter.Tendsto (fun n : ℕ => (n+2)/(6*r+11)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨(6*r+11)*b,fun n hn =>
      (Nat.le_div_iff_mul_le (by omega)).mpr (by
        rw [mul_comm]
        omega)⟩
  filter_upwards [htend.eventually hω,Filter.eventually_ge_atTop (2*(6*r+11))] with n hQ hn
  intro t ht ht₀ hc V hV hspread z hz
  have hx0 : 0 < t^(r+1) := by positivity
  -- the blocks of a chain of n+2 sites
  have hm1 : (6*r+11)*((n+2)/(6*r+11)) ≤ n+2 := Nat.mul_div_le _ _
  have hm2 : n ≤ 2*((6*r+11)*((n+2)/(6*r+11))) := by
    have h := Nat.lt_mul_div_succ (n+2) (show 0 < 6*r+11 by omega)
    have e : (6*r+11)*((n+2)/(6*r+11)+1)=(6*r+11)*((n+2)/(6*r+11))+(6*r+11) := by ring
    omega
  have hm2' : (n:ℝ) ≤ 2*((6*(r:ℝ)+11)*(((n+2)/(6*r+11) : ℕ):ℝ)) := by exact_mod_cast hm2
  have key : ∀ S : Finset ℕ, q*(((n+2)/(6*r+11) : ℕ):ℝ) ≤ (S.card:ℝ) →
      (∀ k ∈ S, k < (n+2)/(6*r+11) ∧ ∀ j, ω (twoBlockCoord r (k,j)) ∈
        Set.Icc (twoBoxCentre r j-twoBoxRadius r) (twoBoxCentre r j+twoBoxRadius r)) →
      2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
    intro S hcardS hS
    refine two_sided_floor_of_boxes ω r S (fun k hk => ⟨?_,(hS k hk).2⟩) ht ht₀ ?_ hV hspread hz
    · exact (Nat.mul_le_mul_left (6*r+11) (Nat.succ_le_of_lt (hS k hk).1)).trans hm1
    · have h1 : 4*(6*(r:ℝ)+11)*twoCount r ≤ (n:ℝ)*t^(r+1)*q := (div_le_iff₀ hq).mp hc
      have h2 := mul_le_mul_of_nonneg_right hm2' hx0.le
      have h3 := mul_le_mul_of_nonneg_right h2 hq.le
      have h4 := mul_le_mul_of_nonneg_right hcardS hx0.le
      have hL : (0:ℝ) < 2*(6*(r:ℝ)+11) := by positivity
      have h5 := mul_le_mul_of_nonneg_left h4 hL.le
      refine le_of_mul_le_mul_left ?_ hL
      linarith only [h1,h3,h5]
  exact key _ hQ fun k hk =>
    ⟨mem_range.mp (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩

#print axioms two_sided_floor_of_boxes
#print axioms gaussian_two_sided_floor
end
end GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
