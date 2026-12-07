import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.Threshold
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Disorder.BoxFrequency

/-!
# Gaussian chains: unitaries of spread R fit only up to t ≍ K^(-1/(R+1))

Cut the rows of the disorder into blocks of 4R+9 consecutive sites. A block
is in the box when all its couplings are within η_R of the reference: -1 on
the letters σ¹σ⁰ of the R+1 bonds to the right of its centre, 0 elsewhere.
Then the centre is a good site: the terms of -H meeting the sites within
2R+3 steps of it are within 21(4R+7)η_R = ε_R of the path of bonds. Blocks
are independent, so almost surely a fixed positive fraction q of the blocks
of a long chain are in the box, and the spread floor gives a constant c with

  almost surely, for all large K: for 0 < t ≤ t_R with c ≤ K t^(R+1), every
  unitary V of spread R has ‖exp(-itH) - zV‖ > 2/5 for all phases z.

A product of single-site unitaries (R = 0) fits only up to t ≍ 1/K, and each
further unit of spread extends the dates only to K^(-1/(R+1)).
-/

open Matrix Finset Real MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites RepeatedGates.PhysicalBlocks.CollectiveSignals
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

section Reference
variable {n : ℕ}

/-- The chain with coupling 1 on the letters σ¹σ⁰ of the bonds s+j, j ≤ R,
and no other term. -/
def refShell (s : Fin (n+2)) (R : ℕ) : PathShell n :=
  WithLp.toLp 2 fun l => match l with
    | .inl _ => 0
    | .inr (e,ab) => if ab=(1,0) ∧ s.val ≤ e.val ∧ e.val ≤ s.val+R then 1 else 0

theorem refShell_inl (s : Fin (n+2)) (R : ℕ) (x : Fin (n+2) × Fin 3) :
    refShell s R (Sum.inl x)=0 := rfl

theorem refShell_inr (s : Fin (n+2)) (R : ℕ) (e : Fin (n+1)) (ab : Fin 3 × Fin 3) :
    refShell s R (Sum.inr (e,ab))=
      if ab=(1,0) ∧ s.val ≤ e.val ∧ e.val ≤ s.val+R then 1 else 0 := rfl

/-- The bond from the site s+j to its successor. -/
private def bondAt (s : Fin (n+2)) (j : ℕ) : Fin (n+1) := ⟨min (s.val+j) n,by omega⟩

private theorem bondAt_val {s : Fin (n+2)} {j : ℕ} (h : s.val+j ≤ n) :
    (bondAt s j).val=s.val+j := min_eq_left h

private theorem bondAt_castSucc {s : Fin (n+2)} {j : ℕ} (h : s.val+j ≤ n) :
    (bondAt s j).castSucc=shift s j :=
  Fin.ext (by rw [Fin.val_castSucc,bondAt_val h,shift_val (by omega)])

private theorem bondAt_succ {s : Fin (n+2)} {j : ℕ} (h : s.val+j ≤ n) :
    (bondAt s j).succ=shift s (j+1) :=
  Fin.ext (by rw [Fin.val_succ,bondAt_val h,shift_val (by omega),Nat.add_assoc])

/-- The reference chain is the path of bonds. -/
theorem pathHamiltonian_refShell (s : Fin (n+2)) {R : ℕ} (hs : s.val+R+1 ≤ n+1) :
    pathHamiltonian (refShell s R)=pathChain (shift s) R := by
  classical
  rw [pathHamiltonian_eq_sum,pathChain]
  have hinj : ∀ i ∈ range (R+1), ∀ j ∈ range (R+1),
      (Sum.inr (bondAt s i,((1:Fin 3),(0:Fin 3))) : PathLabel n)=
        Sum.inr (bondAt s j,((1:Fin 3),(0:Fin 3))) → i=j := by
    intro i hi j hj h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have h1 : bondAt s i=bondAt s j := (Prod.mk.inj (Sum.inr.inj h)).1
    have h2 := congrArg Fin.val h1
    rw [bondAt_val (by omega),bondAt_val (by omega)] at h2
    omega
  rw [←Finset.sum_subset (Finset.subset_univ ((range (R+1)).image fun j : ℕ =>
    (Sum.inr (bondAt s j,((1:Fin 3),(0:Fin 3))) : PathLabel n)))]
  · rw [Finset.sum_image hinj]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have hval := bondAt_val (s := s) (j := j) (by omega)
    rw [refShell_inr,if_pos ⟨rfl,by omega,by omega⟩,Complex.ofReal_one,one_smul,pathBond,
      ←bondAt_castSucc (s := s) (j := j) (by omega),←bondAt_succ (s := s) (j := j) (by omega)]
    exact spin_pair (fun h => by
      have := congrArg Fin.val h
      simp at this) 1 0
  · intro l _ hl
    have h0 : refShell s R l=0 := by
      rcases l with x | ⟨e,ab⟩
      · rfl
      · rw [refShell_inr]
        refine if_neg fun ⟨h1,h2,h3⟩ => hl ?_
        refine mem_image.mpr ⟨e.val-s.val,mem_range.mpr (by omega),?_⟩
        have he : bondAt s (e.val-s.val)=e := Fin.ext (by
          have := e.isLt
          rw [bondAt_val (by omega)]
          omega)
        rw [he,h1]
    rw [h0,Complex.ofReal_zero,zero_smul]

/-- The sites to the right of s within j steps are reached by j interaction steps. -/
theorem shift_mem_probeCore (s : Fin (n+2)) : ∀ j, s.val+j ≤ n+1 → shift s j ∈ probeCore s j
  | 0, _ => by
    rw [shift_zero]
    exact self_mem_probeCore s 0
  | j+1, h => by
    classical
    have ih := shift_mem_probeCore s j (by omega)
    have hc := bondAt_castSucc (s := s) (j := j) (by omega)
    have hsucc := bondAt_succ (s := s) (j := j) (by omega)
    change shift s (j+1) ∈ incidentSites^[j+1] {s}
    rw [Function.iterate_succ_apply']
    refine mem_union_right _ (mem_biUnion.mpr ⟨Sum.inr (bondAt s j,(0,0)),
      mem_biUnion.mpr ⟨shift s j,ih,?_⟩,?_⟩)
    · unfold pathIncidentLabels
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hc⟩
    · exact mem_labelSupport.mpr (pathWord_ne_none_of_incident
        (show pathIncident (shift s (j+1)) (Sum.inr (bondAt s j,(0,0))) from Or.inr hsucc))

/-- All terms of the reference chain meet the sites within p ≥ R steps of s. -/
theorem coreHamiltonian_refShell (s : Fin (n+2)) {R p : ℕ} (hRp : R ≤ p)
    (hs : s.val+R+1 ≤ n+1) :
    coreHamiltonian (refShell s R) s p=pathHamiltonian (refShell s R) := by
  classical
  have h0 : pathHamiltonianOnSites (probeCore s p)ᶜ (refShell s R)=0 := by
    unfold pathHamiltonianOnSites
    refine Finset.sum_eq_zero fun l _ => ?_
    have hz : (if PathWordSupportedIn (probeCore s p)ᶜ l then refShell s R l else 0)=0 := by
      rcases l with x | ⟨e,ab⟩
      · rw [refShell_inl,ite_self]
      · by_cases hsup : PathWordSupportedIn (probeCore s p)ᶜ (Sum.inr (e,ab))
        · rw [if_pos hsup,refShell_inr]
          refine if_neg fun ⟨h1,h2,h3⟩ => ?_
          have hlt := e.isLt
          have he : e.castSucc=shift s (e.val-s.val) := Fin.ext (by
            rw [Fin.val_castSucc,shift_val (by omega)]
            omega)
          have hmem : e.castSucc ∈ probeCore s p := by
            rw [he]
            exact probeCore_mono s (show e.val-s.val ≤ p by omega)
              (shift_mem_probeCore s _ (by omega))
          have hnone := hsup e.castSucc (by simpa using hmem)
          exact pathWord_ne_none_of_incident
            (show pathIncident e.castSucc (Sum.inr (e,ab)) from Or.inl rfl) hnone
        · rw [if_neg hsup]
    rw [hz,Complex.ofReal_zero,zero_smul]
  rw [coreHamiltonian,h0,sub_zero]

/-- **Good sites from couplings.** If every coupling meeting the sites within
p steps of s is within η of minus the reference, then the truncated chain of
-H at s is within 21(2p+1)η of the path of bonds. -/
theorem good_of_couplings (u : PathShell n) (s : Fin (n+2)) {R p : ℕ} (hRp : R ≤ p)
    (hs : s.val+R+1 ≤ n+1) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ l ∈ (probeCore s p).biUnion pathIncidentLabels, |u l+refShell s R l| ≤ η) :
    ‖coreHamiltonian (-u) s p-pathChain (shift s) R‖ ≤ 21*(2*(p:ℝ)+1)*η := by
  rw [←pathHamiltonian_refShell s hs,←coreHamiltonian_refShell s hRp hs,←coreHamiltonian_sub]
  have hc : ((probeCore s p).biUnion pathIncidentLabels).card ≤ 21*(2*p+1) :=
    (pathIncident_union_card _).trans (Nat.mul_le_mul_left 21 (probeCore_card s p))
  calc ‖coreHamiltonian (-u-refShell s R) s p‖
      ≤ ∑ l ∈ (probeCore s p).biUnion pathIncidentLabels, |(-u-refShell s R) l| :=
        norm_coreHamiltonian_le _ s p
    _ ≤ ∑ _l ∈ (probeCore s p).biUnion pathIncidentLabels, η := sum_le_sum fun l hl => by
        have e : (-u-refShell s R) l= -(u l+refShell s R l) := by
          rw [PiLp.sub_apply,PiLp.neg_apply]
          ring
        rw [e,abs_neg]
        exact h l hl
    _ = (((probeCore s p).biUnion pathIncidentLabels).card:ℝ)*η := by
        rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hη

end Reference

section Blocks

/-- Coordinates of the k-th block of 4R+9 consecutive rows of the disorder. -/
def blockCoord (R : ℕ) (x : ℕ × (Fin (4*R+9) × PathPauliDirections)) :
    ℕ × PathPauliDirections := ((4*R+9)*x.1+x.2.1.val,x.2.2)

theorem blockCoord_injective (R : ℕ) : Function.Injective (blockCoord R) := by
  rintro ⟨k,i,d⟩ ⟨k',i',d'⟩ h
  simp only [blockCoord,Prod.mk.injEq] at h
  obtain ⟨h1,h2⟩ := h
  have hi := i.isLt
  have hi' := i'.isLt
  have hk : k=k' := by
    have e1 : ((4*R+9)*k+i.val)/(4*R+9)=k := by
      rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hi,add_zero]
    have e2 : ((4*R+9)*k'+i'.val)/(4*R+9)=k' := by
      rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hi',add_zero]
    rw [←e1,←e2,h1]
  subst hk
  have hii : i=i' := Fin.ext (by omega)
  subst hii
  rw [h2]

/-- Centre of the box: -1 on the letters σ¹σ⁰ of the R+1 bonds from the
centre row of the block, 0 on every other coupling. -/
def boxCentre (R : ℕ) (j : Fin (4*R+9) × PathPauliDirections) : ℝ :=
  if j.2=Sum.inr (1,0) ∧ 2*R+4 ≤ j.1.val ∧ j.1.val ≤ 3*R+4 then -1 else 0

/-- Half-width of the box. -/
def boxRadius (R : ℕ) : ℝ := spreadEps R/(21*(2*(2*(R:ℝ)+3)+1))

theorem boxRadius_pos (R : ℕ) : 0 < boxRadius R := div_pos (spreadEps_pos R) (by positivity)

variable {n : ℕ}

/-- The centre site of the k-th block. -/
def blockSite (R k : ℕ) : Fin (n+2) := ⟨min ((4*R+9)*k+(2*R+4)) (n+1),by omega⟩

theorem blockSite_val {R k : ℕ} (h : (4*R+9)*(k+1) ≤ n+2) :
    (blockSite (n := n) R k).val=(4*R+9)*k+(2*R+4) := by
  have e : (4*R+9)*(k+1)=(4*R+9)*k+(4*R+9) := by ring
  exact min_eq_left (by omega)

/-- **A block in a box has a good centre.** If the couplings of the block are
within η of the centre of the box, so are the couplings near its centre site. -/
theorem couplings_of_box (ω : PathPauliDisorder) {R k : ℕ} {η : ℝ} (hk : (4*R+9)*(k+1) ≤ n+2)
    (hbox : ∀ j, ω (blockCoord R (k,j)) ∈
      Set.Icc (boxCentre R j-η) (boxCentre R j+η)) :
    ∀ l ∈ (probeCore (blockSite (n := n) R k) (2*R+3)).biUnion pathIncidentLabels,
      |pathPauliDisorderShell ω n l+refShell (blockSite R k) R l| ≤ η := by
  classical
  intro l hl
  obtain ⟨v,hv,hlv⟩ := mem_biUnion.mp hl
  have hinc : pathIncident v l := by
    unfold pathIncidentLabels at hlv
    exact (Finset.mem_filter.mp hlv).2
  have hrange := probeCore_range _ _ hv
  have hsv := blockSite_val (n := n) hk
  have e : (4*R+9)*(k+1)=(4*R+9)*k+(4*R+9) := by ring
  rw [e] at hk
  rw [pathPauliDisorderShell_apply_source]
  rcases l with ⟨w,a⟩ | ⟨e',ab⟩
  · have hrow := source_row_at_site hinc
    change w.val ≤ v.val ∧ v.val ≤ w.val+1 at hrow
    have hlt : w.val-(4*R+9)*k < 4*R+9 := by omega
    have hbx := hbox (⟨w.val-(4*R+9)*k,hlt⟩,Sum.inl a)
    have hcoord : blockCoord R (k,(⟨w.val-(4*R+9)*k,hlt⟩,Sum.inl a))=(w.val,Sum.inl a) := by
      refine Prod.ext ?_ rfl
      change (4*R+9)*k+(w.val-(4*R+9)*k)=w.val
      omega
    have htgt : boxCentre R (⟨w.val-(4*R+9)*k,hlt⟩,Sum.inl a)=0 :=
      if_neg fun h => Sum.inl_ne_inr h.1
    rw [hcoord,htgt] at hbx
    rw [refShell_inl,add_zero]
    change |ω (w.val,Sum.inl a)| ≤ η
    exact abs_le.mpr ⟨by linarith only [hbx.1],by linarith only [hbx.2]⟩
  · have hrow := source_row_at_site hinc
    change e'.val ≤ v.val ∧ v.val ≤ e'.val+1 at hrow
    have hlt : e'.val-(4*R+9)*k < 4*R+9 := by omega
    have hbx := hbox (⟨e'.val-(4*R+9)*k,hlt⟩,Sum.inr ab)
    have hcoord : blockCoord R (k,(⟨e'.val-(4*R+9)*k,hlt⟩,Sum.inr ab))=(e'.val,Sum.inr ab) := by
      refine Prod.ext ?_ rfl
      change (4*R+9)*k+(e'.val-(4*R+9)*k)=e'.val
      omega
    rw [hcoord] at hbx
    change |ω (e'.val,Sum.inr ab)+refShell (blockSite R k) R (Sum.inr (e',ab))| ≤ η
    rw [refShell_inr]
    by_cases hc : ab=(1,0) ∧ (blockSite (n := n) R k).val ≤ e'.val ∧
        e'.val ≤ (blockSite (n := n) R k).val+R
    · have htgt : boxCentre R (⟨e'.val-(4*R+9)*k,hlt⟩,Sum.inr ab)= -1 := by
        refine if_pos ⟨by rw [hc.1],?_,?_⟩
        · change 2*R+4 ≤ e'.val-(4*R+9)*k
          omega
        · change e'.val-(4*R+9)*k ≤ 3*R+4
          omega
      rw [htgt] at hbx
      rw [if_pos hc]
      exact abs_le.mpr ⟨by linarith only [hbx.1],by linarith only [hbx.2]⟩
    · have htgt : boxCentre R (⟨e'.val-(4*R+9)*k,hlt⟩,Sum.inr ab)=0 := by
        refine if_neg fun ⟨h1,h2,h3⟩ => hc ⟨Sum.inr.inj h1,?_,?_⟩
        · change 2*R+4 ≤ e'.val-(4*R+9)*k at h2
          omega
        · change e'.val-(4*R+9)*k ≤ 3*R+4 at h3
          omega
      rw [htgt] at hbx
      rw [if_neg hc,add_zero]
      exact abs_le.mpr ⟨by linarith only [hbx.1],by linarith only [hbx.2]⟩

/-- **Spread floor from blocks in the box.** -/
theorem spread_floor_of_boxes (ω : PathPauliDisorder) (R : ℕ) (S : Finset ℕ)
    (hS : ∀ k ∈ S, (4*R+9)*(k+1) ≤ n+2 ∧ ∀ j, ω (blockCoord R (k,j)) ∈
      Set.Icc (boxCentre R j-boxRadius R) (boxCentre R j+boxRadius R))
    {t : ℝ} (ht : 0 < t) (ht₀ : t ≤ spreadTime R)
    (hcard : 2*spreadCount R ≤ (S.card:ℝ)*t^(R+1))
    {V : Reg (n+2)} (hV : V ∈ unitary (Reg (n+2))) (hspread : HasSpread R V) {z : ℂ}
    (hz : ‖z‖=1) :
    2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  classical
  have hval (k : ℕ) (hk : k ∈ S) := blockSite_val (n := n) (hS k hk).1
  have hstep (k : ℕ) : (4*R+9)*(k+1)=(4*R+9)*k+(4*R+9) := by ring
  have hinj : Set.InjOn (blockSite (n := n) R) (S : Set ℕ) := by
    intro k hk k' hk' h
    have h' := congrArg Fin.val h
    rw [hval k hk,hval k' hk'] at h'
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4*R+9) (by omega)
  have hGcard : (S.image (blockSite (n := n) R)).card=S.card := Finset.card_image_of_injOn hinj
  refine spread_floor (pathPauliDisorderShell ω n) R ht ht₀ (S.image (blockSite (n := n) R))
    ?_ ?_ ?_ (by rw [hGcard]; exact hcard) hV hspread hz
  · intro s hs s' hs' hne
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    obtain ⟨k',hk',rfl⟩ := mem_image.mp hs'
    rw [hval k hk,hval k' hk']
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    rcases Nat.lt_or_gt_of_ne hkk with h | h
    · left
      have h1 : (4*R+9)*k+(4*R+9) ≤ (4*R+9)*k' := by
        rw [←hstep k]
        exact Nat.mul_le_mul_left (4*R+9) h
      omega
    · right
      have h1 : (4*R+9)*k'+(4*R+9) ≤ (4*R+9)*k := by
        rw [←hstep k']
        exact Nat.mul_le_mul_left (4*R+9) h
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
    have hend : (blockSite (n := n) R k).val+R+1 ≤ n+1 := by
      rw [hval k hk]
      omega
    have h := good_of_couplings (pathPauliDisorderShell ω n) (blockSite R k) (R := R)
      (p := 2*R+3) (by omega) hend (boxRadius_pos R).le (couplings_of_box ω h1 (hS k hk).2)
    have e : 21*(2*((2*R+3:ℕ):ℝ)+1)*boxRadius R=spreadEps R := by
      rw [boxRadius]
      push_cast
      field_simp
    rw [e] at h
    exact h

end Blocks

/-- **Gaussian spread floor.** For each R there is c > 0 such that almost
surely, for all large chains of K = n+2 sites and every date 0 < t ≤ t_R with
c ≤ n t^(R+1), no unitary of spread R is within 2/5 of exp(-itH) up to a
phase. -/
theorem gaussian_spread_floor (R : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℝ, 0 < t →
      t ≤ spreadTime R → c ≤ (n:ℝ)*t^(R+1) → ∀ V : Reg (n+2), V ∈ unitary (Reg (n+2)) →
        HasSpread R V → ∀ z : ℂ, ‖z‖=1 →
          2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
  obtain ⟨hq,hae⟩ := gaussian_disjoint_box_half_mass (blockCoord R) (blockCoord_injective R)
    (fun j => boxCentre R j-boxRadius R) (fun j => boxCentre R j+boxRadius R)
    (fun j => by linarith only [boxRadius_pos R])
  obtain ⟨q,hqd⟩ : ∃ q : ℝ, q=gaussianBoxMass (fun j => boxCentre R j-boxRadius R)
      (fun j => boxCentre R j+boxRadius R)/2 := ⟨_,rfl⟩
  rw [←hqd] at hq hae
  have hc₁ := spreadCount_pos R
  refine ⟨4*(4*(R:ℝ)+9)*spreadCount R/q,by positivity,?_⟩
  filter_upwards [hae] with ω hω
  have htend : Filter.Tendsto (fun n : ℕ => (n+2)/(4*R+9)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨(4*R+9)*b,fun n hn =>
      (Nat.le_div_iff_mul_le (by omega)).mpr (by
        rw [mul_comm]
        omega)⟩
  filter_upwards [htend.eventually hω,Filter.eventually_ge_atTop (2*(4*R+9))] with n hQ hn
  intro t ht ht₀ hc V hV hspread z hz
  have hx0 : 0 < t^(R+1) := by positivity
  -- the blocks of a chain of n+2 sites
  have hm1 : (4*R+9)*((n+2)/(4*R+9)) ≤ n+2 := Nat.mul_div_le _ _
  have hm2 : n ≤ 2*((4*R+9)*((n+2)/(4*R+9))) := by
    have h := Nat.lt_mul_div_succ (n+2) (show 0 < 4*R+9 by omega)
    have e : (4*R+9)*((n+2)/(4*R+9)+1)=(4*R+9)*((n+2)/(4*R+9))+(4*R+9) := by ring
    omega
  have hm2' : (n:ℝ) ≤ 2*((4*(R:ℝ)+9)*(((n+2)/(4*R+9) : ℕ):ℝ)) := by exact_mod_cast hm2
  have key : ∀ S : Finset ℕ, q*(((n+2)/(4*R+9) : ℕ):ℝ) ≤ (S.card:ℝ) →
      (∀ k ∈ S, k < (n+2)/(4*R+9) ∧ ∀ j, ω (blockCoord R (k,j)) ∈
        Set.Icc (boxCentre R j-boxRadius R) (boxCentre R j+boxRadius R)) →
      2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ := by
    intro S hcardS hS
    refine spread_floor_of_boxes ω R S (fun k hk => ⟨?_,(hS k hk).2⟩) ht ht₀ ?_ hV hspread hz
    · exact (Nat.mul_le_mul_left (4*R+9) (Nat.succ_le_of_lt (hS k hk).1)).trans hm1
    · have h1 : 4*(4*(R:ℝ)+9)*spreadCount R ≤ (n:ℝ)*t^(R+1)*q := (div_le_iff₀ hq).mp hc
      have h2 := mul_le_mul_of_nonneg_right hm2' hx0.le
      have h3 := mul_le_mul_of_nonneg_right h2 hq.le
      have h4 := mul_le_mul_of_nonneg_right hcardS hx0.le
      have hL : (0:ℝ) < 2*(4*(R:ℝ)+9) := by positivity
      have h5 := mul_le_mul_of_nonneg_left h4 hL.le
      refine le_of_mul_le_mul_left ?_ hL
      linarith only [h1,h3,h5]
  exact key _ hQ fun k hk =>
    ⟨mem_range.mp (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩

#print axioms spread_floor_of_boxes
#print axioms gaussian_spread_floor
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
