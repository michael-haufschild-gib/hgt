import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.OrderedTransfers.Products.Bound

/-! # Triangular families of missing physical transfers -/
open Finset Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers.Products
noncomputable section
open GaloisForLFunctions.RHTower
open WeakBonds RepeatedGates RepeatedGates.Temporal SpanningDensity.FixedHorizon
open PhysicalLength.LocalWindow
open scoped Classical Topology
variable {n d R : ℕ} {b : Bool} {a t γ c : ℝ}

open private residue_spacing from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.SeparatedCuts

/-- Only the response of single X probes is needed. -/
def Compatible (w : Calls (n+2)) (U : Reg (n+2)) :=
  U ∈ unitary _ ∧ ∀ i j, i ∉ inputs w j → Commute (spinX j) (star U*spinX i*U)

theorem compatible (C : TwoQubitCircuit (n+2)) :
    Compatible (circuitWord C) C.eval.val :=
  ⟨C.eval.property,fun i j h => (commute_of_absent C i j h _ _
    (spin_supported (mem_singleton_self _) _) (spin_supported (mem_singleton_self _) _)).symm⟩

private theorem spin (i : Fin (n+2)) : Spin (spinX i) :=
  ⟨finitePauliMatrix_isHermitian _,finitePauliMatrix_mul_self _⟩

theorem Spin.neg {I : Type} [Fintype I] [DecidableEq I] {X : Mat I} (hx : Spin X) :
    Spin (-X) := ⟨by change (-X)ᴴ= -X; rw [Matrix.conjTranspose_neg,hx.1.eq],
      by rw [neg_mul_neg,hx.2]⟩

private theorem pair_spin {i j : Fin (n+2)} (h : i ≠ j) : Spin (probe i j) := by
  have hz (k : Fin (n+2)) : spinZ k*spinZ k=1 := finitePauliMatrix_mul_self _
  have hp : parity i j*parity i j=1 := by
    rw [parity,←mul_assoc,mul_assoc (spinZ i) (spinZ j),(z_comm j i).eq,
      ←mul_assoc,hz,one_mul,hz]
  have hx : spinX i*parity i j=-(parity i j*spinX i) := by rw [parity_flip h,neg_neg]
  refine ⟨probe_hermitian h,?_⟩
  rw [probe,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul,
    ←mul_assoc,mul_assoc (parity i j) (spinX i),hx,mul_neg,neg_mul,
    ←mul_assoc,hp,one_mul,(spin i).2,neg_neg]

private theorem oriented {i j : Fin (n+2)} (u : PathShell n) {l z : Fin (n+1)}
    (hi : i ∈ middleBlock l z)
    (hs : c ≤ |signal (packet u (middleBlock l z)) (spinX i) (probe i j) t|) :
    ∃ X, Spin X ∧ IsSiteSupported (middleBlock l z) X ∧
      c ≤ mean (backward (packet u (middleBlock l z)) X t) (probe i j) ∧
      (X=spinX i ∨ X= -spinX i) := by
  let H := packet u (middleBlock l z)
  have he : signal H (spinX i) (probe i j) t = mean (backward H (spinX i) t) (probe i j) := by
    have ht : unitaryEvolution H (-t)=star (unitaryEvolution H t) :=
      EigenlineSignals.adjoint_evolution ⟨_,packet_selfAdjoint u _⟩ t
    rw [signal,ht,mean,backward,div_eq_mul_inv,mul_comm _ (_:ℂ)⁻¹]
  rw [he] at hs
  rcases le_total 0 (mean (backward H (spinX i) t) (probe i j)) with h|h
  · exact ⟨_,spin i,spin_supported hi _,by rwa [abs_of_nonneg h] at hs,Or.inl rfl⟩
  refine ⟨_,(spin i).neg,?_,?_,Or.inr rfl⟩
  · rw [←neg_one_smul ℂ]
    exact (spin_supported hi 0).complex_smul _
  rw [abs_of_nonpos h] at hs
  simpa only [mean,backward,H,mul_neg,neg_mul,Matrix.trace_neg,neg_div,Complex.neg_re] using hs

private theorem far {i j : Fin (n+1)} (hij : i ≠ j)
    (he : i.val%(2*(R+1)+2)=j.val%(2*(R+1)+2)) :
    Disjoint (zone i (R+1)) (zone j (R+1)) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨hl,hr⟩ := (mem_filter.mp hx).2
  obtain ⟨hl',hr'⟩ := (mem_filter.mp hx').2
  have hi : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hi with h|h
  · have := residue_spacing he h;omega
  have := residue_spacing he.symm h;omega

private theorem guard {i l z : Fin (n+1)} (ha : l < i) (hb : i < z)
    (hl : i.val ≤ l.val+R) (hz : z.val ≤ i.val+R) :
    guarded l z (zone i (R+1)) := by
  have h₁ : l.val < i.val := ha
  have h₂ : i.val < z.val := hb
  refine ⟨ha.trans hb,?_,?_,?_,?_,?_⟩
  · intro x hx
    have h : l.val < x.val ∧ x.val ≤ z.val := mem_Ioc.mp hx
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  all_goals
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

variable {ω : PathPauliDisorder} {w : Calls (n+2)} {U : Reg (n+2)}

private theorem prepare (u : PathShell n) {e l z : Fin (n+1)}
    (hl : l < e) (hz : e < z) (hl' : e.val ≤ l.val+R) (hz' : z.val ≤ e.val+R)
    (h₁ : ‖edgePart u l‖ ≤ 9*γ) (h₂ : ‖edgePart u z‖ ≤ 9*γ)
    (hR : d < R) (he : R ≤ e.val)
    (ha : 8*a ≤ c) (hm : 36*|t| *γ ≤ 4*a)
    (hs : c ≤ |response d b u e t|) :
    ∃ X, Spin X ∧ Spin (probe e.castSucc (source d b e)) ∧ guarded l z (zone e (R+1)) ∧
      IsSiteSupported (middleBlock l z) X ∧
      IsSiteSupported (zone e (R+1)) (probe e.castSucc (source d b e)) ∧
      2*(‖edgePart u l‖+‖edgePart u z‖) ≤ 36*γ ∧
      4*a ≤ mean (backward (packet u (middleBlock l z)) X t) (probe e.castSucc (source d b e)) ∧
      (X=spinX e.castSucc ∨ X= -spinX e.castSucc) := by
  have h₀ : 2*(‖edgePart u l‖+‖edgePart u z‖) ≤ 36*γ := by linarith only [h₁,h₂]
  have hh := packet_signal d b u hl hz t
  have ht := abs_sub_abs_le_abs_sub (response d b u e t)
    (signal (packet u (middleBlock l z)) (spinX e.castSucc) (probe e.castSucc (source d b e)) t)
  have hc : 4*a ≤ |signal (packet u (middleBlock l z)) (spinX e.castSucc)
      (probe e.castSucc (source d b e)) t| := by
    linarith only [ht,hh,ha,hm,hs,mul_le_mul_of_nonneg_left h₀ (abs_nonneg t)]
  have hi : e.castSucc ∈ middleBlock l z := mem_Ioc.mpr ⟨hl,hz.le⟩
  obtain ⟨X,hx,hX,hc',ho⟩ := oriented u hi hc
  exact ⟨X,hx,pair_spin (different _ (hR.trans_le he)),guard hl hz hl' hz',hX,
    probe_supported (inside _ _) (source_inside _ (by omega)),h₀,hc',ho⟩

/-- Picking successive minima avoids a typeclass choice of order
on the physical wires. -/
private theorem increasing {J : Type} (f : J → ℕ) (s : Finset J) :
    ∃ l : List J, l.length=s.card ∧ (∀ i ∈ l, i ∈ s) ∧
      l.Pairwise fun i j => i ≠ j ∧ f i ≤ f j := by
  classical
  induction s using Finset.strongInductionOn with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl|h
    · exact ⟨[],by simp⟩
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image f h
    obtain ⟨l,hl,hm,ho⟩ := ih _ (erase_ssubset hi)
    refine ⟨i::l,by rw [List.length_cons,hl,card_erase_add_one hi],?_,
      List.pairwise_cons.mpr ⟨?_,ho⟩⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hi
      exact (mem_erase.mp (hm _ hj)).2
    intro j hj
    obtain ⟨he,hj'⟩ := mem_erase.mp (hm _ hj)
    exact ⟨he.symm,hmin _ hj'⟩

/-- The tested sites may be selected after seeing the fields, the
date and all gates. The rate depends only on the signal threshold. -/
theorem group_bound {G : Finset (Fin (n+1))} (hU : Compatible w U)
    (ht : 0 ≤ t) (hR : d < R) (ha : 0 < a) (hs : a ≤ 1/8)
    (hc : 8*a ≤ c) (hγ : 4*(36*γ)*t ≤ a^2)
    (hg : ∀ i ∈ G, usable (readout d b) R γ c t ω i)
    (he : ∀ i ∈ G, ∀ j ∈ G, i.val%(2*(R+1)+2)=j.val%(2*(R+1)+2))
    (f : Fin (n+2) → ℕ)
    (ho : ∀ i ∈ G, ∀ j ∈ G, f i.castSucc ≤ f j.castSucc →
      j.castSucc ∉ inputs w (source d b i)) :
    ‖inner ℂ (choiVector (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t))
      (choiVector U)‖ ≤ Real.exp (-(a^2/2)*G.card) := by
  let u := pathPauliDisorderShell ω n
  let e (i : G) := i.val
  let y (i : G) := source d b (e i)
  let Q (i : G) := spinX (y i)
  let B (i : G) := probe (e i).castSucc (y i)
  let S (i : G) := zone (e i) (R+1)
  have hh (i : G) := hg i i.property
  have brackets (i : G) : ∃ l z : Fin (n+1), l < e i ∧ e i < z ∧
      (e i).val ≤ l.val+R ∧ z.val ≤ (e i).val+R ∧
      ‖edgePart u l‖ ≤ 9*γ ∧ ‖edgePart u z‖ ≤ 9*γ := by
    have hmiss : e i ∉ missedBonds n R γ ω :=
      fun h => (hh i).2.2.1 (mem_filter.mp h).2
    exact brackets_of_not_missed ω (hh i).1 (hh i).2.1 hmiss
  choose r z hr hz hr' hz' h₁ h₂ using brackets
  have hscale : 36*|t| *γ ≤ 4*a := by
    rw [abs_of_nonneg ht]
    nlinarith only [hγ,ha,hs]
  choose X hw using fun i : G =>
    prepare u (hr i) (hz i) (hr' i) (hz' i) (h₁ i) (h₂ i) hR (hh i).1 hc hscale
      (b:=b) (hh i).2.2.2
  have hd (i j : G) (h : i ≠ j) : Disjoint (S i) (S j) :=
    far (fun h' => h (Subtype.ext h')) (he _ i.property _ j.property)
  have hq (i j : G) (h : f (e i).castSucc ≤ f (e j).castSucc) :
      Commute (Q i) (star U*X j*U) := by
    have hm := hU.2 _ _ (ho _ i.property _ j.property h)
    rcases (hw j).2.2.2.2.2.2.2 with h|h
    · rwa [h]
    rw [h,mul_neg,neg_mul]
    exact hm.neg_right
  obtain ⟨l,hl,_,hord⟩ := increasing (fun i : G => f (e i).castSucc) univ
  rw [card_univ,Fintype.card_coe] at hl
  rw [←hl]
  apply bound u l X B Q r z S hU.1 ht ha hs hγ
  · intro i _
    obtain ⟨hx,hb,hg,hx',hb',hm,hc',_⟩ := hw i
    exact ⟨hx,hb,hg,hx',hb',hm,hc'⟩
  · exact hord.imp fun _ _ h => hd _ _ h.1
  · intro i _
    exact ⟨spin _,hq i i le_rfl,source_flip (different _ (hR.trans_le (hh i).1))⟩
  apply hord.imp
  intro i j h
  have he' : y i ∉ S j := disjoint_left.mp (hd i j h.1) (source_inside _ (by omega))
  exact ⟨hq i j h.2,other (fun h' => he' (h'.symm ▸ inside (e j) (R+1)))
    (fun h' => he' (h'.symm ▸ (show y j ∈ S j from source_inside _ (by omega))))⟩

#print axioms group_bound

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers.Products

/-! ## A polynomial mesh suffices for exponential overlap bounds

Transfer the local tests, each with a fixed positive margin,
from a nearby date. The overlap itself can be exponentially small. -/
open Finset Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers.Products
noncomputable section
open GaloisForLFunctions.RHTower
open WeakBonds RepeatedGates RepeatedGates.Temporal SpanningDensity.FixedHorizon
open PhysicalLength.LocalWindow
open scoped Classical Topology
variable {n d R : ℕ} {b : Bool} {a t γ c : ℝ}

open OrdinaryTwoLocalGaussianHarmonicChoiGrowthLaw
open private grid near_grid from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.Concentration.UniformOverlap
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
variable {A T η : ℝ}

private theorem change_reading (u : PathShell n) (e : Fin (n+1)) (d : ℕ) (b : Bool)
    (s t : ℝ) :
    readout d b u e s-readout d b u e t ≤ 2*‖unitaryEvolution (pathHamiltonian u) t-
      unitaryEvolution (pathHamiltonian u) s‖ := by
  letI : CStarAlgebra (Reg (n+2)) := {}
  let H := pathHamiltonian u
  let X := spinX e.castSucc
  let B := probe e.castSucc (source d b e)
  let U := unitaryEvolution H s
  let V := unitaryEvolution H t
  have hh : IsSelfAdjoint H := isSelfAdjoint_pathHamiltonian u
  have hu : unitaryEvolution H (-s)=star U := EigenlineSignals.adjoint_evolution ⟨_,hh⟩ s
  have hv : unitaryEvolution H (-t)=star V := EigenlineSignals.adjoint_evolution ⟨_,hh⟩ t
  have h := unitary_conjugation_norm_sub_le (star U) (star V) X
    (Unitary.star_mem (unitaryEvolution_mem_unitary hh s)) (Unitary.star_mem (unitaryEvolution_mem_unitary hh t))
  rw [star_star,star_star,←star_sub,norm_star,norm_sub_rev U V,show ‖X‖=1 from norm_finitePauliMatrix _,
    mul_one] at h
  apply (abs_sub_abs_le_abs_sub (response d b u e s) (response d b u e t)).trans
  rw [response,response,signal,signal,hu,hv,←Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  apply (_root_.RHTower.norm_normalizedTrace_sub_le_l2OpNorm _ _).trans
  change ‖star U*X*U*B-star V*X*V*B‖ ≤ 2*‖V-U‖
  rw [←sub_mul]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (norm_probe _ _) (norm_nonneg _)).trans
    ((mul_one _).le.trans h))

def score (n : ℕ) (t : ℝ) (ω : PathPauliDisorder) (U : Reg (n+2)) :=
  ‖inner ℂ (choiVector (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t))
      (choiVector U)‖

def Ordered (w : Calls (n+2)) (d : ℕ) (b : Bool) (s : Finset (Fin (n+1))) :=
  ∃ f : Fin (n+2) → ℕ, ∀ i ∈ s, ∀ j ∈ s, f i.castSucc ≤ f j.castSucc →
    j.castSucc ∉ inputs w (source d b i)

private theorem resolved (d : ℕ) (b : Bool) (ha : 0 < A) (hT : A ≤ T) (hp : 0 < η) :
    ∃ a > 0, a ≤ 1/8 ∧ ∃ γ > 0, 4*(36*γ)*T ≤ a^2 ∧ ∃ R : ℕ, d < R ∧
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T,
        ((missing (readout d b) n R γ (8*a) t ω).card:ℝ) < 16*η*(n+1:ℕ) := by
  obtain ⟨c,hc,hgood⟩ := window_tail (X:=readout d b) (r:=d+1) (T:=T) (localized d b)
    (fun {_} e t => measurable_readout d b e t)
    (fun {_} _ _ _ => abs_nonneg _) (by norm_num) ha hp (gaussian_signal d b ha hp)
  let a := min (1/8) (c/16)
  have ha' : 0 < a := by unfold a;positivity
  have hc' : 16*a ≤ c := by linarith only [show a ≤ c/16 from min_le_right ..]
  let γ := min (c/(72*(|T|+1))) (a^2/(144*(|T|+1)))
  have hg : 0 < γ := by unfold γ;positivity
  have hn : 72*(|T|+1)*γ ≤ c := by
    rw [mul_comm,←le_div_iff₀ (by positivity : 0 < 72*(|T|+1))]
    exact min_le_left ..
  have hw : 4*(36*γ)*T ≤ a^2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 144*(|T|+1))).mp
      (show γ ≤ a^2/(144*(|T|+1)) from min_le_right ..)
    linarith only [hh,hg,mul_le_mul_of_nonneg_left (le_abs_self T) hg.le]
  obtain ⟨R,hR,hbad⟩ := hgood γ hg hn
  refine ⟨a,ha',min_le_left ..,γ,hg,hw,R,by omega,?_⟩
  let F (n : ℕ) (t : ℝ) := {ω | 16*η*(n+1:ℕ) ≤
    ((missing (readout d b) n R γ c t ω).card:ℝ)}
  have hr := PhysicalLength.grid_avoid hT F
    (PhysicalLength.LocalWindow.exponential (M:=0) ha hp F hbad (fun _ _ _ _ h => h.trans_eq (add_zero _).symm))
  obtain ⟨C,hC,hbound⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max (T-A) (4*C/(4*a)))
  filter_upwards [hr,hbound] with ω hω hnorm
  filter_upwards [hω,hnorm,eventually_ge_atTop n₀,eventually_ge_atTop 2] with n hmesh hH hnn hn₂
  intro t ht
  have hlarge := hn₀.trans_le (Nat.cast_le.mpr hnn)
  have hnpos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨j,hj⟩ := near_grid ht hnpos ((le_max_left ..).trans_lt hlarge)
  let s := grid A T n j.val
  let u := pathPauliDisorderShell ω n
  have hv : ‖unitaryEvolution (pathHamiltonian u) t-unitaryEvolution (pathHamiltonian u) s‖ ≤ 4*a := by
    apply (norm_unitaryEvolution_time_sub_le (isSelfAdjoint_pathHamiltonian u) t s).trans
    apply (mul_le_mul hH hj (abs_nonneg _) (mul_nonneg hC.le (Nat.cast_nonneg _))).trans
    have hK := (div_lt_iff₀ (by positivity : 0<4*a)).mp ((le_max_right ..).trans_lt hlarge)
    have hN : (n:ℝ)+2 ≤ 2*n := by exact_mod_cast (show n+2 ≤ 2*n by omega)
    have h := mul_le_mul_of_nonneg_left hN hC.le
    rw [Nat.cast_add,Nat.cast_ofNat,mul_one_div,div_le_iff₀ (sq_pos_of_pos hnpos)]
    nlinarith only [h,mul_le_mul_of_nonneg_right hK.le hnpos.le]
  have hsub : missing (readout d b) n R γ (8*a) t ω ⊆ missing (readout d b) n R γ c s ω := by
    intro e he
    refine mem_filter.mpr ⟨mem_univ _,fun hh => (mem_filter.mp he).2 ⟨hh.1,hh.2.1,hh.2.2.1,?_⟩⟩
    have h := (change_reading u e d b s t).trans (mul_le_mul_of_nonneg_left hv two_pos.le)
    have hh' : c ≤ readout d b u e s := hh.2.2.2
    change 8*a ≤ readout d b u e t
    linarith only [h,hh',hc']
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans_lt (lt_of_not_ge (hmesh j))

theorem rate (d : ℕ) (b : Bool) (ha : 0 < A) (hT : A ≤ T) (hp : 0 < η) :
    ∃ β > 0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T,
      ∀ (w : Calls (n+2)) U, Compatible w U → Real.exp (-β*(n+1:ℕ)) < score n t ω U →
        ∀ s, Ordered w d b s → (s.card:ℝ) < η*(n+1:ℕ) := by
  obtain ⟨a,ha',hsmall,γ,hg,hw,R,hR,hgood⟩ := resolved d b ha hT (show 0 < η/32 by positivity)
  let L := 2*(R+1)+2
  have hL : 0 < L := by unfold L;omega
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  let β := a^2/2*(η/2/L)
  refine ⟨β,by unfold β;positivity,?_⟩
  filter_upwards [hgood] with ω ho
  filter_upwards [ho] with n hn
  rintro t ht w U hU hh s ⟨f,hf⟩
  let N : ℝ := (n+1:ℕ)
  let F := missing (readout d b) n R γ (8*a) t ω
  have h : (s.card:ℝ) ≤ (F.card:ℝ)+L*(η/2/L*N) := by
    apply colors hL
    intro G hG he
    have hs : G ⊆ s := fun _ h => (mem_sdiff.mp (hG h)).1
    have hm := group_bound hU (ha.le.trans ht.1) hR ha' hsmall le_rfl
      ((mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 4*(36*γ))).trans hw)
      (G:=G) (fun _ h => of_not_not fun h' => (mem_sdiff.mp (hG h)).2
        (mem_filter.mpr ⟨mem_univ _,h'⟩)) he f (fun _ h _ h' => hf _ (hs h) _ (hs h'))
    have hlt := Real.exp_lt_exp.mp (hh.trans_le hm)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < a^2/2)
    change -β*N < -(a^2/2)*G.card at hlt
    unfold β at hlt
    linarith only [hlt]
  rw [show (L:ℝ)*(η/2/L*N)=η/2*N by field_simp] at h
  have h' : (F.card:ℝ) < 16*(η/32)*N := hn t ht
  change (s.card:ℝ) < η*N
  linarith only [h,h']

#print axioms rate

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers.Products
