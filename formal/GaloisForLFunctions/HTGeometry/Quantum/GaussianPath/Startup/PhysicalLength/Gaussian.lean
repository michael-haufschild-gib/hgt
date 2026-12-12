import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.PhysicalLength.Positions
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.Concentration.WindowSignal
import GaloisForLFunctions.HTGeometry.DisjointPacketSpectrum
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.PhysicalLength.Calibration
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.BondProbability

/-! # Removing the exterior from a cut test

At a separated packet the only part of the tested prefix that
matters is its intersection with the packet. Weak boundary bonds
give a deterministic error bound for arbitrary changes outside. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
variable {k : ℕ} {a b : Fin (n+1)}
open WeakBonds Subregister AccuracyScales.TenthPlateau
open SpanningDensity.FixedHorizon

theorem supported_origin {d : ℕ} (S : Finset (Fin d)) (H : Reg d)
    (hs : IsSiteSupported S H) (hh : IsSelfAdjoint H) :
    ∃ A : Reg S.card, IsSelfAdjoint A ∧ H=place S.equivFin.symm A := by
  obtain ⟨B,hB⟩ := exists_liftLocalMatrix_of_isSiteSupported hs
  have hb : B.IsHermitian := isHermitian_of_isHermitian_liftLocalMatrix S (hB ▸ hh.isHermitian)
  let f := Equiv.arrowCongr S.equivFin.symm (Equiv.refl Bool)
  let A := Matrix.reindexAlgEquiv ℂ ℂ f.symm B
  have ha : A.IsHermitian := isHermitian_reindex f.symm hb
  have he : Matrix.reindexAlgEquiv ℂ ℂ f A=B := by
    ext x y
    simp [A,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply]
  refine ⟨A,ha,?_⟩
  unfold place
  rw [hB,he]

private theorem split_at_left (r : ℕ) {e : Fin (n+1)} (ha : a<e) (hb : e<b)
    {L X R : Reg (n+2)} (hl : IsSiteSupported (leftBlock a) L)
    (hm : IsSiteSupported (middleBlock a b) X) (hr : IsSiteSupported (rightBlock b) R) (t : ℝ) :
    reading r (leftBlock e) (unitaryEvolution (X+(L+R)) t) =
      reading r (leftBlock e \ leftBlock a) (unitaryEvolution (X+(L+R)) t) := by
  have hs : (leftBlock a) ⊆ leftBlock e := Finset.Iic_subset_Iic.mpr ha.le
  have hX : middleBlock a b ⊆ (leftBlock a)ᶜ := by
    intro i hi
    exact mem_compl.mpr (fun h => (mem_Ioc.mp hi).1.not_ge (mem_Iic.mp h))
  have hR : rightBlock b ⊆ (leftBlock a)ᶜ := by
    intro i hi
    have hle : a.castSucc < b.castSucc := ha.trans hb
    exact mem_compl.mpr (fun h => (hle.trans (mem_Ioi.mp hi)).not_ge (mem_Iic.mp h))
  have hzr := (IsSiteSupported.mono hX hm).add (IsSiteSupported.mono hR hr)
  have hd : Disjoint (leftBlock a) (leftBlock a)ᶜ :=
    Finset.subset_compl_iff_disjoint_left.mp le_rfl
  rw [show X+(L+R)=L+(X+R) from add_left_comm ..,
    unitaryEvolution_add_of_isSiteSupported_disjoint hd hl hzr]
  exact discard_left r (isSiteSupported_unitaryEvolution hl t)
    (isSiteSupported_unitaryEvolution hzr t) hs

theorem isolated (r : ℕ) {e : Fin (n+1)} (ha : a<e) (hb : e<b)
    (u : PathShell n) {A : Reg k} (f : Fin k ≃ ↥(middleBlock a b))
    (hv : IsSelfAdjoint A) {T : Finset (Fin k)}
    (ht : ∀ i, (f i).val ∈ (leftBlock e \ leftBlock a) ↔ i ∈ T)
    (t : ℝ) :
    reading r (leftBlock e) (unitaryEvolution
      (place f A+(packet u (leftBlock a)+packet u (rightBlock b))) t) =
      reading r T (unitaryEvolution A t) := by
  let M := middleBlock a b
  let O := packet u (leftBlock a)+packet u (rightBlock b)
  have hM : IsSiteSupported M (place f A) := isSiteSupported_liftLocalMatrix M _
  have hl : leftBlock a ⊆ Mᶜ := fun _ h =>
    mem_compl.mpr fun h' => (mem_Ioc.mp h').1.not_ge (mem_Iic.mp h)
  have hr : rightBlock b ⊆ Mᶜ := fun _ h =>
    mem_compl.mpr fun h' => (mem_Ioi.mp h).not_ge (mem_Ioc.mp h').2
  have ho : IsSiteSupported Mᶜ O :=
    (IsSiteSupported.mono hl (packet_supported ..)).add (IsSiteSupported.mono hr (packet_supported ..))
  have hd : Disjoint M Mᶜ := Finset.subset_compl_iff_disjoint_left.mp le_rfl
  have hj : leftBlock e \ leftBlock a ⊆ M := by
    intro i hi
    obtain ⟨he,hn⟩ := mem_sdiff.mp hi
    exact mem_Ioc.mpr ⟨lt_of_not_ge (mt mem_Iic.mpr hn),(mem_Iic.mp he).trans
      (show e.castSucc ≤ b.castSucc from hb.le)⟩
  have hU : IsSelfAdjoint (place f A) := by
    change star (place f A) = place f A
    ext x y
    rw [Matrix.star_apply]
    have he := congrFun (congrFun hv.star_eq
      (fun i => x (f i).val)) (fun i => y (f i).val)
    rw [Matrix.star_apply] at he
    unfold place liftLocalMatrix
    by_cases h : restrictOutsideConfiguration M x=restrictOutsideConfiguration M y
    · rw [if_pos h.symm,if_pos h]; exact he
    rw [if_neg (Ne.symm h),if_neg h,star_zero]
  have hm := unitaryEvolution_mem_unitary (show IsSelfAdjoint (place f A) from hU) t
  rw [place_evolution] at hm
  have hO := unitaryEvolution_mem_unitary ((packet_selfAdjoint u (leftBlock a)).add
    (packet_selfAdjoint u (rightBlock b))) t
  rw [split_at_left r ha hb (packet_supported ..) hM (packet_supported ..),
    unitaryEvolution_add_of_isSiteSupported_disjoint hd hM ho,place_evolution]
  exact read_inside r f hj ht (unitaryEvolution_mem_unitary hv t)
    (isSiteSupported_unitaryEvolution ho t) (mul_mem hm hO)

def observed (r : ℕ) (u : PathShell n) (e : Fin (n+1)) (t : ℝ) :=
  reading r (leftBlock e) (unitaryEvolution (pathHamiltonian u) t)

private def triplet (u : PathShell n) (a b : Fin (n+1)) :=
  packet u (middleBlock a b)+(packet u (leftBlock a)+packet u (rightBlock b))

private theorem triplet_test (r : ℕ) {e : Fin (n+1)} (ha : a<e) (hb : e<b)
    (u v : PathShell n) (h : packet u (middleBlock a b) = packet v (middleBlock a b)) (t : ℝ) :
    reading r (leftBlock e) (unitaryEvolution (triplet u a b) t) =
    reading r (leftBlock e) (unitaryEvolution (triplet v a b) t) := by
  let M := middleBlock a b
  let f := M.equivFin.symm
  let T := univ.filter fun i => (f i).val ∈ (leftBlock e \ leftBlock a)
  have ht (i) : (f i).val ∈ (leftBlock e \ leftBlock a) ↔ i ∈ T := by simp [T]
  obtain ⟨A,hA,he⟩ := supported_origin M _ (packet_supported u M) (packet_selfAdjoint u M)
  unfold triplet
  rw [←h,he,isolated r ha hb u f hA ht,isolated r ha hb v f hA ht]

private theorem triplet_error (r : ℕ) {e : Fin (n+1)} (ha : a<e) (hb : e<b)
    (u : PathShell n) (t : ℝ) :
    |observed r u e t - reading r (leftBlock e) (unitaryEvolution (triplet u a b) t)| ≤
      2*price r * (r * (|t| * (‖edgePart u a‖ + ‖edgePart u b‖))) := by
  letI : CStarAlgebra (Reg (n+2)) := {}
  have hu := isSelfAdjoint_pathHamiltonian u
  have hv : IsSelfAdjoint (triplet u a b) :=
    (packet_selfAdjoint ..).add ((packet_selfAdjoint ..).add (packet_selfAdjoint ..))
  have he : pathHamiltonian u - triplet u a b=edgePart u a+edgePart u b := by
    unfold triplet
    rw [add_left_comm,←add_assoc]
    exact sub_three_packets u (ha.trans hb)
  have hd := norm_unitaryEvolution_sub_le _ _ hu hv t
  rw [he] at hd
  refine (reading_lipschitz r _ (unitaryEvolution_mem_unitary hu t)
    (unitaryEvolution_mem_unitary hv t)).trans ?_
  have := price_pos r
  gcongr
  exact hd.trans (mul_le_mul_of_nonneg_left (norm_add_le ..) (abs_nonneg _))

open private edge_congr packet_congr from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.Concentration.WindowSignal

/-- The error from forgetting every field outside the window is
controlled solely by the two guard bonds. -/
theorem masked (r : ℕ) {R : ℕ} (ω : PathPauliDisorder) (e : Fin (n+1)) (t γ : ℝ)
    (hl : R≤e.val) (hr : e.val+R≤n) (hs : ω∉failedStrips γ R e.val) :
    let j := e.val-R
    let L := 2*R+2
    let ω' := extendWindow j (readWindow j L ω)
    |observed r (pathPauliDisorderShell ω' n) e t-observed r (pathPauliDisorderShell ω n) e t| ≤
      72*price r*r*|t| *γ := by
  intro j L ω'
  classical
  have hmiss : e∉missedBonds n R γ ω := fun h => hs (Finset.mem_filter.mp h).2
  obtain ⟨a,b,ha,hb,hleft,hright,hna,hnb⟩ := brackets_of_not_missed ω hl hr hmiss
  have hrows (i : ℕ) (hi : a.val ≤ i) (hi' : i≤b.val) (d : PathPauliDirections) :
      ω' (i,d)=ω (i,d) := recover_window ω (by dsimp only [j]; omega) (by dsimp only [j,L]; omega) d
  let u := pathPauliDisorderShell ω' n
  let v := pathPauliDisorderShell ω n
  have he := triplet_test r ha hb u v (packet_congr ω' ω a b hrows) t
  have h' := triplet_error r ha hb (pathPauliDisorderShell ω' n) t
  have hab : a.val ≤ b.val := (ha.trans hb).le
  rw [edge_congr ω' ω a (hrows _ le_rfl hab),edge_congr ω' ω b (hrows _ hab le_rfl),he] at h'
  have hf := triplet_error r ha hb v t
  rw [abs_sub_comm] at hf
  have hd := (abs_sub_le _ _ _).trans (add_le_add h' hf)
  have := price_pos r
  refine hd.trans ?_
  have hsm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hna hnb)
      (abs_nonneg t)) (Nat.cast_nonneg r : (0:ℝ) ≤ r)) (show 0≤2*price r by positivity)
  exact (add_le_add hsm hsm).trans_eq (by ring)

#print axioms masked
#print axioms isolated

end
end GaloisForLFunctions.HTGeometry.PhysicalLength

/-! ## Uniform detection at any interior cut

The same bounded calibration works on any path with enough spins
on both sides. All other Gaussian variables may be frozen. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
variable {k : ℕ} {a b : Fin (n+1)}
open WeakBonds Subregister AccuracyScales.TenthPlateau
open SpanningDensity.FixedHorizon
open MeasureTheory ProbabilityTheory
open private prefix_measure from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.BondProbability

def controls {m : ℕ} (F : Fin m ↪ PathLabel n) (i : Fin m) :=
  finitePauliMatrix (pathWord (F i))

private theorem affine_split {m : ℕ} (F : Fin m ↪ PathLabel n)
    (v w : PathShell n) (hv : ∀ i, v (F i)=0)
    (hw : ∀ l, l ∉ Set.range F → w l=v l) :
    pathHamiltonian w=affineHamiltonian (pathHamiltonian v) (controls F) (fun i => w (F i)) := by
  classical
  let p := fun l => l ∈ Set.range F
  letI : Fintype (Subtype p) := Subtype.fintype p
  let f (u : PathShell n) (l : PathLabel n) := (u l:ℂ) • finitePauliMatrix (pathWord l)
  have hz (l : Subtype p) : f v l.val=0 := by
    obtain ⟨i,hi⟩ := l.property
    unfold f;rw [←hi,hv,Complex.ofReal_zero,zero_smul]
  have h (l : {l // ¬p l}) : f w l.val=f v l.val := by
    unfold f; rw [hw _ l.property]
  rw [affineHamiltonian,pathHamiltonian_eq_sum,pathHamiltonian_eq_sum]
  change ∑ l, f w l=(∑ l, f v l)+∑ i, f w (F i)
  rw [←Fintype.sum_subtype_add_sum_subtype p (f w),←Fintype.sum_subtype_add_sum_subtype p (f v)]
  simp only [hz,h,Finset.sum_const_zero,zero_add]
  rw [add_comm (∑ i : Subtype p, f w i.val)]
  exact congrArg ((∑ i : {l // ¬p l}, f v i.val) + ·) ((Equiv.ofInjective F F.injective).sum_comp
    (fun i : Subtype p => f w i.val)).symm

private theorem continuous_observed (r : ℕ) (e : Fin (n+1)) (t : ℝ) :
    Continuous (fun x : PathLabel n → ℝ => observed r (WithLp.toLp 2 x) e t) := by
  letI : CStarAlgebra (Reg (n+2)) := {}
  letI : NormedAlgebra ℚ (Reg (n+2)) := .restrictScalars ℚ ℂ _
  have hC : Continuous (fun x : PathLabel n → ℝ => pathHamiltonian (WithLp.toLp 2 x)) :=
    (pathHamiltonianLM n).continuous_of_finiteDimensional.comp (PiLp.continuous_toLp 2 _)
  exact (continuous_reading r _).comp (NormedSpace.exp_continuous.comp
    ((hC.const_smul (-Complex.I)).const_smul t))

theorem measurable_observed (r : ℕ) (e : Fin (n+1)) (t : ℝ) :
    Measurable (fun ω => observed r (pathPauliDisorderShell ω n) e t) :=
  (continuous_observed r e t).measurable.comp (prefix_measure n).measurable

/-- Integrate a uniform conditional bound over every remaining coupling. -/
theorem sections {m : ℕ} (F : Fin m ↪ PathLabel n) (read : Reg (n+2) → ℝ)
    (hc : Continuous (fun x : PathLabel n → ℝ => read (pathHamiltonian (WithLp.toLp 2 x))))
    (c η : ℝ)
    (hs : ∀ v : PathShell n, (∀ i, v (F i)=0) →
      (Measure.pi (fun _ : Fin m => gaussianReal 0 1))
        {x | |read (affineHamiltonian (pathHamiltonian v) (controls F) x)| ≤ c} ≤
          ENNReal.ofReal η) :
    pathPauliDisorderLaw {ω | |read (pathHamiltonian (pathPauliDisorderShell ω n))|≤c} ≤ ENNReal.ofReal η := by
  classical
  let p := fun l => l ∈ Set.range F
  letI : Fintype (Subtype p) := Subtype.fintype p
  let S := {x : PathLabel n → ℝ | |read (pathHamiltonian (WithLp.toLp 2 x))|≤c}
  have hS : MeasurableSet S :=
    measurableSet_le hc.measurable.abs measurable_const
  let E := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : PathLabel n => ℝ) p).symm
  let f : Fin m ≃ Subtype p := Equiv.ofInjective F F.injective
  let G := MeasurableEquiv.piCongrLeft (fun _ : Subtype p => ℝ) f
  have hE := (measurePreserving_piEquivPiSubtypeProd (fun _ : PathLabel n => gaussianReal 0 1) p).symm
  have hG := measurePreserving_piCongrLeft (fun _ : Subtype p => gaussianReal 0 1) f
  have h0 := (prefix_measure n).measure_preimage hS.nullMeasurableSet
  change pathPauliDisorderLaw ((fun ω => fun l => pathPauliDisorderShell ω n l) ⁻¹' S)≤_
  rw [h0,←hE.measure_preimage hS.nullMeasurableSet,Measure.prod_apply_symm (E.measurable hS)]
  calc
    _ ≤ ∫⁻ _y : {l // ¬p l} → ℝ, ENNReal.ofReal η ∂(Measure.pi fun _ => gaussianReal 0 1) := by
      apply lintegral_mono
      intro y
      let A := (fun x : Subtype p → ℝ => (x,y)) ⁻¹' (E ⁻¹' S)
      have hA : MeasurableSet A := (measurable_id.prodMk measurable_const) (E.measurable hS)
      change (Measure.pi fun _ : Subtype p => gaussianReal 0 1) A ≤ ENNReal.ofReal η
      rw [←hG.measure_preimage hA.nullMeasurableSet]
      let v : PathShell n := WithLp.toLp 2 (E (0,y))
      have hv (i) : v (F i)=0 := by
        change (if h : p _ then (0:Subtype p→ℝ) ⟨F i,h⟩ else _)=0
        rw [dif_pos (show p (F i) from ⟨i,rfl⟩)]; rfl
      refine (measure_mono ?_).trans (hs v hv)
      intro x hx
      let w : PathShell n := WithLp.toLp 2 (E (G x,y))
      have hw (l) (hl : ¬p l) : w l=v l := by
        change (if h : p l then _ else y ⟨l,h⟩)=(if h : p l then _ else y ⟨l,h⟩)
        rw [dif_neg hl,dif_neg hl]
      have hx' (i : Fin m) : w (F i)=x i := by
        change (if h : p _ then G x ⟨F i,h⟩ else _)=x i
        rw [dif_pos (show p (F i) from ⟨i,rfl⟩)]
        change G x (f i) = x i
        exact MeasurableEquiv.piCongrLeft_apply_apply ..
      change |read (pathHamiltonian w)|≤c at hx
      simpa only [Set.mem_setOf_eq,affine_split F v w hv hw,hx'] using hx
    _ = _ := by simp

private theorem retime (u : PathShell k) (s : ℝ) {t : ℝ} (ht : 0<t) :
    unitaryEvolution (pathHamiltonian ((s/t) • u)) t=unitaryEvolution (pathHamiltonian u) s := by
  have he : pathHamiltonian ((s/t) • u)=(s/t) • pathHamiltonian u :=
    map_smul (pathHamiltonianLM k) _ _
  rw [he,unitaryEvolution,unitaryEvolution,smul_comm (-Complex.I) (s/t),smul_smul,
    mul_div_cancel₀ _ ht.ne']

def amplitude (u : PathShell k) (s a : ℝ) := |s|/a * (∑ l, |u l|)

private theorem affordable (u : PathShell k) (s : ℝ) {t A : ℝ} (ha : 0<A) (ht : A≤|t|)
    (i : Fields k) : |assignment ((s/t) • u) i| ≤ amplitude u s A := by
  rcases i with i|i
  · have h : |u i| ≤ ∑ l, |u l| := single_le_sum (f:=fun l => |u l|) (fun j _ => abs_nonneg _) (mem_univ i)
    change |(s/t) * u i| ≤ _
    rw [amplitude,abs_mul,abs_div]
    exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) ha ht) h (abs_nonneg _) (by positivity)
  change |(0:ℝ)| ≤ _
  rw [abs_zero,amplitude]; positivity

/-- The same positive threshold works for every prefix, interior
position, and prescribed time in a fixed positive interval. -/
theorem gaussian_observed {A T η : ℝ} (ha : 0<A) (hη : 0<η) (hr : 0<r) :
    ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ) (e : Fin (n+1)) (t : ℝ), t∈Set.Icc A T →
      r+1≤e.val → e.val+(r+1)≤n →
      pathPauliDisorderLaw {ω | |observed r (pathPauliDisorderShell ω n) e t|≤c} ≤ ENNReal.ofReal η := by
  obtain ⟨u,s,h⟩ := calibration hr
  obtain ⟨c,hc,hg⟩ := gaussian_detector (a:=amplitude u s A) (T:=T)
    r (Fintype.card (Fields (2*r))) h hη
  refine ⟨c,hc,?_⟩
  intro n e t ht hl hu
  have ht' := ha.trans_le ht.1
  let a : Fin (n+1) := ⟨e.val-(r+1),by omega⟩
  let b : Fin (n+1) := ⟨e.val+(r+1),by omega⟩
  have he : a.val+(2*r+2)=b.val := by dsimp only [a,b]; omega
  have h₁ : a<e := by change e.val-(r+1)<e.val; omega
  have h₂ : e<b := by change e.val<e.val+(r+1); omega
  apply sections (slots he) (fun H => reading r (leftBlock e) (unitaryEvolution H t))
    (continuous_observed r e t)
  intro v hv
  apply hg _ _ _ _ (isSelfAdjoint_pathHamiltonian v)
    (fun i => (finitePauliMatrix_isHermitian _).isSelfAdjoint) (fun i => (norm_finitePauliMatrix _).le)
    t (by rw [abs_of_pos ht']; exact ht.2) (fun i => assignment ((s/t) • u) (labelMap _ i))
    (fun i => affordable u s ha (by rw [abs_of_pos ht']; exact ht.1) _)
  have hf (i) : (sites he i).val ∈ (leftBlock e \ leftBlock a) ↔ i ∈ leftBlock (middle r) := by
    simp only [leftBlock,mem_sdiff,mem_Iic]
    change e.val-(r+1)+1+i.val≤e.val ∧ ¬e.val-(r+1)+1+i.val≤e.val-(r+1) ↔ i.val≤r
    omega
  unfold detector affineHamiltonian
  rw [insert_block he,outside_zero he v hv,add_comm (packet v (leftBlock a)+packet v (rightBlock b)),
    isolated r h₁ h₂ v (sites he) (isSelfAdjoint_pathHamiltonian _) hf,retime _ _ ht']
  exact le_abs_self _

#print axioms gaussian_observed

end
end GaloisForLFunctions.HTGeometry.PhysicalLength
