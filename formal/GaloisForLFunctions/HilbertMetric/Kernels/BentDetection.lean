import GaloisForLFunctions.HTGeometry.ConstraintRelativity.SecondOrderExtension
import GaloisForLFunctions.HilbertMetric.Kernels.BentJets

/-!
# Detection threshold for the bent configuration

For d nonzero transverse bends, the same targets that have a singular
inverse Gram energy are detectable with exactly d+6 states on arbitrary
triples of coefficients. On input already promised compatible, one
scalar state suffices.
-/

namespace HilbertMetric.BentConfiguration
open HTGeometry.ConstraintRelativity
open HTGeometry.ConstraintRelativity.SecondOrder
open Filter Topology Module Continuation
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- All discrepancies. The constant row is centred at site zero and
its common shift records the mixed equation. -/
def defects (l : ι → ℝ) : Jet ℝ (Sites ι) →ₗ[ℝ] (Row ι × ℝ × ℝ) where
  toFun x := (fun j => x.1 j - x.1 (.inl 0) + residue third (coupling l) x, deviation x.2.1)
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,Prod.mk_add_mk]
    refine Prod.ext ?_ rfl
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro c x
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,RingHom.id_apply,Prod.smul_mk]
    refine Prod.ext ?_ rfl
    funext j
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem defects_surjective (l : ι → ℝ) : Function.Surjective (defects l) := by
  rintro ⟨w,p,q⟩
  let u : Row ι := fun s => match s with
    | .inl r => ![0,0,p,q] r
    | .inr _ => 0
  let v := data (w (.inl 0) + coupling l u) (0 : ι → ℝ)
  refine ⟨(w,u,v),?_⟩
  have he : residue third (coupling l) (w,u,v) = w (.inl 0) := by
    change third v - coupling l u = _
    unfold v
    rw [third_data,add_sub_cancel_right]
  apply Prod.ext
  · funext j
    change w j - w (.inl 0) + residue third (coupling l) (w,u,v) = _
    rw [he,sub_add_cancel]
  · change deviation u = (p,q)
    simp [deviation,u]

theorem defects_kernel (l : ι → ℝ) :
    LinearMap.ker (defects l) = jets (slopes ι) third (coupling l) := by
  apply SetLike.ext
  intro x
  rw [LinearMap.mem_ker]
  change ((fun j => x.1 j - x.1 (.inl 0) + residue third (coupling l) x),deviation x.2.1) =
    ((0 : Row ι),0) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨he,hu⟩
    have hz : residue third (coupling l) x = 0 := by simpa using congrFun he (.inl 0)
    refine ⟨⟨x.1 (.inl 0),?_⟩,LinearMap.mem_ker.mpr hu,sub_eq_zero.mp hz⟩
    funext j
    simpa [hz,sub_eq_zero] using congrFun he j
  · rintro ⟨⟨c,hc⟩,hu,hv⟩
    have hz : residue third (coupling l) x = 0 := sub_eq_zero.mpr hv
    exact ⟨by funext j; simp [hc,hz],LinearMap.mem_ker.mp hu⟩

theorem defect_dimension (l : ι → ℝ) :
    finrank ℝ (Jet ℝ (Sites ι) ⧸ jets (slopes ι) third (coupling l)) = Fintype.card ι + 6 := by
  rw [← defects_kernel,(LinearMap.quotKerEquivOfSurjective _ (defects_surjective l)).finrank_eq,
    finrank_prod,finrank_prod,finrank_self,finrank_pi,Fintype.card_sum,Fintype.card_fin]
  omega

variable [DecidableEq ι]

/-- The missing quadratic coefficient forces all ambient discrepancies
into the state space of any experiment retaining it. -/
theorem spike_threshold {l : ι → ℝ} (hl : ∀ i, l i ≠ 0) (n : ℕ) :
    retains (multiply (slopes ι) third (coupling l)) (jets (slopes ι) third (coupling l))
      (spike (data 1 0)) n ↔ Fintype.card ι + 6 ≤ n := by
  rw [memory (parameters hl) (third_data 1 0),defect_dimension,orthogonal_slopes]
  have h := ((slopes ι).submoduleOf (slopes ι)).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe (le_refl (slopes ι))).finrank_eq] at h
  have hz := Nat.add_right_cancel (h.trans (Nat.zero_add _).symm)
  rw [hz,add_zero]

private theorem detect_shift {V I : Type*} [AddCommGroup V] [Module ℝ V]
    (T : I → V →ₗ[ℝ] V) (A : Submodule ℝ V) {x d : V} {r : ℝ} (h : x - r • d ∈ A) (n : ℕ) :
    retains T A x n ↔ r ≠ 0 ∧ retains T A d n := by
  constructor
  · rintro ⟨N,hn,hs,hx,hf,hr⟩
    have he : r • d ∉ N := fun e => hx (by simpa using N.add_mem (hn h) e)
    exact ⟨fun e => he (by simp [e]),N,hn,hs,fun g => he (N.smul_mem _ g),hf,hr⟩
  · rintro ⟨e,N,hn,hs,hd,hf,hr⟩
    refine ⟨N,hn,hs,fun hx => hd ((N.smul_mem_iff e).mp ?_),hf,hr⟩
    simpa only [sub_sub_cancel] using N.sub_mem hx (hn h)

theorem detection {l : ι → ℝ} (hl : ∀ i, l i ≠ 0) (a : ι → ℝ) (μ : ℝ) (n : ℕ) :
    retains (multiply (slopes ι) third (coupling l)) (jets (slopes ι) third (coupling l))
      (target a μ) n ↔ price l a μ ≠ 0 ∧ Fintype.card ι + 6 ≤ n := by
  have h : target a μ - (μ-pairing l a) • spike (data 1 (0 : ι → ℝ)) ∈
      jets (slopes ι) third (coupling l) := by
    refine ⟨⟨0,by simp [target,spike]⟩,by simpa [target,spike] using data_slope a,?_⟩
    simp [target,spike,third_data,coupling_data]
  rw [detect_shift _ _ h,spike_threshold hl,Ne,Ne,sub_eq_zero,price_eq_zero_iff]

/-- A common constant, affine horizontal slopes and unrestricted second
coefficients. -/
def plausible (ι : Type*) : Submodule ℝ (Jet ℝ (Sites ι)) :=
  jets (slopes ι) 0 0

omit [Fintype ι] [DecidableEq ι] in
theorem mem_plausible (x : Jet ℝ (Sites ι)) :
    x ∈ plausible ι ↔ (∃ c : ℝ, x.1 = c • (1 : Row ι)) ∧ x.2.1 ∈ slopes ι :=
  ⟨fun hx => ⟨hx.1,hx.2.1⟩,fun h => ⟨h.1,h.2,rfl⟩⟩

omit [DecidableEq ι] in
/-- On compatible inputs every continuation of the readout is proportional
to the readout itself. -/
theorem scalar_action (l : ι → ℝ) (x : Jet ℝ (Sites ι)) (hx : x ∈ plausible ι)
    (a : jets (slopes ι) third (coupling l)) :
    residue third (coupling l) (multiply (slopes ι) third (coupling l) a x) =
      a.val.1 (.inl 0) * residue third (coupling l) x := by
  obtain ⟨c,hc⟩ := hx.1
  obtain ⟨b,hb⟩ := a.property.1
  have he := isotropic _ a.property.2.1 _ hx.2.1
  have hv : third a.val.2.2 = coupling l a.val.2.1 := a.property.2.2
  simp [multiply,times,hc,hb,residue,he,hv]
  ring

omit [DecidableEq ι] in
/-- The compatibility promise removes exactly one scalar equation. -/
theorem scalar_test (l : ι → ℝ) (x : Jet ℝ (Sites ι)) (hx : x ∈ plausible ι) :
    x ∈ jets (slopes ι) third (coupling l) ↔ residue third (coupling l) x = 0 :=
  ⟨fun h => sub_eq_zero.mpr h.2.2,fun e => ⟨hx.1,hx.2.1,sub_eq_zero.mp e⟩⟩

/-- Every site can by itself change the readout by one unit without
affecting any other site. -/
private theorem correct_one {l : ι → ℝ} (hl : ∀ i, l i ≠ 0) (i : Sites ι) :
    ∃ p q : ℝ, p • SecondOrder.axis ℝ i ∈ slopes ι ∧
    third (q • SecondOrder.axis ℝ i) - coupling l (p • SecondOrder.axis ℝ i) = 1 := by
  by_cases h : third (SecondOrder.axis ℝ i) = 0
  · obtain ⟨hu,hb⟩ := (parameters hl).2.2.2 i h
    refine ⟨-(coupling l (SecondOrder.axis ℝ i))⁻¹,0,(slopes ι).smul_mem _ hu,?_⟩
    rw [zero_smul,map_zero,map_smul,smul_eq_mul,neg_mul,inv_mul_cancel₀ hb]
    norm_num
  · refine ⟨0,(third (SecondOrder.axis ℝ i))⁻¹,by simp,?_⟩
    rw [zero_smul,map_zero,map_smul,smul_eq_mul,inv_mul_cancel₀ h,sub_zero]

/-- For at least one transverse site, after imposing a common constant,
the compatible jets are exactly those with affine horizontal slopes. -/
theorem every_proper [Nonempty ι] {l : ι → ℝ} (hl : ∀ i, l i ≠ 0) (u v : Row ι) :
    (∀ S, S ≠ Set.univ → (u,v) ∈ imageOn (sectionJets l) S) ↔ u ∈ slopes ι := by
  constructor
  · intro h
    let S : Set (Sites ι) := Set.range Sum.inl
    have hs : S ≠ Set.univ := by
      obtain ⟨i⟩ := ‹Nonempty ι›
      intro e
      have ht : Sum.inr i ∈ S := by rw [e]; trivial
      obtain ⟨a,ha⟩ := ht
      cases ha
    obtain ⟨⟨w,z⟩,hw,e,_⟩ := h S hs
    have he (r : Fin 4) : w (.inl r) = u (.inl r) := e ⟨r,rfl⟩
    simpa only [mem_slopes,he] using (show w ∈ slopes ι from hw.1)
  · intro hu S hs
    obtain ⟨i,hi⟩ := (Set.ne_univ_iff_exists_notMem S).mp hs
    obtain ⟨p,q,hp,he⟩ := correct_one hl i
    let d := SecondOrder.axis ℝ i
    let c := third v - coupling l u
    refine ⟨(u-c • (p • d),v-c • (q • d)),?_,?_,?_⟩
    · rw [sectionJets,mem_relation]
      refine ⟨(slopes ι).sub_mem hu ((slopes ι).smul_mem _ hp),?_⟩
      rw [map_sub,map_sub,map_smul third c,map_smul (coupling l) c,smul_eq_mul,smul_eq_mul]
      change third (q • d) - coupling l (p • d) = 1 at he
      unfold c
      linear_combination -(third v - coupling l u) * he
    · intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [d,SecondOrder.axis,hji]
    · intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [d,SecondOrder.axis,hji]

/-- Every readout of the missing coefficient recovers the same compatible
space from its failures to commute with the scalar action. -/
theorem recover_plausible {l : ι → ℝ} (hl : ∀ i, l i ≠ 0)
    {f : Dual ℝ (Jet ℝ (Sites ι))}
    (hf : jets (slopes ι) third (coupling l) ≤ LinearMap.ker f)
    (hn : f (spike (data 1 0)) ≠ 0) :
    LinearMap.ker (errors (multiply (slopes ι) third (coupling l))
      (character (slopes ι) third (coupling l) (.inl 0)) f) = plausible ι := by
  rw [error_kernel (parameters hl) (third_data 1 0) hf hn,orthogonal_slopes]
  rfl

/-- The seven extra dimensions in the six-site example are the joint
rank of the commutation errors. The formula holds for any number of bends. -/
theorem error_rank {l : ι → ℝ} (hl : ∀ i, l i ≠ 0)
    {f : Dual ℝ (Jet ℝ (Sites ι))}
    (hf : jets (slopes ι) third (coupling l) ≤ LinearMap.ker f)
    (hn : f (spike (data 1 0)) ≠ 0) :
    finrank ℝ (LinearMap.range (errors (multiply (slopes ι) third (coupling l))
      (character (slopes ι) third (coupling l) (.inl 0)) f)) = Fintype.card ι + 5 := by
  let T := multiply (slopes ι) third (coupling l)
  let S := character (slopes ι) third (coupling l) (.inl 0)
  let d := spike (data 1 (0 : ι → ℝ))
  have hz : errors T S f d = 0 :=
    LinearMap.mem_ker.mp (show d ∈ LinearMap.ker (errors T S f) from by
      rw [recover_plausible hl hf hn,mem_plausible]
      exact ⟨⟨0,by simp [d,spike]⟩, (slopes ι).zero_mem⟩)
  have hs : Function.Surjective (enlarged T S f) := by
    rintro ⟨y,z,v,rfl⟩
    refine ⟨((y - f v) / f d) • d + v,Prod.ext ?_ (Subtype.ext ?_)⟩
    · change f _ = y
      rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_add_cancel]
    · change errors T S f _ = _
      rw [map_add,map_smul,hz,smul_zero,zero_add]
  have he := ((enlarged T S f).quotKerEquivOfSurjective hs).finrank_eq
  rw [enlarged_scalar, (responses T f).quotKerEquivRange.finrank_eq,
    finrank_prod,finrank_self] at he
  have e := rank_gap (parameters hl) (third_data 1 0) hf hn
  rw [orthogonal_slopes,defect_dimension] at e
  have h := ((slopes ι).submoduleOf (slopes ι)).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe (le_refl (slopes ι))).finrank_eq] at h
  have hu := Nat.add_right_cancel (h.trans (Nat.zero_add _).symm)
  rw [hu,add_zero] at e
  rw [show finrank ℝ (LinearMap.range (responses T f)) = Fintype.card ι + 6 from e] at he
  change finrank ℝ (LinearMap.range (errors T S f)) = _
  omega

/-- Equal length bends, equal proper images and equal leading spaces, yet
one joint response costs a finite amount and the other has a pole. -/
theorem six_sites :
    let l : Fin 2 → ℝ := ![1,7]
    let m : Fin 2 → ℝ := ![5,5]
    let a : Fin 2 → ℝ := ![1,-1]
    sqLength l = sqLength m ∧
    first (sectionJets l) = first (sectionJets m) ∧
    second (sectionJets l) = second (sectionJets m) ∧
    SameProper (sectionJets l) (sectionJets m) ∧ sectionJets l ≠ sectionJets m ∧
    Tendsto (energy m a 0) (𝓝[≠] (0:ℝ)) (𝓝 2) ∧
    Tendsto (fun t => t^2 * energy l a 0 t) (𝓝[≠] (0:ℝ)) (𝓝 (36/481)) ∧
    ∀ n, retains (multiply (slopes (Fin 2)) third (coupling l))
      (jets (slopes (Fin 2)) third (coupling l)) (target a 0) n ↔ 8 ≤ n := by
  intro l m a
  have hl : ∀ i, l i ≠ 0 := by intro i; fin_cases i <;> norm_num [l]
  have hm : ∀ i, m i ≠ 0 := by intro i; fin_cases i <;> norm_num [m]
  obtain ⟨he,hf,hg⟩ := same_images hl hm
  have hp : price l a 0 = 36/481 := by
    norm_num [price,sqLength,pairing,Fin.sum_univ_two,l,a]
  refine ⟨by norm_num [sqLength,Fin.sum_univ_two,l,m],he,hf,hg,?_,?_,?_,?_⟩
  · intro h
    have e := congrFun (jets_injective h) 0
    norm_num [l,m] at e
  · have h : pairing m a = 0 := by norm_num [pairing,Fin.sum_univ_two,m,a]
    have ha : sqLength a = 2 := by norm_num [sqLength,Fin.sum_univ_two,a]
    simpa only [h,ha] using matched_energy_limit m a
  · rw [← hp]
    exact scaled_energy_limit _ _ _
  · intro n
    rw [detection hl,hp]
    norm_num

end
end HilbertMetric.BentConfiguration
