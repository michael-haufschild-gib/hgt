import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.RetimedCurves
import GaloisForLFunctions.HTGeometry.FiniteLindemannWeierstrass
import GaloisForLFunctions.HTGeometry.RittLinearizerRittForm
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Charts
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Packets

/-! # Two constrained phase lists sharing a clock

Over the algebraic functions on a curve, adjoining a single clock
can lose only one independent phase. If each endpoint loses a phase,
a constant lag forces the clock itself to be algebraic. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed
noncomputable section
open Filter Topology Set
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.DifferentialPhases
variable {I J : Type} [Fintype I] [Fintype J]
open private dimension_one from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.GermPhases
open Finset

private theorem subset_of_cover {F X U V W : Type} [Field F] [Field X] [Algebra F X]
    {x : U → X} {σ : W → U} (hi : AlgebraicIndependent F (x ∘ σ))
    (e : V → U) (he : Function.Injective e) (h : ∀ j, ∃ i, σ i=e j) :
    AlgebraicIndependent F (x ∘ e) := by
  choose f hf using h
  have hf' : Function.Injective f := fun i j hij =>
    he ((hf i).symm.trans ((congrArg σ hij).trans (hf j)))
  rw [show x ∘ e=(x ∘ σ) ∘ f from funext fun i => congrArg x (hf i).symm]
  exact hi.comp f hf'

/-- Deleting at most one element of a disjoint union preserves a whole list. -/
private theorem whole {F X : Type} [Field F] [Field X] [Algebra F X]
    (x : I ⊕ J → X) (σ : Fin (Fintype.card (I ⊕ J)+1-2) → I ⊕ J)
    (hi : AlgebraicIndependent F (x ∘ σ)) :
    AlgebraicIndependent F (x ∘ Sum.inl) ∨ AlgebraicIndependent F (x ∘ Sum.inr) := by
  classical
  have hs : Function.Injective σ := fun i j hij => hi.injective (congrArg x hij)
  have hc : (univ.image σ)ᶜ.card ≤ 1 := by
    rw [card_compl,card_image_of_injective _ hs,card_univ,Fintype.card_fin]
    omega
  by_cases h : ∀ i, ∃ k, σ k=Sum.inl i
  · exact Or.inl (subset_of_cover hi _ (fun _ _ h => Sum.inl.inj h) h)
  push Not at h
  obtain ⟨i,hi'⟩ := h
  refine Or.inr (subset_of_cover hi _ (fun _ _ h => Sum.inr.inj h) ?_)
  intro j
  by_contra! hj
  have hx : Sum.inl i ∈ (univ.image σ)ᶜ :=
    mem_compl.mpr fun hm => by
      obtain ⟨k,_,hk⟩ := mem_image.mp hm
      exact hi' k hk
  have hy : Sum.inr j ∈ (univ.image σ)ᶜ :=
    mem_compl.mpr fun hm => by
      obtain ⟨k,_,hk⟩ := mem_image.mp hm
      exact hj k hk
  cases card_le_one_iff.mp hc hx hy

private theorem restrict_curve {U : Type} (L : IntermediateField curveField MeroGerm)
    (x : U → MeroGerm) (hi : AlgebraicIndependent L x) :
    AlgebraicIndependent curveField x := by
  refine algebraicIndependent_iff.mpr ?_
  intro p hp
  let φ := algebraMap curveField L
  apply MvPolynomial.map_injective φ φ.injective
  rw [map_zero]
  apply algebraicIndependent_iff.mp hi
  change MvPolynomial.eval₂ L.subtype _ (p.map φ)=0
  rw [MvPolynomial.eval₂_map]
  exact hp

/-- An independent list of actions in a field of transcendence degree
at most two forces at least one whole block of independent exponentials. -/
private theorem ax_blocks [Nonempty I] (f : I ⊕ J → ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) (L : IntermediateField curveField MeroGerm)
    (hL : Algebra.trdeg curveField L ≤ 1)
    (hx : ∀ i, ofMero (f i) (hf i).meromorphicAt ∈ L)
    (hi : ∀ m : I ⊕ J → ℤ, (∃ c : ℂ, algebraMap ℂ MeroGerm c=
      ∑ i, m i • ofMero (f i) (hf i).meromorphicAt) → m=0) :
    let y := fun i => ofMero (fun z => Complex.exp (f i z)) (hf i).cexp.meromorphicAt
    AlgebraicIndependent curveField (y ∘ Sum.inl) ∨ AlgebraicIndependent curveField (y ∘ Sum.inr) := by
  intro y
  let E := L.restrictScalars ℂ
  letI : FaithfulSMul curveField L :=
    (faithfulSMul_iff_algebraMap_injective curveField L).mpr (algebraMap curveField L).injective
  have hE : Algebra.trdeg ℂ E≤(2:ℕ) := calc
    _ = Algebra.trdeg ℂ curveField+Algebra.trdeg curveField L := (trdeg_add_eq ℂ curveField (A:=L)).symm
    _ ≤ 1+1 := add_le_add dimension_one.le hL
    _ = _ := by norm_num
  let e := (Fintype.equivFin (I ⊕ J)).symm
  have h (m : Fin (Fintype.card (I ⊕ J)) → ℤ)
      (hm : ∃ c : ℂ, algebraMap ℂ MeroGerm c=∑ i, m i • ofMero (f (e i)) (hf (e i)).meromorphicAt) :
      m=0 := by
    obtain ⟨c,hc⟩ := hm
    have hz : m ∘ e.symm = 0 := by
      apply hi
      refine ⟨c,?_⟩
      rw [← e.sum_comp]
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hc
    funext i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun hz (e i)
  obtain ⟨σ,hσ⟩ := independent_phase_subfamily (e.symm (.inl (Classical.arbitrary I)))
    (fun i => f (e i)) (fun i => hf (e i)) E hE h (fun i => hx (e i))
  change AlgebraicIndependent L (y ∘ (e ∘ σ)) at hσ
  exact whole y (e ∘ σ) (restrict_curve L _ hσ)

private def weight (a : I → MeroGerm) (m : I → ℤ) := ∑ i, m i • a i

private theorem combine_weights (a : I → MeroGerm) (b : J → MeroGerm)
    {τ δ : MeroGerm} {x : I ⊕ J → MeroGerm} (hx : ∀ i, x (.inl i)=τ*a i)
    (hy : ∀ j, x (.inr j)=(τ+δ)*b j) (m : I ⊕ J → ℤ) :
    ∑ i, m i • x i=τ*(weight a (m ∘ Sum.inl)+weight b (m ∘ Sum.inr))+
      δ*weight b (m ∘ Sum.inr) := by
  have scale (U : Type) [Fintype U] (l : U → ℤ) (v : U → MeroGerm) (t : MeroGerm) :
      (∑ i, l i • (t*v i))=t*weight v l := by
    rw [weight,mul_sum]
    exact sum_congr rfl fun i _ => by rw [zsmul_eq_mul,zsmul_eq_mul,mul_left_comm]
  rw [Fintype.sum_sum_type]
  simp only [hx,hy]
  rw [scale I (m ∘ Sum.inl) a,scale J (m ∘ Sum.inr) b]
  ring

/-- An algebraic lag between two phase constraints forces both clocks
to be algebraic, provided lag-scaled charges at the second endpoint vary. -/
theorem clock_in_field [Nonempty I] (a : I → MeroGerm) (b : J → MeroGerm)
    (ha : ∀ i, a i ∈ curveField) (hb : ∀ j, b j ∈ curveField)
    {τ δ : MeroGerm} (hd : δ ∈ curveField)
    (hn : ∀ m : I → ℤ, (∑ i, m i • a i)=0 → m=0)
    (hv : ∀ m : J → ℤ, (∃ c : ℂ, algebraMap ℂ MeroGerm c=δ*(∑ j, m j • b j)) → m=0)
    (f : I ⊕ J → ℂ → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0)
    (h₁ : ∀ i, ofMero (f (.inl i)) (hf (.inl i)).meromorphicAt=τ*a i)
    (h₂ : ∀ j, ofMero (f (.inr j)) (hf (.inr j)).meromorphicAt=(τ+δ)*b j)
    (hleft : ¬AlgebraicIndependent curveField
      (fun i => ofMero (fun z => Complex.exp (f (.inl i) z)) (hf (.inl i)).cexp.meromorphicAt))
    (hright : ¬AlgebraicIndependent curveField
      (fun j => ofMero (fun z => Complex.exp (f (.inr j) z)) (hf (.inr j)).cexp.meromorphicAt)) :
    τ ∈ curveField := by
  by_contra hτ
  let L := IntermediateField.adjoin curveField (range fun _ : Fin 1 => τ)
  have hL : Algebra.trdeg curveField L≤1 := by
    simpa only [Cardinal.mk_fin,Nat.cast_one] using
      trdeg_intermediateFieldAdjoin_range_le (F:=curveField) (fun _ : Fin 1 => τ)
  have ht : τ ∈ L := IntermediateField.subset_adjoin _ _ (mem_range_self (0:Fin 1))
  have hin (u : MeroGerm) (hu : u ∈ curveField) : u ∈ L := L.algebraMap_mem (⟨u,hu⟩:curveField)
  let x := fun i => ofMero (f i) (hf i).meromorphicAt
  have hx (i) : x i ∈ L := by
    cases i with
    | inl i => rw [show x (.inl i)=_ from h₁ i]; exact L.mul_mem ht (hin _ (ha i))
    | inr j => rw [show x (.inr j)=_ from h₂ j]; exact L.mul_mem (L.add_mem ht (hin _ hd)) (hin _ (hb j))
  refine (ax_blocks f hf L hL hx ?_).elim hleft hright
  rintro m ⟨c,hc⟩
  let A := weight a (m ∘ Sum.inl)
  let B := weight b (m ∘ Sum.inr)
  have he : algebraMap ℂ MeroGerm c=τ*(A+B)+δ*B :=
    hc.trans (combine_weights a b (x:=x) h₁ h₂ m)
  have hB : B ∈ curveField := curveField.sum_mem fun j _ => curveField.zsmul_mem (hb j) _
  have hsum : A+B=0 := by
    by_contra hne
    apply hτ
    have hA : A ∈ curveField := curveField.sum_mem fun i _ => curveField.zsmul_mem (ha i) _
    rw [show τ=(algebraMap ℂ MeroGerm c-δ*B)/(A+B) from
      (eq_div_iff hne).mpr (by rw [he,add_sub_cancel_right])]
    exact curveField.div_mem (curveField.sub_mem (curveField.algebraMap_mem _)
      (curveField.mul_mem hd hB)) (curveField.add_mem hA hB)
  rw [hsum,mul_zero,zero_add] at he
  have hr := hv (m ∘ Sum.inr) ⟨c,he⟩
  have hz : B=0 := by simp only [B,weight,hr,Pi.zero_apply,zero_smul,sum_const_zero]
  rw [hz,add_zero] at hsum
  have hl := hn (m ∘ Sum.inl) hsum
  funext i
  cases i with
  | inl i => exact congrFun hl i
  | inr j => exact congrFun hr j

#print axioms clock_in_field
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed

/-! ## Contact polynomials over a curve

A phase test with moving algebraic amplitudes gives a dependence
of the analytic phase germs. For an algebraic clock it also pins
a pair of actions at a constant difference. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed
noncomputable section
open Filter Topology Set
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.DifferentialPhases
variable {I J : Type} [Fintype I] [Fintype J]
open Finset
open GaloisForLFunctions.RHTower (monomial_linearIndependent_of_algebraicIndependent)

private theorem product_germs (f : I → ℂ → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0)
    (d : I → ℕ) (s : Finset I)
    (h : AnalyticAt ℂ (fun z => ∏ i ∈ s, (f i z)^(d i)) 0) :
    (∏ i ∈ s, (ofMero (f i) (hf i).meromorphicAt)^(d i))=
      ofMero _ h.meromorphicAt := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,←ofMero_one,ofMero_eq_iff]
    exact .of_forall fun _ => by simp
  | @insert i s hi ih =>
    have hs : AnalyticAt ℂ (fun z => ∏ j ∈ s, (f j z)^(d j)) 0 :=
      Finset.analyticAt_fun_prod _ fun j _ => (hf j).pow _
    rw [prod_insert hi,ofMero_pow,ih hs,ofMero_mul,ofMero_eq_iff]
    exact .of_forall fun z => by simp only [Pi.mul_apply,Pi.pow_apply,prod_insert hi]

private theorem full_product (x : I → MeroGerm) (d : I →₀ ℕ) :
    (d.prod fun i n => x i ^ n) = ∏ i, x i^(d i) := by
  classical
  apply prod_subset (subset_univ d.support)
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi,pow_zero]

private theorem zero_at_center {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hz : ofMero g hg.meromorphicAt=0) : g 0=0 := by
  have h : g =ᶠ[𝓝 0] fun _ => (0:ℂ) :=
    (hg.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp
      ((ofMero_eq_zero_iff _).mp hz)
  exact h.eq_of_nhds

/-- The amplitudes are algebraic but need not be polynomial in the
new coordinate. A single surviving coefficient rules out independence. -/
theorem constrained (f : I → ℂ → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0)
    (g : J → ℂ → ℂ) (hg : ∀ j, AnalyticAt ℂ (g j) 0)
    (ha : ∀ j, ofMero (g j) (hg j).meromorphicAt ∈ curveField)
    (hn : ∃ j, g j 0≠0) (d : J → I →₀ ℕ) (hd : Function.Injective d)
    (hz : ∀ᶠ t : ℝ in 𝓝 0, ∑ j, g j t*(∏ i, (f i t)^(d j i))=0) :
    ¬AlgebraicIndependent curveField (fun i => ofMero (f i) (hf i).meromorphicAt) := by
  intro hi
  let G (j : J) : curveField := ⟨ofMero (g j) (hg j).meromorphicAt,ha j⟩
  let P (j : J) (z : ℂ) := ∏ i, (f i z)^(d j i)
  let T (j : J) (z : ℂ) := g j z*P j z
  have hP (j) : AnalyticAt ℂ (P j) 0 :=
    Finset.analyticAt_fun_prod _ fun i _ => (hf i).pow _
  have hT (j) : AnalyticAt ℂ (T j) 0 := (hg j).mul (hP j)
  have hS : AnalyticAt ℂ (fun z => ∑ j, T j z) 0 := Finset.analyticAt_fun_sum _ fun j _ => hT j
  have hZ := AnalyticAt.eventuallyEq_zero_of_eventually_ofReal_eq_zero hS hz
  have hrel : ∑ j, G j • ((d j).prod fun i n => ofMero (f i) (hf i).meromorphicAt ^ n)=0 := by
    have he (j : J) : G j • ((d j).prod fun i n => ofMero (f i) (hf i).meromorphicAt ^ n)=
        ofMero (T j) (hT j).meromorphicAt := by
      rw [full_product,product_germs f hf _ _ (hP j)]
      exact ofMero_mul (hg j).meromorphicAt (hP j).meromorphicAt
    simp_rw [he]
    rw [sum_germs T _ hS.meromorphicAt,ofMero_eq_zero_iff]
    exact hZ.filter_mono nhdsWithin_le_nhds
  have hl := monomial_linearIndependent_of_algebraicIndependent _ hi d hd
  obtain ⟨j,hj⟩ := hn
  exact hj (zero_at_center (hg j) (congrArg Subtype.val
    (Fintype.linearIndependent_iff.mp hl G hrel j)))

/-- Holomorphic actions with algebraic germs must collide in pairs
modulo constants if the exponential sum vanishes on a real arc. -/
theorem collision (g f : J → ℂ → ℂ) (hg : ∀ j, AnalyticAt ℂ (g j) 0)
    (hf : ∀ j, AnalyticAt ℂ (f j) 0)
    (ha : ∀ j, ofMero (g j) (hg j).meromorphicAt ∈ curveField)
    (hb : ∀ j, ofMero (f j) (hf j).meromorphicAt ∈ curveField)
    (hn : ∃ j, g j 0≠0)
    (hz : ∀ᶠ t : ℝ in 𝓝 0, ∑ j, g j t*Complex.exp (f j t)=0) :
    ∃ i j, i ≠ j ∧ ∃ c : ℂ, ∀ᶠ t : ℝ in 𝓝 0, f i t-f j t=c := by
  by_contra h
  let A (j) : curveField := ⟨ofMero (g j) (hg j).meromorphicAt,ha j⟩
  let G (j : J) (z : ℂ) := g j z*Complex.exp (f j z)
  have hG (j : J) : AnalyticAt ℂ (G j) 0 := (hg j).mul (hf j).cexp
  have hs : AnalyticAt ℂ (fun z => ∑ j, G j z) 0 := Finset.analyticAt_fun_sum _ fun j _ => hG j
  have he := AnalyticAt.eventuallyEq_zero_of_eventually_ofReal_eq_zero hs hz
  have hz' : ∑ j, (A j:MeroGerm)*ofMero (fun z => Complex.exp (f j z))
      (hf j).cexp.meromorphicAt=0 := by
    have heq (j) : (A j:MeroGerm)*ofMero (fun z => Complex.exp (f j z))
        (hf j).cexp.meromorphicAt=ofMero (G j) (hG j).meromorphicAt :=
      ofMero_mul (hg j).meromorphicAt (hf j).cexp.meromorphicAt
    simp_rw [heq]
    rw [sum_germs G _ hs.meromorphicAt,ofMero_eq_zero_iff]
    exact he.filter_mono nhdsWithin_le_nhds
  have hsep (i j : J) (hij : i ≠ j) (c : ℂ) :
      ¬ ((fun z => f i z-f j z) =ᶠ[𝓝[≠] 0] fun _ => c) := by
    intro hh
    have h' := (((hf i).sub (hf j)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_const).mp hh
    have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto 0
    exact h ⟨i,j,hij,c,h'.comp_tendsto ht⟩
  obtain ⟨j,hj⟩ := hn
  have hall := algebraic_action_exponentials f hf (fun i => mem_algebraicClosure_iff.mp (hb i))
    hsep A hz'
  exact hj (zero_at_center (hg j) (congrArg Subtype.val (hall j)))

#print axioms constrained
#print axioms collision
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed

/-! ## The reciprocal constraints from both circuit contacts

A constant nonzero delay on a curve where all charges vary
forces one charge at each endpoint to have constant action. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed
noncomputable section
open Filter Topology Set
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.DifferentialPhases
variable {I J : Type} [Fintype I] [Fintype J]
open Finset
open AlgebraicTimes AlgebraicCurves.ExcursionResonances PathMonodromy ExactContacts
open SpectralJets.IsospectralFrames
variable {k : ℕ}

/-- A real arc with an algebraic complex continuation. -/
def Arc (x : ℝ → ℝ) :=
  ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g 0, ofMero g hg.meromorphicAt ∈ curveField ∧
    ∀ᶠ t : ℝ in 𝓝 0, g t=(x t:ℂ)

/-- Restricted energy gaps in the coordinates of one phase test. -/
def gap (X : ℝ → Couplings k) (l : Levels k) (i : Other l) (t : ℝ) :=
  levels (k+3) (X t) i.val - levels (k+3) (X t) l

def Separates (X : ℝ → Couplings k) :=
  ∀ m : Levels k → ℤ, m ≠ 0 → (∑ i, m i)=0 →
    deriv (fun t => rowValue m (X t)) 0 ≠ 0

private theorem vary {X : ℝ → Couplings k} (hs : Separates X) (l : Levels k)
    (f : Other l → ℂ → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0)
    (h : ∀ i, ∀ᶠ t : ℝ in 𝓝 0, f i t=(gap X l i t:ℂ)) (m : Other l → ℤ)
    (hc : ∃ c : ℂ, algebraMap ℂ MeroGerm c=∑ i, m i • ofMero (f i) (hf i).meromorphicAt) :
    m=0 := by
  obtain ⟨c,hc⟩ := hc
  let u (i : Other l) (z : ℂ) := (m i:ℂ)*f i z
  have hu (i : Other l) : AnalyticAt ℂ (u i) 0 := analyticAt_const.mul (hf i)
  have hv : AnalyticAt ℂ (fun z => ∑ i, u i z) 0 := analyticAt_fun_sum _ fun i _ => hu i
  have hcoeff (i : Other l) : m i • ofMero (f i) (hf i).meromorphicAt =
      ofMero (u i) (hu i).meromorphicAt := by
    rw [zsmul_eq_mul,←map_intCast (algebraMap ℂ MeroGerm),algebraMap_complex_meroGerm,ofMero_mul]
    rfl
  simp_rw [hcoeff] at hc
  rw [sum_germs u _ hv.meromorphicAt,algebraMap_complex_meroGerm,ofMero_eq_iff] at hc
  have hv' : (fun z => ∑ i, u i z) =ᶠ[𝓝 0] fun _ => c :=
    (hv.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp hc.symm
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  let R (t : ℝ) := rowValue (extendRow l m) (X t)
  have hR : ∀ᶠ t in 𝓝 (0:ℝ), (R t:ℂ)=c := by
    filter_upwards [hv'.comp_tendsto ht,Filter.eventually_all.mpr h] with t hx hy
    unfold R
    rw [rowValue,extendRow_value,Complex.ofReal_sum]
    simpa only [Function.comp_apply,u,hy,gap,levels,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_intCast] using hx
  have he : R =ᶠ[𝓝 0] fun _ => R 0 :=
    hR.mono fun _ hh => Complex.ofReal_injective (hh.trans hR.self_of_nhds.symm)
  by_contra hm
  exact hs _ (extendRow_ne _ _ hm) (extendRow_sum _ _) (he.deriv_eq.trans (deriv_const ..))

private theorem amplitude {l : Levels k} {q : Test l} {X : ℝ → Couplings k}
    (ha : ∀ i, Arc (amp q i ∘ X)) (hn : ∃ i, amp q i (X 0)≠0) :
    ∃ g : ↥q.support → ℂ → ℂ, ∃ hg : ∀ i, AnalyticAt ℂ (g i) 0,
      (∀ i, ofMero (g i) (hg i).meromorphicAt ∈ curveField) ∧
      (∃ i, g i 0≠0) ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ i, g i t=(amp q i (X t):ℂ) := by
  choose g hg hg' hgv using ha
  refine ⟨g,hg,hg',?_,Filter.eventually_all.mpr hgv⟩
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,?_⟩
  simpa only [Complex.ofReal_zero,Function.comp_apply] using
    (hgv i).self_of_nhds.trans_ne (Complex.ofReal_ne_zero.mpr hi)

def Relation {l : Levels k} (q : Test l) (X : ℝ → Couplings k) (a : ℝ → ℝ) :=
  ∀ᶠ t : ℝ in 𝓝 0, ∑ i, (amp q i (X t):ℂ)*
    Complex.exp ((-Complex.I*(a t:ℂ))*(rate q i (X t):ℂ))=0

private theorem dependence {l : Levels k} (q : Test l) (X : ℝ → Couplings k) (a : ℝ → ℝ)
    (ha : ∀ i, Arc (amp q i ∘ X)) (hn : ∃ i, amp q i (X 0)≠0)
    (he : Relation q X a)
    (f : Other l → ℂ → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0)
    (h : ∀ i, ∀ᶠ t : ℝ in 𝓝 0, f i t=(-Complex.I*(a t:ℂ))*(gap X l i t:ℂ)) :
    ¬AlgebraicIndependent curveField
      (fun i => ofMero (fun z => Complex.exp (f i z)) (hf i).cexp.meromorphicAt) := by
  obtain ⟨g,hg,hga,hgn,hgv⟩ := amplitude ha hn
  apply constrained (fun i z => Complex.exp (f i z)) (fun i => (hf i).cexp) g hg hga hgn
    (fun i : ↥q.support => i.val) Subtype.val_injective
  filter_upwards [hgv,he,Filter.eventually_all.mpr h] with t hg' he' ht
  refine Eq.trans (sum_congr rfl ?_) he'
  intro j _
  rw [hg' j]
  congr 1
  simp only [ht,←Complex.exp_nat_mul,←Complex.exp_sum,rate,rowValue,charge,extendRow_value,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_intCast,
    Int.cast_natCast,gap,levels,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

/-- The action of a difference of monomials. -/
def Pinned {l : Levels k} (q : Test l) (X : ℝ → Couplings k) (a : ℝ → ℝ) :=
  ∃ i j : ↥q.support, i ≠ j ∧ ∃ r : ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
    a t * (rate q i (X t) - rate q j (X t))=r

private theorem pin {l : Levels k} (q : Test l) (X : ℝ → Couplings k) (a : ℝ → ℝ)
    (ha : ∀ i, Arc (amp q i ∘ X)) (hb : ∀ i, Arc (rate q i ∘ X))
    (hn : ∃ i, amp q i (X 0)≠0) (he : Relation q X a)
    (T : ℂ → ℂ) (hT : AnalyticAt ℂ T 0) (hal : ofMero T hT.meromorphicAt ∈ curveField)
    (ht : ∀ᶠ t : ℝ in 𝓝 0, T t= -Complex.I*(a t:ℂ)) :
    Pinned q X a := by
  obtain ⟨g,hg,hga,hgn,hgv⟩ := amplitude ha hn
  choose b hb hba hbv using hb
  let f (j : ↥q.support) (z : ℂ) := T z*b j z
  have hf (j) : AnalyticAt ℂ (f j) 0 := hT.mul (hb j)
  have hfa (j) : ofMero (f j) (hf j).meromorphicAt ∈ curveField :=
    curveField.mul_mem hal (hba j)
  have hv : ∀ᶠ t : ℝ in 𝓝 0, ∑ i, g i t*Complex.exp (f i t)=0 := by
    filter_upwards [he,hgv,ht,Filter.eventually_all.mpr hbv] with t hz h₁ h₂ h₃
    simpa only [f,h₁,h₂,h₃,Function.comp_apply] using hz
  obtain ⟨i,j,hij,c,hc⟩ := collision g f hg hf hga hfa hgn hv
  let A (t : ℝ) := a t * (rate q i (X t) - rate q j (X t))
  have hA : ∀ᶠ t in 𝓝 (0:ℝ), -Complex.I*(A t:ℂ)=c := by
    filter_upwards [hc,ht,hbv i,hbv j] with t h₁ h₂ h₃ h₄
    simp only [f,h₂,h₃,h₄,Function.comp_apply] at h₁
    rw [A,Complex.ofReal_mul,Complex.ofReal_sub,←mul_assoc,mul_sub]
    exact h₁
  refine ⟨i,j,hij,A 0,hA.mono fun _ h => ?_⟩
  exact Complex.ofReal_injective
    (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) (h.trans hA.self_of_nhds.symm))

private theorem nonempty_other (l : Levels k) : Nonempty (Other l) := by
  have hD : 1 < 2^(k+3) := Nat.one_lt_pow (by omega) (by norm_num)
  let b : Levels k := ⟨0,by omega⟩
  by_cases h : b=l
  · exact ⟨⟨⟨1,hD⟩,fun he => Nat.one_ne_zero (congrArg Fin.val (he.trans h.symm))⟩⟩
  exact ⟨⟨b,h⟩⟩

/-- Each of two contact equations with a constant nonzero lag pins
an integral relative action, even though both dates can move. -/
theorem pins {l m : Levels k} (q : Test l) (p : Test m) (X : ℝ → Couplings k)
    (a b : ℝ → ℝ) (h : AnalyticAt ℝ a 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hba : ∀ᶠ t in 𝓝 0, b t-a t=δ)
    (hs : Separates X)
    (hx : ∀ i, Arc (gap X l i)) (hy : ∀ i, Arc (gap X m i))
    (ha : ∀ i, Arc (amp q i ∘ X)) (hb : ∀ i, Arc (rate q i ∘ X))
    (hc : ∀ i, Arc (amp p i ∘ X)) (hd : ∀ i, Arc (rate p i ∘ X))
    (hn : ∃ i, amp q i (X 0)≠0) (hn' : ∃ i, amp p i (X 0)≠0)
    (he : Relation q X a) (he' : Relation p X b) : Pinned q X a ∧ Pinned p X b := by
  letI := nonempty_other l
  choose f hf hf' hfv using hx
  choose g hg hg' hgv using hy
  obtain ⟨u,hu,hua⟩ := AnalyticDates.holomorphic_clock h
  let T (z : ℂ) := -Complex.I*u z
  let d := -Complex.I*(δ:ℂ)
  let W (z : ℂ) := T z+d
  have hd₀ : d ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hδ)
  have hT : AnalyticAt ℂ T 0 := analyticAt_const.mul hu
  have hW : AnalyticAt ℂ W 0 := hT.add analyticAt_const
  have ht : ∀ᶠ t : ℝ in 𝓝 0, T t= -Complex.I*(a t:ℂ) :=
    hua.mono fun t hh => congrArg (fun z => -Complex.I*z) hh
  have hw : ∀ᶠ t : ℝ in 𝓝 0, W t= -Complex.I*(b t:ℂ) := by
    filter_upwards [ht,hba] with t ht' hb'
    rw [W,d,ht',←mul_add,←Complex.ofReal_add,←hb',add_sub_cancel]
  let F : Other l ⊕ Other m → ℂ → ℂ :=
    Sum.elim (fun i z => T z*f i z) (fun j z => W z*g j z)
  have hF (i) : AnalyticAt ℂ (F i) 0 := by
    cases i with
    | inl i => exact hT.mul (hf i)
    | inr i => exact hW.mul (hg i)
  let τ := ofMero T hT.meromorphicAt
  let D := algebraMap ℂ MeroGerm d
  have htW : ofMero W hW.meromorphicAt=τ+D := by
    rw [show τ=ofMero T hT.meromorphicAt from rfl,D,algebraMap_complex_meroGerm,ofMero_add]
    rfl
  have hD : D ∈ curveField := curveField.algebraMap_mem _
  have htτ : τ ∈ curveField := by
    refine clock_in_field _ _ hf' hg' hD ?_ ?_ F hF ?_ ?_ ?_ ?_
    · intro v hv
      apply vary hs l f hf hfv
      exact ⟨0,by rw [map_zero,hv]⟩
    · rintro v ⟨c,hc'⟩
      apply vary hs m g hg hgv
      refine ⟨c/d,?_⟩
      rw [map_div₀,hc',D,mul_div_cancel_left₀ _ ((map_ne_zero (algebraMap ℂ MeroGerm)).mpr hd₀)]
    · intro i
      exact ofMero_mul hT.meromorphicAt (hf i).meromorphicAt
    · intro i
      rw [←htW]
      exact ofMero_mul hW.meromorphicAt (hg i).meromorphicAt
    · refine dependence q X a ha hn he _ (fun i => hF (.inl i)) ?_
      intro i
      filter_upwards [ht,hfv i] with t h₁ h₂
      exact congrArg₂ (· * ·) h₁ h₂
    · refine dependence p X b hc hn' he' _ (fun i => hF (.inr i)) ?_
      intro i
      filter_upwards [hw,hgv i] with t h₁ h₂
      exact congrArg₂ (· * ·) h₁ h₂
  exact ⟨pin q X a ha hb hn he T hT htτ ht,
    pin p X b hc hd hn' he' W hW (htW.symm ▸ curveField.add_mem htτ hD) hw⟩

#print axioms pins
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers.Elapsed
