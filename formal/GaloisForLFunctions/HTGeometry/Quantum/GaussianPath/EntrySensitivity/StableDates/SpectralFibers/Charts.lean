import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.StableDates.SpectralFibers.Minor

/-! # Analytic inverse curves with the readings fixed

When the date row fails to restore full rank throughout a neighborhood,
the date is locally constant on every inverse curve in that neighborhood.
Any successful spectral replacement has nonzero slope on the same curve. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
noncomputable section
open Set MeasureTheory Filter Topology
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicCurves
open SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
variable {n r : ℕ}
variable {p : Fields n} {B : Fields (r+1) →L[ℝ] Fields n}
    {u f : Fields n → ℝ} {h : Fields n → Fields r}
    {V : Fields (r+1) → Fields (r+1)} {w : Fields (r+1)}

private theorem inverse_map {Y : Fields n → Fields (r+1)}
    (ha : AnalyticAt ℝ Y p) (hr : Regular B Y p) :
    ∃ V : Fields (r+1) → Fields (r+1), AnalyticAt ℝ V (Y p) ∧ V (Y p)=0 ∧
      ∀ᶠ w in 𝓝 (Y p), Y (p+B (V w))=w := by
  let g (x : Fields (r+1)) := p+B x
  have h0 : g 0=p := by simp [g]
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.add (B.analyticAt 0)
  have hD : HasFDerivAt g B 0 := B.hasFDerivAt.const_add p
  have han := ha.comp_of_eq hg h0
  let e := (LinearEquiv.ofInjectiveEndo ((fderiv ℝ Y p).comp B).toLinearMap hr).toContinuousLinearEquiv
  have hA : fderiv ℝ (Y ∘ g) 0=e.toContinuousLinearMap := by
    have h1 := ha.differentiableAt.hasFDerivAt.comp_of_eq 0 hD h0.symm
    exact h1.fderiv
  have hd : HasStrictFDerivAt (Y ∘ g) e.toContinuousLinearMap 0 := by
    rw [←hA]; exact han.hasStrictFDerivAt
  have hi := (hd.toOpenPartialHomeomorph (Y ∘ g)).analyticAt_symm'
    hd.mem_toOpenPartialHomeomorph_source han hA
  let W := hd.localInverse (Y ∘ g) e 0
  have hW : AnalyticAt ℝ W ((Y ∘ g) 0) := hi
  have he : (Y ∘ g) 0=Y p := congrArg Y h0
  refine ⟨W,?_,?_,?_⟩
  · rwa [←he]
  · rw [←he]; exact hd.localInverse_apply_image
  · rw [←he]; exact hd.eventually_right_inverse

private theorem constant_of_zero {g : ℝ → ℝ}
    (hg : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ g t ∧ deriv g t=0) :
    ∀ᶠ t in 𝓝 (0:ℝ), g t=g 0 := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hg
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t ht
  have hh := (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_deriv_le
    (f:=g) (C:=0) (fun _ hx => (h hx).1)
    (fun _ hx => by rw [(h hx).2,norm_zero]) (Metric.mem_ball_self hδ) ht
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at hh
  exact hh

private theorem line_constant {g : Fields (r+1) → ℝ}
    (hg : AnalyticAt ℝ g w) (d : Fields (r+1))
    (hh : ∀ᶠ y in 𝓝 w, deriv (fun t => g (line y d t)) 0=0) :
    ∀ᶠ t in 𝓝 (0:ℝ), g (line w d t)=g w := by
  have h0 : line w d 0=w := by simp [line]
  have ht : Tendsto (line w d) (𝓝 0) (𝓝 w) := h0 ▸ (line_deriv w d).continuousAt.tendsto
  have h : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (g ∘ line w d) t ∧
      deriv (g ∘ line w d) t=0 := by
    filter_upwards [ht.eventually (hg.eventually_analyticAt.and hh)] with t ht
    have hd : HasDerivAt (line w d) d t := by
      simpa only [line,one_smul] using ((hasDerivAt_id' t).smul_const d).const_add w
    have he := ht.1.differentiableAt.hasFDerivAt
    have h1 := he.comp_hasDerivAt t hd
    have h2 := he.comp_hasDerivAt_of_eq 0 (line_deriv (line w d t) d)
      (show line w d t=line (line w d t) d 0 by simp [line])
    exact ⟨h1.differentiableAt,h1.deriv.trans (h2.deriv.symm.trans ht.2)⟩
  simpa only [Function.comp_apply,h0] using constant_of_zero h

private theorem fixed_date
    (hhi : ∀ᶠ y in 𝓝 w, pack u h (p+B (V y))=y)
    (hh : ∀ᶠ y in 𝓝 w, AnalyticAt ℝ V y ∧ AnalyticAt ℝ u (p+B (V y)) ∧
      AnalyticAt ℝ h (p+B (V y)) ∧ AnalyticAt ℝ f (p+B (V y)) ∧
      Regular B (pack u h) (p+B (V y)) ∧ ¬Regular B (pack f h) (p+B (V y))) :
    ∀ᶠ t in 𝓝 (0:ℝ), f (p+B (V (line w (direction r) t)))=f (p+B (V w)) := by
  have h := hh.self_of_nhds
  apply line_constant (g:=fun y => f (p+B (V y)))
  · exact h.2.2.2.1.comp (f:=fun y => p+B (V y))
      (analyticAt_const.add ((B.analyticAt _).comp h.1))
  filter_upwards [hh,eventually_eventually_nhds.mpr hhi] with y hy he
  obtain ⟨ha,hu,hh,hf,hr,hn⟩ := hy
  exact not_ne_iff.mp (mt (inverse_axis ha hu hh hf hr he).mpr hn)

variable {J : Type} [Fintype J] {a b : J → Fields n → ℝ}

/-- A contact equation in a chart, with a finite list of distinct
actions. Only the first derivatives of their differences are tested. -/
def Contact (a b : J → Fields n → ℝ) (f : Fields n → ℝ) (x : Fields n) :=
  ∑ i, (a i x:ℂ)*Complex.exp ((-Complex.I*(f x:ℂ))*(b i x:ℂ)) = 0

private theorem impossible
    (hhi : ∀ᶠ y in 𝓝 w, pack u h (p+B (V y))=y)
    (hh : ∀ᶠ y in 𝓝 w, AnalyticAt ℝ V y ∧ AnalyticAt ℝ u (p+B (V y)) ∧
      AnalyticAt ℝ h (p+B (V y)) ∧ AnalyticAt ℝ f (p+B (V y)) ∧
      Regular B (pack u h) (p+B (V y)) ∧ ¬Regular B (pack f h) (p+B (V y)))
    (hz : ∀ᶠ y in 𝓝 w, Contact a b f (p+B (V y)))
    (ha : ∀ i, Along (fun y => a i (p+B (V y))) w (direction r))
    (hb : ∀ i, Along (fun y => b i (p+B (V y))) w (direction r))
    (hd : ∀ i j, i ≠ j → AnalyticAt ℝ (fun x => b i x-b j x) (p+B (V w)) ∧
      Regular B (pack (fun x => b i x-b j x) h) (p+B (V w)))
    (hf : f (p+B (V w)) ≠ 0) : ∀ i, a i (p+B (V w))=0 := by
  let A (i : J) (y) := a i (p+B (V y))
  let D (i : J) (y) := b i (p+B (V y))
  refine curve_sum (a:=A) (b:=D) ha hb ?_
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hf)) ?_
  · obtain ⟨hV,hu,hh,_,hr,_⟩ := hh.self_of_nhds
    intro i j hij
    exact (inverse_axis hV hu hh (hd i j hij).1 hr hhi).mp (hd i j hij).2
  have ht : Tendsto (line w (direction r)) (𝓝 0) (𝓝 w) := by
    simpa only [line,zero_smul,add_zero] using (line_deriv w (direction r)).continuousAt.tendsto
  filter_upwards [fixed_date hhi hh,ht.eventually hz] with t he h
  unfold Contact at h
  rw [he] at h
  exact h

/-- Algebraicity on the original affine plane. The coefficients
of the plane and its offset may be included in the base field. -/
def AlgebraicOn (F : Type) [Field F] [Algebra F ℂ] (p : Fields n)
    (B : Fields (r+1) →L[ℝ] Fields n) (g : Fields n → ℝ) :=
  ∀ v, IsAlgebraic (sampledField F v) (g (p+B v):ℂ)

private theorem pick {L M : Fields (r+1) → Prop} (hn : ∀ᶠ y in 𝓝 w, L y)
    (hm : ∀ᵐ y : Fields (r+1) ∂volume, M y) :
    ∃ y, (∀ᶠ z in 𝓝 y, L z) ∧ M y := by
  obtain ⟨U,hU,ho,hw⟩ := mem_nhds_iff.mp hn
  obtain ⟨y,hy,hm'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ho.measure_ne_zero volume ⟨w,hw⟩) (ae_restrict_of_ae hm)
  exact ⟨y,Filter.eventually_of_mem (ho.mem_nhds hy) (fun _ h => hU h),hm'⟩

/-- An analytic contact cannot be a function of the retained readings
on a neighborhood if every action difference still changes on a fiber. -/
theorem nonsingular_near (F : Type) [Field F] [Algebra F ℂ] [Countable F]
    (hu : AnalyticAt ℝ u p) (hh : AnalyticAt ℝ h p) (hf : AnalyticAt ℝ f p)
    (hf₀ : f p ≠ 0) (hr : Regular B (pack u h) p)
    (hc : ∀ᶠ x in 𝓝 p, Contact a b f x)
    (ha : ∀ i, AnalyticAt ℝ (a i) p) (hb : ∀ i, AnalyticAt ℝ (b i) p)
    (hn : ∃ i, a i p ≠ 0)
    (hs : ∀ i j, i ≠ j → Regular B (pack (fun x => b i x-b j x) h) p)
    (hk : ∀ i, AlgebraicOn F p B (fun x => pack u h x i))
    (hka : ∀ i, AlgebraicOn F p B (a i)) (hkb : ∀ i, AlgebraicOn F p B (b i)) :
    ∃ᶠ x in 𝓝 p, Regular B (pack f h) x := by
  intro bad
  obtain ⟨i₀,hi₀⟩ := hn
  let Y := pack u h
  obtain ⟨V,hV,h0,hVY⟩ := inverse_map (analytic_pack hu hh) hr
  let W (q) := p+B (V q)
  have hw : AnalyticAt ℝ W (Y p) := analyticAt_const.add ((B.analyticAt _).comp hV)
  have hwp : W (Y p)=p := by simp only [W,h0,map_zero,add_zero]
  have hlim := hw.continuousAt.tendsto
  rw [hwp] at hlim
  have hsep : ∀ᶠ x in 𝓝 p, ∀ i j, i ≠ j →
      Regular B (pack (fun x => b i x-b j x) h) x := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases he : i=j
    · exact .of_forall fun _ h => (h he).elim
    exact (regular_near B _ (analytic_pack ((hb i).sub (hb j)) hh) (hs i j he)).mono
      fun _ h _ => h
  have hgood : ∀ᶠ q in 𝓝 (Y p),
      AnalyticAt ℝ V q ∧ AnalyticAt ℝ u (W q) ∧ AnalyticAt ℝ h (W q) ∧
      AnalyticAt ℝ f (W q) ∧ Regular B (pack u h) (W q) ∧ ¬Regular B (pack f h) (W q) :=
    hV.eventually_analyticAt.and (hlim.eventually (hu.eventually_analyticAt.and
      (hh.eventually_analyticAt.and (hf.eventually_analyticAt.and
      ((regular_near B _ (analytic_pack hu hh) hr).and bad)))))
  have hval := (hlim.eventually (hf.continuousAt.eventually_ne hf₀)).and
    (hlim.eventually ((ha i₀).continuousAt.eventually_ne hi₀))
  have hnear := hgood.and (hVY.and ((hlim.eventually hc).and ((hlim.eventually hsep).and hval)))
  have hal : ∀ᶠ q in 𝓝 (Y p), ∀ i, AnalyticAt ℝ (a i ∘ W) q ∧
      AnalyticAt ℝ (b i ∘ W) q ∧ AnalyticAt ℝ (b i) (W q) :=
    Filter.eventually_all.mpr fun i => ((ha i).comp_of_eq hw hwp).eventually_analyticAt.and
      (((hb i).comp_of_eq hw hwp).eventually_analyticAt.and (hlim.eventually (hb i).eventually_analyticAt))
  obtain ⟨w,hwi,hwa,hwb⟩ := pick (hnear.and hal)
    ((ae_all_iff.mpr fun i => ae_restricted F (a i ∘ W)).and
      (ae_all_iff.mpr fun i => ae_restricted F (b i ∘ W)))
  obtain ⟨⟨hwg,hwe,_,hwsep,hwf,hi⟩,hwal⟩ := hwi.self_of_nhds
  have hkw (i) : IsAlgebraic (sampledField F (V w)) (w i:ℂ) := by
    have hh := hk i (V w)
    rw [hwe] at hh
    exact hh
  apply hi
  refine impossible (p:=p) (B:=B) (u:=u) (h:=h) (f:=f) (V:=V) (a:=a) (b:=b)
    (hwi.mono fun _ h => h.1.2.1) (hwi.mono fun _ h => h.1.1)
    (hwi.mono fun _ h => h.1.2.2.1)
    (fun i => hwa i (V w) hkw (hwal i).1 (hka i _) _)
    (fun i => hwb i (V w) hkw (hwal i).2.1 (hkb i _) _) ?_ hwf i₀
  intro i j hij
  exact ⟨(hwal i).2.2.sub (hwal j).2.2,hwsep i j hij⟩

#print axioms nonsingular_near
#print axioms fixed_date
end
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.SpectralFibers
