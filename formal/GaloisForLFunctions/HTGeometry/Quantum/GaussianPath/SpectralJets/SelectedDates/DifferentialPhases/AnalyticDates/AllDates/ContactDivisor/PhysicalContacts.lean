import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.ContactDivisor.Principal
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.ContactDivisor.FrequencyDerivative
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.FirstContact
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.BudgetComparisons.BondTies

/-! # The reduced phase equation has a simple zero at each original circuit contact -/

open Set Filter MeasureTheory MvPolynomial Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
open ExactContacts PrecisionReturns PhaseBoundary
open SelectedDates.AlgebraicTimes SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section

private theorem irreducible_relation {J K : Type*} [Field K] [Algebra K ℂ] {z : J→ℂ}
    (h : ¬AlgebraicIndependent K z) : ∃ p : MvPolynomial J K, Irreducible p ∧ aeval z p=0 := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hn rfl).elim
  | unit u hu => exact ((hu.map (aeval z)).ne_zero ha).elim
  | mul a i hna hi ih =>
    rw [map_mul,mul_eq_zero] at ha
    exact ha.elim (fun h => ⟨i,hi,h⟩) (fun h => ih h hna)

private theorem full_chart {J : Type*} [Fintype J] {n : ℕ} (f : Fin n → J)
    (hf : Function.Injective f) (hc : Fintype.card J=n+1) :
    ∃ e : Option (Fin n) ≃ J, ∀ j, e (some j)=f j := by
  classical
  have hns : ¬Function.Surjective f := by
    intro h
    have := Fintype.card_of_bijective (f:=f) ⟨hf,h⟩
    simp only [Fintype.card_fin,hc] at this
    omega
  obtain ⟨a,ha⟩ := not_forall.mp hns
  let g (o : Option (Fin n)) := o.elim a f
  have hg : Function.Injective g := by
    rintro (_|i) (_|j) hh
    · rfl
    · exact (ha ⟨j,hh.symm⟩).elim
    · exact (ha ⟨i,hh⟩).elim
    · exact congrArg some (hf hh)
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hg,by simp [hc]⟩),fun _ => rfl⟩

private theorem divisor_on_chart {J K : Type*} [Fintype J] [Field K] [Algebra K ℂ] {n : ℕ}
    (z : J→ℂ) (f : Fin n → J) (hi : AlgebraicIndependent K (z ∘ f))
    (hc : Fintype.card J=n+1) {p : MvPolynomial J K} (hp : Irreducible p) (h₀ : aeval z p=0)
    (q : MvPolynomial J K) (h₁ : aeval z q=0) : p ∣ q := by
  obtain ⟨e,he⟩ := full_chart f (Function.Injective.of_comp hi.injective) hc
  let changeVars := renameEquiv K e.symm
  have read (a : MvPolynomial J K) : aeval (z ∘ e) (changeVars a)=aeval z a := by
    rw [show changeVars a=rename e.symm a from rfl,aeval_rename]
    simp [Function.comp_def]
  have hi' : AlgebraicIndependent K (fun j => (z ∘ e) (some j)) := by
    simpa only [Function.comp_def,he] using hi
  obtain ⟨r,hr⟩ := relation_dvd (z ∘ e) hi' (hp.map changeVars) ((read p).trans h₀) ((read q).trans h₁)
  exact ⟨changeVars.symm r,changeVars.injective (by simpa only [map_mul,AlgEquiv.apply_symm_apply] using hr)⟩

/-- A local defining equation of the anchored relative phases. Its
multiplicity in any polynomial certificate detects tangency in physical time. -/
def SimpleContact {I : Type*} [Fintype I] [DecidableEq I] (K : Type*) [Field K] [Algebra K ℂ]
    (E : I→ℝ) (t : ℝ) : Prop :=
  ∃ b : I, let J := {i : I // i≠b}
    let read (a : MvPolynomial J K) (s : ℝ) := aeval (fun i => energyPhase (projectiveFrequency E b i) s) a
    ∃ p : MvPolynomial J K, Irreducible p ∧ read p t=0 ∧ deriv (read p) t≠0 ∧
      (∀ q, (read q t=0 ↔ p ∣ q) ∧ ((read q t=0 ∧ deriv (read q) t=0) ↔ p^2 ∣ q)) ∧
      ∀ (m : ℕ) r, Tendsto (fun s : ℝ => ‖read (p^m*r) s‖/|s-t|^m)
        (𝓝[≠] t) (𝓝 (‖deriv (read p) t‖^m * ‖read r t‖))

private theorem factor_orders {J K : Type*} [Field K] [Algebra K ℂ] (z : ℝ→J→ℂ) (t : ℝ)
    (p : MvPolynomial J K) (h₀ : aeval (z t) p=0)
    (dvd : ∀ q : MvPolynomial J K, aeval (z t) q=0 → p ∣ q) :
    let read (a : MvPolynomial J K) (s : ℝ) := aeval (z s) a
    (∀ a, DifferentiableAt ℝ (read a) t) → deriv (read p) t≠0 →
      (∀ q, (read q t=0 ↔ p ∣ q) ∧ ((read q t=0 ∧ deriv (read q) t=0) ↔ p^2 ∣ q)) ∧
      ∀ (m : ℕ) r, Tendsto (fun s : ℝ => ‖read (p^m*r) s‖/|s-t|^m)
        (𝓝[≠] t) (𝓝 (‖deriv (read p) t‖^m * ‖read r t‖)) := by
  intro read hd hn
  have dmul (a r : MvPolynomial J K) : deriv (read (a*r)) t =
      deriv (read a) t * read r t + read a t * deriv (read r) t := by
    rw [show read (a*r)=(fun s => read a s*read r s) from funext fun _ => map_mul _ _ _,
      deriv_fun_mul (hd a) (hd r)]
  refine ⟨(fun q => ⟨⟨dvd q,?_⟩,?_⟩),?_⟩
  · rintro ⟨r,rfl⟩
    exact (map_mul (aeval (z t)) p r).trans (by rw [h₀,zero_mul])
  · constructor
    · rintro ⟨hval,ht⟩
      obtain ⟨r,rfl⟩ := dvd q hval
      rw [dmul,show read p t=0 from h₀,zero_mul,add_zero] at ht
      obtain ⟨a,ha⟩ := dvd r ((mul_eq_zero.mp ht).resolve_left hn)
      exact ⟨a,by rw [ha,pow_two,mul_assoc]⟩
    · rintro ⟨r,rfl⟩
      rw [pow_two,mul_assoc,dmul]
      simp only [read,map_mul,h₀,zero_mul,mul_zero,add_zero,and_self]
  · intro m r
    have hlim := (hd p).hasDerivAt.tendsto_slope.norm
    have hlin : Tendsto (fun s : ℝ => ‖read p s‖/|s-t|) (𝓝[≠] t) (𝓝 ‖deriv (read p) t‖) := by
      simpa only [slope_def_module,show read p t=0 from h₀,sub_zero,norm_smul,
        Real.norm_eq_abs,abs_inv,div_eq_inv_mul] using hlim
    have hcont := (hd r).continuousAt.norm.continuousWithinAt (s:={t}ᶜ)
    convert (hlin.pow m).mul hcont using 1
    funext s
    simp only [read,map_mul,map_pow,norm_mul,norm_pow,div_pow]
    ring

private theorem simple_of_rank {I F : Type*} [Fintype I] [DecidableEq I] [Field F] [Algebra F ℂ]
    {n : ℕ} (E : I→ℝ) (hE : ∀ i, (E i:ℂ)∈algebraicClosure F ℂ)
    (hm : MaximallyProjectiveEnergy E) (t : ℝ) (b : I) (f : Fin n → I)
    (hc : Fintype.card I=n+2)
    (hi : AlgebraicIndependent F (fun j => anchorPhase E (f j) t/anchorPhase E b t))
    (hd : ¬AlgebraicIndependent F (fun i : {i : I // i≠b} => anchorPhase E i.val t/anchorPhase E b t)) :
    SimpleContact (algebraicClosure F ℂ) E t := by
  classical
  let K := algebraicClosure F ℂ
  let J := {i : I // i≠b}
  let w := projectiveFrequency E b
  let z (s : ℝ) (i : J) := energyPhase (w i) s
  have eqphase (i : J) : anchorPhase E i.val t/anchorPhase E b t=z t i := by
    rw [anchorPhase,anchorPhase,←Complex.exp_sub]
    dsimp [z,w,energyPhase,projectiveFrequency]
    congr 1
    push_cast
    ring
  have hfb (i : Fin n) : f i≠b := by
    intro hh
    have ht := hi.transcendental i
    rw [hh,div_self (show anchorPhase E b t≠0 from Complex.exp_ne_zero _)] at ht
    exact ht isAlgebraic_one
  let g (i : Fin n) : J := ⟨f i,hfb i⟩
  have hind : AlgebraicIndependent K (z t ∘ g) := by
    have hh (i : Fin n) := eqphase (g i)
    simpa only [Function.comp_def,←hh] using hi.algebraicClosure
  have hdep : ¬AlgebraicIndependent K (z t) := by
    intro hh
    apply hd
    simpa only [eqphase] using hh.restrictScalars (algebraMap F K).injective
  obtain ⟨p,hp,h₀⟩ := irreducible_relation hdep
  have hcard : Fintype.card J=n+1 := by
    rw [show Fintype.card J=Fintype.card I-1 by
      rw [show Fintype.card J=Fintype.card I-Fintype.card {i : I // i=b} from
        Fintype.card_subtype_compl (·=b),Fintype.card_subtype_eq],hc]
    omega
  let u (d : J →₀ ℕ) : K := ⟨(ExactContacts.monomialFrequency w d:ℂ),by
    simp only [ExactContacts.monomialFrequency,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
    exact K.sum_mem fun i _ => K.mul_mem (K.natCast_mem _) (by
      change (((E i.val-E b:ℝ):ℂ))∈K
      rw [Complex.ofReal_sub]
      exact K.sub_mem (hE _) (hE _))⟩
  have hu (d) : algebraMap K ℂ (u d)=(ExactContacts.monomialFrequency w d:ℂ) := rfl
  have hinj : Function.Injective u := fun a b hab =>
    injective_monomialFrequency (maximallyProjectiveEnergy_projectiveFrequency_independent E hm _)
      (Complex.ofReal_injective (congrArg (fun x : K => (x:ℂ)) hab))
  let read (a : MvPolynomial J K) (s : ℝ) := aeval (z s) a
  have der (a : MvPolynomial J K) : HasDerivAt (read a) (-Complex.I*read (weightCoefficients u a) t) t :=
    phase_derivative w u hu a t
  have dvd (a : MvPolynomial J K) (h : read a t=0) := divisor_on_chart (z t) g hind hcard hp h₀ a h
  have hn : deriv (read p) t≠0 := by
    rw [(der p).deriv]
    apply mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    intro h
    exact not_dvd_weight hinj (fun i => Complex.exp_ne_zero _) hp.ne_zero h₀ (dvd _ h)
  exact ⟨b,p,hp,h₀,hn,factor_orders z t p h₀ dvd (fun a => (der a).differentiableAt) hn⟩

/-- At the original robust crossing and every ensuing first affordable date
at physical tolerance, all phase certificates vanish on the same irreducible
divisor. Its physical-time zero is simple. A certificate has zero slope there
exactly when it contains this divisor at least twice. -/
theorem gaussian_first_contact_simple_divisor :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let x := fun j => u (pathCoeffEquiv (k+1) j)
      let H : selfAdjoint (Square (Bits N)) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian _⟩
      let K := algebraicClosure (sampledField ℚ x) ℂ
      let E := H.2.isHermitian.eigenvalues
      let P := nearHilbertContinuousCircuitBudget N
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ s∈Ico 0 σ, orbitCircuitDistance H P s<9/80) ∧
        SimpleContact K E σ ∧ ∀ s≤P, SimpleContact K E (firstVisit H σ s (1/10)) := by
  filter_upwards [gaussian_first_contact_phase_rank,gaussian_path_all_prefixes_maximally_projective] with ω hr hm
  filter_upwards [hr] with k hk
  intro N u x H K E P
  obtain ⟨σ,hσ,hc,hpre,hfirst,hlow⟩ := hk
  obtain ⟨_,_,hE⟩ := frozen_matrix_entries k ω
  have hsize : Fintype.card (Bits N) = (2^N-2)+2 := by
    have h : 2≤2^N := by
      exact (by decide : 2≤2^3).trans (Nat.pow_le_pow_right (by decide) (by dsimp [N]; omega))
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    omega
  refine ⟨σ,hσ,hc,hpre,?_,fun s hs => ?_⟩
  · obtain ⟨b,⟨f,hi⟩,hd⟩ := hfirst
    exact simple_of_rank E hE (hm k) σ b f hsize hi hd
  · obtain ⟨b,⟨f,hi⟩,hd⟩ := hlow s hs
    exact simple_of_rank E hE (hm k) _ b f hsize hi hd

#print axioms gaussian_first_contact_simple_divisor

/-- If one additional sweep leaves a first return tied, its incoming
distance excess is smaller than every constant multiple of every phase
equation vanishing simply there. -/
theorem gaussian_sweep_tie_flatness :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let x := fun j => u (pathCoeffEquiv (k+1) j)
      let H := PhaseBoundary.FiniteCertificates.BudgetComparisons.generator u
      let K := algebraicClosure (sampledField ℚ x) ℂ
      let E := H.2.isHermitian.eigenvalues
      let P := nearHilbertContinuousCircuitBudget N
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ s≤P, let v := firstVisit H σ s (1/10)
          let S := s+(N-1)
          ∃ b : Bits N, let J := {i : Bits N // i≠b}
            let read (a : MvPolynomial J K) (t : ℝ) := aeval (fun i => energyPhase (projectiveFrequency E b i) t) a
            ∃ p : MvPolynomial J K, Irreducible p ∧ read p v=0 ∧
              (∀ q, read q v=0 ↔ p ∣ q) ∧
              (firstVisit H σ S (1/10)<v ∨ orbitCircuitDistance H S v=1/10 ∧ ∀ r, read r v≠0 → ∀ M : ℝ, 0<M →
                ∀ᶠ t in 𝓝[<] v, M*|orbitCircuitDistance H S t-1/10|<‖read (p*r) t‖) := by
  filter_upwards [gaussian_first_contact_simple_divisor] with ω hω
  filter_upwards [hω] with k hk
  intro N u x H K E P
  obtain ⟨σ,hσ,hcross,hpre,_,hvis⟩ := hk
  refine ⟨σ,hσ,hcross,hpre,?_⟩
  intro s hs v S
  obtain ⟨b,p,hp,hzero,hder,hkernel,hlim⟩ := hvis s hs
  refine ⟨b,p,hp,hzero,fun q => (hkernel q).1,?_⟩
  by_cases hearly : firstVisit H σ S (1/10)<v
  · exact Or.inl hearly
  right
  let read (a : MvPolynomial {i : Bits N // i≠b} K) (t : ℝ) :=
    aeval (fun i => energyPhase (projectiveFrequency E b i) t) a
  have he : (0:ℝ)<1/10 := by norm_num
  have hfit := (firstVisit_isLeast H σ s he).1
  have hv : σ<v := by
    refine lt_of_le_of_ne hfit.1 ?_
    intro hh
    obtain ⟨z,hz,C,hC,h⟩ := hfit.2
    have hdist : orbitCircuitDistance H P v≤1/10 :=
      (hasProjectiveCircuitApproximation_iff_infDist ..).mp ⟨z,hz,C,hC.trans hs,h⟩
    rw [←hh,hcross] at hdist
    norm_num at hdist
  have hout : 1/10<orbitCircuitDistance H S σ := by
    by_contra! h
    exact hearly (((firstVisit_isLeast H σ S he).2
      ⟨le_rfl,(hasProjectiveCircuitApproximation_iff_infDist ..).mpr h⟩).trans_lt hv)
  have htied : firstVisit H σ S (1/10)=v := by
    apply le_antisymm _ (le_of_not_gt hearly)
    obtain ⟨z,hz,C,hC,h⟩ := hfit.2
    exact (firstVisit_isLeast H σ S he).2 ⟨hfit.1,z,hz,C,hC.trans (Nat.le_add_right ..),h⟩
  refine ⟨htied ▸ (PhaseBoundary.FiniteCertificates.firstVisit_left_contact H S σ he hout).2.1,?_⟩
  let B := 84*‖u‖^2
  have hquad : ∀ᶠ t in 𝓝[<] v, |orbitCircuitDistance H S t-1/10|≤B*|t-v|^2 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds hv)] with t ht ha
    have hlarge : 1/10<orbitCircuitDistance H S t := by
      by_contra! h
      exact hearly (((firstVisit_isLeast H σ S he).2
        ⟨ha.le,(hasProjectiveCircuitApproximation_iff_infDist ..).mpr h⟩).trans_lt ht)
    rw [abs_of_nonneg (sub_nonneg.mpr hlarge.le)]
    apply sub_le_iff_le_add'.mpr
    exact (PhaseBoundary.FiniteCertificates.BudgetComparisons.bond_increment u s t v).trans
      (add_le_add ((hasProjectiveCircuitApproximation_iff_infDist ..).mp hfit.2) le_rfl)
  intro r hr M hM
  let a := ‖deriv (read p) v‖*‖read r v‖
  have ha : 0<a := mul_pos (norm_pos_iff.mpr hder) (norm_pos_iff.mpr hr)
  have hratio : Tendsto (fun t => ‖read (p*r) t‖/|t-v|) (𝓝[<] v) (𝓝 a) := by
    simpa only [pow_one] using (hlim 1 r).mono_left (nhdsLT_le_nhdsNE v)
  have hsmall : Tendsto (fun t : ℝ => M*B*|t-v|) (𝓝[<] v) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => M*B*|t-v|) := by fun_prop
    have hh : Tendsto (fun t : ℝ => M*B*|t-v|) (𝓝[<] v) (𝓝 (M*B*|v-v|)) :=
      hc.continuousAt.continuousWithinAt
    simpa only [sub_self,abs_zero,mul_zero] using hh
  filter_upwards [hquad,hsmall.eventually_lt hratio ha,self_mem_nhdsWithin] with t hq hlt ht
  have ht' : 0 < |t-v| := abs_pos.mpr (sub_ne_zero.mpr (show t<v from ht).ne)
  have hh := (lt_div_iff₀ ht').mp hlt
  calc M*|orbitCircuitDistance H S t-1/10| ≤ M*(B*|t-v|^2) := mul_le_mul_of_nonneg_left hq hM.le
       _ = M * B * |t-v| * |t-v| := by ring
       _ < _ := hh

#print axioms gaussian_sweep_tie_flatness
end
end GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
