import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.SeparatedSlopes.MomentBound

/-! # The replica moment of a gas of independent excitations

Take 2^m levels labelled by the sets of excitations they contain, and let
excitation a add lam a to coordinate a of the level vector. Distinct
multisets with the same excitation counts collide exactly, so no order is
separated. The moment still factorizes over the excitations, and each
factor is a central binomial sum close to C(2q,q)/4^q. -/

open Finset Real MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
noncomputable section

/-- Unit complex number at a real angle. -/
private def ph (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)

private theorem ph_add (x y : ℝ) : ph (x+y)=ph x*ph y := by
  unfold ph
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem ph_pow (x : ℝ) (k : ℕ) : ph x^k=ph (k*x) := by
  unfold ph
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem ph_conj (x : ℝ) : (starRingEnd ℂ) (ph x)=ph (-x) := by
  unfold ph
  rw [←Complex.exp_conj]
  congr 1
  simp

private theorem norm_ph (x : ℝ) : ‖ph x‖=1 := by
  unfold ph
  exact Complex.norm_exp_ofReal_mul_I x

/-- Order-q moment of one excitation whose presence shifts the phase by x
times a standard Gaussian. -/
def excitationMoment (q : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (2*q+1), ((2*q).choose k:ℝ)/4^q*exp (-(((k:ℝ)-q)*x)^2/2)

theorem excitationMoment_nonneg (q : ℕ) (x : ℝ) : 0 ≤ excitationMoment q x :=
  sum_nonneg fun k _ => by positivity

/-- The central term is undamped; all others carry at least exp(-x²/2). -/
theorem excitationMoment_le (q : ℕ) (x : ℝ) :
    excitationMoment q x ≤ ((2*q).choose q:ℝ)/4^q+exp (-x^2/2) := by
  have hterm (k : ℕ) : ((2*q).choose k:ℝ)/4^q*exp (-(((k:ℝ)-q)*x)^2/2) ≤
      (if k=q then ((2*q).choose q:ℝ)/4^q else 0)+((2*q).choose k:ℝ)/4^q*exp (-x^2/2) := by
    have hc : 0 ≤ ((2*q).choose k:ℝ)/4^q := by positivity
    by_cases h : k=q
    · subst h
      rw [if_pos rfl,sub_self,zero_mul]
      have h0 : exp (-(0:ℝ)^2/2)=1 := by norm_num
      rw [h0,mul_one]
      exact le_add_of_nonneg_right (mul_nonneg hc (exp_pos _).le)
    · rw [if_neg h,zero_add]
      apply mul_le_mul_of_nonneg_left _ hc
      apply exp_le_exp.mpr
      have h1 : (1:ℝ) ≤ ((k:ℝ)-q)^2 := by
        have hz : ((k:ℤ)-q) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
        have h2 : (1:ℤ) ≤ ((k:ℤ)-q)^2 := by linarith only [sq_pos_of_ne_zero hz]
        exact_mod_cast h2
      nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg x)]
  have hsum : (∑ k ∈ range (2*q+1), ((2*q).choose k:ℝ))=4^q := by
    rw [←Nat.cast_sum,Nat.sum_range_choose]
    push_cast
    rw [pow_mul]
    norm_num
  calc
    excitationMoment q x ≤ ∑ k ∈ range (2*q+1),
        ((if k=q then ((2*q).choose q:ℝ)/4^q else 0)+((2*q).choose k:ℝ)/4^q*exp (-x^2/2)) :=
      sum_le_sum fun k _ => hterm k
    _ = _ := by
      rw [sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr (by omega)),←sum_mul,←sum_div,hsum,
        div_self (by positivity),one_mul]

/-- Binomial expansion of a power of the squared modulus of (1+e^{iθ})/2. -/
private theorem half_fidelity (θ : ℝ) (q : ℕ) :
    (Complex.normSq ((1+ph θ)/2):ℂ)^q =
      ∑ k ∈ range (2*q+1), (((2*q).choose k:ℝ)/4^q:ℂ)*ph (((k:ℝ)-q)*θ) := by
  have h1 : ph (θ/2)*ph (-(θ/2))=1 := by
    rw [←ph_add,add_neg_cancel]
    unfold ph
    simp
  have hθ : ph θ=ph (θ/2)*ph (θ/2) := by
    rw [←ph_add]
    congr 1
    ring
  have hθ' : ph (-θ)=ph (-(θ/2))*ph (-(θ/2)) := by
    rw [←ph_add]
    congr 1
    ring
  have hsq : (Complex.normSq ((1+ph θ)/2):ℂ)=((ph (θ/2)+ph (-(θ/2)))/2)^2 := by
    rw [Complex.normSq_eq_conj_mul_self,map_div₀,map_add,map_one,ph_conj,Complex.conj_ofNat,hθ,hθ']
    linear_combination ((ph (θ/2)*ph (-(θ/2))-1)/4)*h1
  rw [hsq,←pow_mul,div_pow,add_pow,sum_div]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ 2*q := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hpow : ph (θ/2)^k*ph (-(θ/2))^(2*q-k)=ph (((k:ℝ)-q)*θ) := by
    rw [ph_pow,ph_pow,←ph_add]
    congr 1
    rw [Nat.cast_sub hk']
    push_cast
    ring
  have h4 : (2:ℂ)^(2*q)=4^q := by
    rw [pow_mul]
    norm_num
  rw [hpow,h4]
  push_cast
  ring

private theorem ph_integrable {f : ℝ → ℝ} (hf : Continuous f) (c : ℂ) :
    Integrable (fun x : ℝ => c*ph (f x)) (gaussianReal 0 1) := by
  have hc : Continuous (fun x : ℝ => c*ph (f x)) := by
    unfold ph
    fun_prop
  apply (integrable_const ‖c‖).mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun x => by rw [norm_mul,norm_ph,mul_one]

private theorem kernel_real (x : ℝ) :
    gaussianObserverActionKernel x=(exp (-x^2/2):ℂ) := by
  rw [gaussianObserverActionKernel,Complex.ofReal_exp]
  push_cast
  rfl

/-- One excitation: the Gaussian average of the q-th power of the fidelity
of the levels 0 and c·x. -/
private theorem excitation_integral (q : ℕ) (c : ℝ) :
    (∫ x, (Complex.normSq ((1+ph (c*x))/2):ℂ)^q ∂gaussianReal 0 1)=(excitationMoment q c:ℂ) := by
  simp_rw [half_fidelity]
  have hint : ∀ k ∈ range (2*q+1), Integrable
      (fun x : ℝ => (((2*q).choose k:ℝ)/4^q:ℂ)*ph (((k:ℝ)-q)*(c*x))) (gaussianReal 0 1) :=
    fun k _ => ph_integrable (by fun_prop) _
  rw [integral_finsetSum _ hint]
  unfold excitationMoment
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro k _
  have hx (x : ℝ) : ph (((k:ℝ)-q)*(c*x))=
      Complex.exp ((((((k:ℝ)-q)*c)*x:ℝ):ℂ)*Complex.I) := by
    unfold ph
    rw [show ((k:ℝ)-q)*(c*x)=((k:ℝ)-q)*c*x by ring]
  simp_rw [hx]
  rw [integral_const_mul,integral_gaussian_observer_character,kernel_real,Complex.ofReal_mul]
  push_cast
  rfl

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The moment is the Gaussian average of a power of the fidelity with the
identity twist. -/
theorem slopeMoment_eq_integral (w : I → ℝ) (v : J → I → ℝ) (q : ℕ) (L : ℝ) :
    (slopeMoment w v q L:ℂ) = ∫ g, twistedFiniteSpectralFidelity w (fieldEnergy v g) (fun _ => 1) L ^ q
      ∂(Measure.pi fun _ : J => gaussianReal 0 1) := by
  rw [field_fidelity_moment]
  unfold slopeMoment
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro p _
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro k _
  simp [replicaMultiplicityTwist]

/-- A larger squared distance for every pair of multisets gives a smaller
moment. -/
theorem slopeMoment_mono {J' : Type*} [Fintype J'] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (v : J → I → ℝ) (v' : J' → I → ℝ) (q : ℕ) (L : ℝ)
    (h : ∀ p ∈ (univ : Finset I).piAntidiag q, ∀ k ∈ (univ : Finset I).piAntidiag q,
      ∑ l, (slopeDifference v' p k l)^2 ≤ ∑ l, (slopeDifference v p k l)^2) :
    slopeMoment w v q L ≤ slopeMoment w v' q L := by
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (fidelityReplicaMultiplicityWeight_nonneg hw p k)
  apply exp_le_exp.mpr
  have he : (∑ l, (L*slopeDifference v p k l)^2)=L^2*∑ l, (slopeDifference v p k l)^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have he' : (∑ l, (L*slopeDifference v' p k l)^2)=L^2*∑ l, (slopeDifference v' p k l)^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [he,he']
  linarith only [mul_le_mul_of_nonneg_left (h p hp k hk) (sq_nonneg L)]

/-- Coordinate a of the level vector of an excitation pattern. -/
def gasSlope {m : ℕ} (lam : Fin m → ℝ) (a : Fin m) (S : Fin m → Bool) : ℝ :=
  if S a then lam a else 0

/-- The amplitude of the gas is a product over its excitations. -/
private theorem gas_amplitude {m : ℕ} (lam g : Fin m → ℝ) (L : ℝ) :
    twistedFiniteSpectralAmplitude (fun _ : Fin m → Bool => (1/2:ℝ)^m)
        (fieldEnergy (gasSlope lam) g) (fun _ => 1) L =
      ∏ a, (1+ph (L*lam a*g a))/2 := by
  have hterm (S : Fin m → Bool) :
      (((1/2:ℝ)^m:ℝ):ℂ)*1*Complex.exp (((fieldEnergy (gasSlope lam) g S*L:ℝ):ℂ)*Complex.I) =
        ∏ a, (1/2:ℂ)*(if S a then ph (L*lam a*g a) else 1) := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_one]
    congr 1
    · push_cast
      ring
    · have he : ((fieldEnergy (gasSlope lam) g S*L:ℝ):ℂ)*Complex.I =
          ∑ a, (if S a then ((L*lam a*g a:ℝ):ℂ)*Complex.I else 0) := by
        unfold fieldEnergy gasSlope
        rw [Complex.ofReal_mul,Complex.ofReal_sum,sum_mul,sum_mul]
        apply sum_congr rfl
        intro a _
        split_ifs
        · push_cast
          ring
        · simp
      rw [he,Complex.exp_sum]
      apply prod_congr rfl
      intro a _
      split_ifs
      · rfl
      · exact Complex.exp_zero
  unfold twistedFiniteSpectralAmplitude
  simp_rw [hterm]
  rw [←Fintype.prod_sum fun a (b : Bool) => (1/2:ℂ)*(if b then ph (L*lam a*g a) else 1)]
  apply prod_congr rfl
  intro a _
  rw [Fintype.sum_bool]
  simp only [if_true,Bool.false_eq_true,if_false]
  ring

/-- Exact factorization: the order-q moment of m independent excitations
under uniform weights is the product of their one-excitation moments. -/
theorem gas_slope_moment {m : ℕ} (lam : Fin m → ℝ) (q : ℕ) (L : ℝ) :
    slopeMoment (fun _ : Fin m → Bool => (1/2:ℝ)^m) (gasSlope lam) q L =
      ∏ a, excitationMoment q (L*lam a) := by
  have h := slopeMoment_eq_integral (fun _ : Fin m → Bool => (1/2:ℝ)^m) (gasSlope lam) q L
  have hfid (g : Fin m → ℝ) :
      twistedFiniteSpectralFidelity (fun _ : Fin m → Bool => (1/2:ℝ)^m)
          (fieldEnergy (gasSlope lam) g) (fun _ => 1) L ^ q =
        ∏ a, (Complex.normSq ((1+ph (L*lam a*g a))/2):ℂ)^q := by
    unfold twistedFiniteSpectralFidelity
    rw [gas_amplitude,map_prod,Complex.ofReal_prod,prod_pow]
  simp_rw [hfid] at h
  rw [integral_fintype_prod_eq_prod (μ:=fun _ : Fin m => gaussianReal 0 1)
    (fun a (x : ℝ) => (Complex.normSq ((1+ph (L*lam a*x))/2):ℂ)^q)] at h
  simp_rw [excitation_integral] at h
  exact_mod_cast h

/-- A product of one-excitation moments with squared increments at least δ. -/
theorem excitation_product_le {m : ℕ} (lam : Fin m → ℝ) (q : ℕ) (L : ℝ) {δ : ℝ}
    (hlam : ∀ a, δ ≤ lam a^2) :
    (∏ a, excitationMoment q (L*lam a)) ≤ (((2*q).choose q:ℝ)/4^q+exp (-(L^2*δ)/2))^m :=
  calc
    (∏ a, excitationMoment q (L*lam a)) ≤
        ∏ _a : Fin m, (((2*q).choose q:ℝ)/4^q+exp (-(L^2*δ)/2)) :=
      prod_le_prod (fun a _ => excitationMoment_nonneg q _) fun a _ =>
        (excitationMoment_le q _).trans (add_le_add le_rfl (exp_le_exp.mpr (by
          nlinarith only [mul_le_mul_of_nonneg_left (hlam a) (sq_nonneg L)])))
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

/-- Excitations with squared increments at least δ: the moment decays
geometrically in their number, although no order is separated. -/
theorem gas_slope_moment_le {m : ℕ} (lam : Fin m → ℝ) (q : ℕ) (L : ℝ) {δ : ℝ}
    (hlam : ∀ a, δ ≤ lam a^2) :
    slopeMoment (fun _ : Fin m → Bool => (1/2:ℝ)^m) (gasSlope lam) q L ≤
      (((2*q).choose q:ℝ)/4^q+exp (-(L^2*δ)/2))^m := by
  rw [gas_slope_moment]
  exact excitation_product_le lam q L hlam

/-- Any family of 2^m levels whose vectors contain, in m distinct
coordinates and up to constants, the occupation numbers of m excitations
has moment at most that of the gas. -/
theorem gas_coordinates_moment_le {m : ℕ} (lam c : Fin m → ℝ) (v : J → (Fin m → Bool) → ℝ)
    (f : Fin m ↪ J) (hv : ∀ a S, v (f a) S=c a+gasSlope lam a S) (q : ℕ) (L : ℝ) :
    slopeMoment (fun _ : Fin m → Bool => (1/2:ℝ)^m) v q L ≤ ∏ a, excitationMoment q (L*lam a) := by
  rw [←gas_slope_moment]
  apply slopeMoment_mono (fun _ => by positivity)
  intro p hp k hk
  have hpq := (mem_piAntidiag.mp hp).1
  have hkq := (mem_piAntidiag.mp hk).1
  have hd (a : Fin m) : slopeDifference (gasSlope lam) p k a=slopeDifference v p k (f a) := by
    unfold slopeDifference replicaMultiplicityEnergy
    simp only [hv,mul_add,sum_add_distrib,←sum_mul]
    have hp' : (∑ S, (p S:ℝ))=q := by exact_mod_cast hpq
    have hk' : (∑ S, (k S:ℝ))=q := by exact_mod_cast hkq
    rw [hp',hk']
    ring
  calc
    (∑ a, (slopeDifference (gasSlope lam) p k a)^2)=
        ∑ l ∈ (univ : Finset (Fin m)).map f, (slopeDifference v p k l)^2 := by
      rw [sum_map]
      exact sum_congr rfl fun a _ => by rw [hd]
    _ ≤ ∑ l, (slopeDifference v p k l)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => sq_nonneg _

/-- Number of members of a multiset of patterns containing excitation a. -/
private def occ {m : ℕ} (p : (Fin m → Bool) → ℕ) (a : Fin m) : ℕ := ∑ S, if S a then p S else 0

private theorem gas_energy {m : ℕ} (lam : Fin m → ℝ) (a : Fin m) (p : (Fin m → Bool) → ℕ) :
    replicaMultiplicityEnergy (gasSlope lam a) p=lam a*(occ p a:ℝ) := by
  unfold replicaMultiplicityEnergy gasSlope occ
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro S _
  split_ifs <;> simp [mul_comm]

/-- Robust form. In m distinct coordinates the level vectors are the
occupation numbers of the excitations up to an error of a quarter of the
increment divided by the order. Gas differences are integer multiples of
the increment, so every nonzero one survives with half its size. -/
theorem near_gas_moment_le {m : ℕ} (lam c : Fin m → ℝ) (v : J → (Fin m → Bool) → ℝ)
    (f : Fin m ↪ J) (q : ℕ)
    (hv : ∀ a S, |v (f a) S-(c a+gasSlope lam a S)| ≤ |lam a|/(4*q)) (L : ℝ) :
    slopeMoment (fun _ : Fin m → Bool => (1/2:ℝ)^m) v q L ≤
      ∏ a, excitationMoment q (L*(lam a/2)) := by
  rw [←gas_slope_moment fun a => lam a/2]
  apply slopeMoment_mono (fun _ => by positivity)
  intro p hp k hk
  have hp' : (∑ S, (p S:ℝ))=q := by exact_mod_cast (mem_piAntidiag.mp hp).1
  have hk' : (∑ S, (k S:ℝ))=q := by exact_mod_cast (mem_piAntidiag.mp hk).1
  have hcoord (a : Fin m) : (slopeDifference (gasSlope fun a => lam a/2) p k a)^2 ≤
      (slopeDifference v p k (f a))^2 := by
    obtain ⟨d,hd⟩ : ∃ d : ℤ, (d:ℝ)=(occ p a:ℝ)-occ k a := ⟨(occ p a:ℤ)-occ k a,by push_cast; ring⟩
    have hA : slopeDifference (gasSlope lam) p k a=lam a*d := by
      unfold slopeDifference
      rw [gas_energy,gas_energy,hd]
      ring
    have hhalf : slopeDifference (gasSlope fun a => lam a/2) p k a=lam a*d/2 := by
      unfold slopeDifference
      rw [gas_energy,gas_energy,hd]
      ring
    have hE : slopeDifference v p k (f a)-lam a*d =
        ∑ S, ((p S:ℝ)-k S)*(v (f a) S-(c a+gasSlope lam a S)) := by
      rw [←hA]
      unfold slopeDifference replicaMultiplicityEnergy
      simp only [sub_mul,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,←sum_mul,hp',hk']
      ring
    have herr : |slopeDifference v p k (f a)-lam a*d| ≤ |lam a|/2 := by
      rw [hE]
      calc
        |∑ S, ((p S:ℝ)-k S)*(v (f a) S-(c a+gasSlope lam a S))| ≤
            ∑ S, |((p S:ℝ)-k S)*(v (f a) S-(c a+gasSlope lam a S))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ S, ((p S:ℝ)+k S)*(|lam a|/(4*q)) := by
          apply sum_le_sum
          intro S _
          rw [abs_mul]
          have hp0 : (0:ℝ) ≤ p S := Nat.cast_nonneg _
          have hk0 : (0:ℝ) ≤ k S := Nat.cast_nonneg _
          exact mul_le_mul (abs_le.mpr ⟨by linarith only [hp0,hk0],by linarith only [hp0,hk0]⟩)
            (hv a S) (abs_nonneg _) (add_nonneg hp0 hk0)
        _ = 2*q*(|lam a|/(4*q)) := by
          rw [←sum_mul,sum_add_distrib,hp',hk']
          ring
        _ ≤ |lam a|/2 := by
          rcases eq_or_ne (q:ℝ) 0 with hq | hq
          · rw [hq,mul_zero,zero_mul]
            positivity
          · have hx : 2*(q:ℝ)*(|lam a|/(4*q))=|lam a|/2*(q/q) := by ring
            rw [hx,div_self hq,mul_one]
    have hAd : lam a*d=0 ∨ |lam a| ≤ |lam a*d| := by
      rcases eq_or_ne d 0 with h0 | h0
      · left
        rw [h0,Int.cast_zero,mul_zero]
      · right
        have h1 : (1:ℝ) ≤ |(d:ℝ)| := by exact_mod_cast Int.one_le_abs h0
        rw [abs_mul]
        exact le_mul_of_one_le_right (abs_nonneg _) h1
    rw [hhalf]
    apply sq_le_sq.mpr
    have htri := abs_sub_abs_le_abs_sub (lam a*d) (slopeDifference v p k (f a))
    rw [abs_sub_comm] at htri
    have h2 : |lam a*d/2|=|lam a*d|/2 := by rw [abs_div,abs_two]
    rw [h2]
    rcases hAd with h0 | h1
    · rw [h0,abs_zero,zero_div]
      exact abs_nonneg _
    · linarith only [htri,herr,h1]
  calc
    (∑ a, (slopeDifference (gasSlope fun a => lam a/2) p k a)^2) ≤
        ∑ a, (slopeDifference v p k (f a))^2 := sum_le_sum fun a _ => hcoord a
    _ = ∑ l ∈ (univ : Finset (Fin m)).map f, (slopeDifference v p k l)^2 := by rw [sum_map]
    _ ≤ ∑ l, (slopeDifference v p k l)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => sq_nonneg _

/-- The moment decreases with the size of the independent field. -/
theorem slopeMoment_anti {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (v : J → I → ℝ) (q : ℕ) {L₁ L₂ : ℝ}
    (h : |L₁| ≤ |L₂|) : slopeMoment w v q L₂ ≤ slopeMoment w v q L₁ := by
  have hsq : L₁^2 ≤ L₂^2 := sq_le_sq.mpr h
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (fidelityReplicaMultiplicityWeight_nonneg hw p k)
  apply exp_le_exp.mpr
  have he (L : ℝ) : (∑ l, (L*slopeDifference v p k l)^2)=L^2*∑ l, (slopeDifference v p k l)^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [he L₁,he L₂]
  have hn : 0 ≤ ∑ l, (slopeDifference v p k l)^2 := sum_nonneg fun l _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_right hsq hn]

omit [DecidableEq I] in
private theorem sum_extend {I' M : Type*} [Fintype I'] [AddCommMonoid M] (e : I' ↪ I)
    (w' : I' → ℝ) (F : I → ℝ → M) (hF : ∀ i, F i 0=0) :
    ∑ i, F i (Function.extend e w' 0 i)=∑ j, F (e j) (w' j) := by
  rw [←sum_subset (subset_univ (univ.map e)),sum_map]
  · exact sum_congr rfl fun j _ => by rw [e.injective.extend_apply]
  · intro i _ hi
    have hb : ¬∃ j, e j=i := fun ⟨j,hj⟩ => hi (mem_map.mpr ⟨j,mem_univ _,hj⟩)
    rw [Function.extend_apply' _ _ _ hb]
    exact hF i

/-- Weights supported on an embedded family of levels see only that family. -/
theorem slopeMoment_extend {I' : Type*} [Fintype I'] [DecidableEq I'] (e : I' ↪ I) (w' : I' → ℝ)
    (v : J → I → ℝ) (q : ℕ) (L : ℝ) :
    slopeMoment (Function.extend e w' 0) v q L=slopeMoment w' (fun l i => v l (e i)) q L := by
  have h := slopeMoment_eq_integral (Function.extend e w' 0) v q L
  have h' := slopeMoment_eq_integral w' (fun l i => v l (e i)) q L
  have hfid (g : J → ℝ) :
      twistedFiniteSpectralFidelity (Function.extend e w' 0) (fieldEnergy v g) (fun _ => 1) L =
        twistedFiniteSpectralFidelity w' (fieldEnergy (fun l i => v l (e i)) g) (fun _ => 1) L := by
    unfold twistedFiniteSpectralFidelity twistedFiniteSpectralAmplitude
    congr 2
    exact sum_extend e w' (fun i x => (x:ℂ)*1*Complex.exp (((fieldEnergy v g i*L:ℝ):ℂ)*Complex.I))
      fun i => by simp
  simp_rw [hfid] at h
  exact_mod_cast h.trans h'.symm

/-- Some 2^m of the levels are labelled by the sets of m excitations so
that, in m distinct coordinates, the level vector is the occupation number
of one excitation times an increment of squared size at least 4δ, up to
an error of a quarter of the increment divided by the order. -/
def gasLike (v : J → I → ℝ) (m q : ℕ) (δ : ℝ) : Prop :=
  ∃ (e : (Fin m → Bool) ↪ I) (f : Fin m ↪ J) (lam c : Fin m → ℝ),
    (∀ a, 4*δ ≤ lam a^2) ∧ ∀ a S, |v (f a) (e S)-(c a+gasSlope lam a S)| ≤ |lam a|/(4*q)

/-- Uniform weights on an embedded family of 2^m levels are capped by
2^{-m} and sum to one. -/
theorem gas_weights {m : ℕ} (e : (Fin m → Bool) ↪ I) :
    (∀ i, Function.extend e (fun _ => (1/2:ℝ)^m) 0 i ∈ Set.Icc 0 ((1/2:ℝ)^m)) ∧
      ∑ i, Function.extend e (fun _ => (1/2:ℝ)^m) 0 i=1 := by
  have hpos : (0:ℝ) ≤ (1/2:ℝ)^m := by positivity
  refine ⟨fun i => ?_,?_⟩
  · by_cases hi : ∃ S, e S=i
    · obtain ⟨S,rfl⟩ := hi
      rw [e.injective.extend_apply]
      exact ⟨hpos,le_rfl⟩
    · rw [Function.extend_apply' _ _ _ hi]
      exact ⟨le_rfl,hpos⟩
  · have hs := sum_extend e (fun _ : Fin m → Bool => (1/2:ℝ)^m) (fun _ x => x) fun _ => rfl
    rw [hs,sum_const,card_univ,Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,
      Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_pow]
    norm_num

/-- Uniform weights on the labelled levels have moment at most the gas
bound at half the increments. -/
theorem gasLike_moment {v : J → I → ℝ} {m q : ℕ} {δ : ℝ} (h : gasLike v m q δ) (L : ℝ) :
    ∃ w : I → ℝ, (∀ i, w i ∈ Set.Icc 0 ((1/2:ℝ)^m)) ∧ ∑ i, w i=1 ∧
      slopeMoment w v q L ≤ (((2*q).choose q:ℝ)/4^q+exp (-(L^2*δ)/2))^m := by
  obtain ⟨e,f,lam,c,hlam,hv⟩ := h
  obtain ⟨hw,hone⟩ := gas_weights (I:=I) e
  refine ⟨_,hw,hone,?_⟩
  rw [slopeMoment_extend]
  exact (near_gas_moment_le lam c (fun l S => v l (e S)) f q hv L).trans
    (excitation_product_le (fun a => lam a/2) q L fun a => by linarith only [hlam a])

#print axioms gas_slope_moment
#print axioms gas_slope_moment_le
#print axioms gas_coordinates_moment_le
#print axioms gasLike_moment
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge