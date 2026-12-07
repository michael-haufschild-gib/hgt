import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.SeparatedSlopes.Resonances

/-! # A dilute gas is nearly free of collisions

Levels are labelled by sets of excitations and their vectors count the
excitations. Two order-q multisets of levels collide only when they excite
every excitation equally often; the second multiset then lies inside the
union of the labels of the first. If such a union contains the labels of
levels of total weight at most b, the moment is at most b^q + e^{-L²δ/2}.
For few excitations among many, b^q is close to the count 1/r^q with
uniform weights on all r levels, where the full cube only reaches
r^{-(2q - log₂ C(2q,q))}. -/

open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Number of times a multiset of levels excites one excitation. -/
private def labelOcc {m : ℕ} (S : I → Fin m → Bool) (p : I → ℕ) (a : Fin m) : ℕ :=
  ∑ i, if S i a then p i else 0

/-- Levels all of whose excitations occur in the multiset p. -/
def unionLevels {m : ℕ} (S : I → Fin m → Bool) (p : I → ℕ) : Finset I :=
  univ.filter fun i => ∀ a, S i a=true → ∃ j, 0<p j ∧ S j a=true

omit [DecidableEq I] in
private theorem label_energy {m : ℕ} (S : I → Fin m → Bool) (lam c : Fin m → ℝ) (a : Fin m)
    (p : I → ℕ) :
    replicaMultiplicityEnergy (fun i => c a+gasSlope lam a (S i)) p =
      c a*(∑ i, (p i:ℝ))+lam a*(labelOcc S p a:ℝ) := by
  unfold replicaMultiplicityEnergy gasSlope labelOcc
  rw [Nat.cast_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : S i a=true
  · simp only [h,↓reduceIte]
    ring
  · simp only [h]
    push_cast
    ring

/-- Multisets with different occupation numbers are separated: the
quantized difference survives the errors with half its size. -/
private theorem label_separated {m : ℕ} (S : I → Fin m → Bool) (f : Fin m ↪ J)
    (lam c : Fin m → ℝ) (v : J → I → ℝ) (q : ℕ) {δ : ℝ} (hlam : ∀ a, 4*δ ≤ lam a^2)
    (hv : ∀ a i, |v (f a) i-(c a+gasSlope lam a (S i))| ≤ |lam a|/(4*q))
    {p k : I → ℕ} (hp : p ∈ (univ : Finset I).piAntidiag q)
    (hk : k ∈ (univ : Finset I).piAntidiag q) (hne : labelOcc S p ≠ labelOcc S k) :
    δ ≤ ∑ l, (slopeDifference v p k l)^2 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  have hp' : (∑ i, (p i:ℝ))=q := by exact_mod_cast (mem_piAntidiag.mp hp).1
  have hk' : (∑ i, (k i:ℝ))=q := by exact_mod_cast (mem_piAntidiag.mp hk).1
  obtain ⟨d,hd,hd0⟩ : ∃ d : ℤ, (d:ℝ)=(labelOcc S p a:ℝ)-labelOcc S k a ∧ d ≠ 0 :=
    ⟨(labelOcc S p a:ℤ)-labelOcc S k a,by push_cast; ring,sub_ne_zero.mpr (by exact_mod_cast ha)⟩
  have hE : slopeDifference v p k (f a)-lam a*d =
      ∑ i, ((p i:ℝ)-k i)*(v (f a) i-(c a+gasSlope lam a (S i))) := by
    have h1 := label_energy S lam c a p
    have h2 := label_energy S lam c a k
    rw [hp'] at h1
    rw [hk'] at h2
    have h3 : lam a*d=replicaMultiplicityEnergy (fun i => c a+gasSlope lam a (S i)) p-
        replicaMultiplicityEnergy (fun i => c a+gasSlope lam a (S i)) k := by
      rw [h1,h2,hd]
      ring
    rw [h3]
    unfold slopeDifference replicaMultiplicityEnergy
    simp only [sub_mul,mul_sub,sum_sub_distrib]
  have herr : |slopeDifference v p k (f a)-lam a*d| ≤ |lam a|/2 := by
    rw [hE]
    calc
      |∑ i, ((p i:ℝ)-k i)*(v (f a) i-(c a+gasSlope lam a (S i)))| ≤
          ∑ i, |((p i:ℝ)-k i)*(v (f a) i-(c a+gasSlope lam a (S i)))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ((p i:ℝ)+k i)*(|lam a|/(4*q)) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        have hp0 : (0:ℝ) ≤ p i := Nat.cast_nonneg _
        have hk0 : (0:ℝ) ≤ k i := Nat.cast_nonneg _
        exact mul_le_mul (abs_le.mpr ⟨by linarith only [hp0,hk0],by linarith only [hp0,hk0]⟩)
          (hv a i) (abs_nonneg _) (add_nonneg hp0 hk0)
      _ = 2*q*(|lam a|/(4*q)) := by
        rw [←sum_mul,sum_add_distrib,hp',hk']
        ring
      _ ≤ |lam a|/2 := by
        rcases eq_or_ne (q:ℝ) 0 with hq | hq
        · rw [hq,mul_zero,zero_mul]
          positivity
        · have hx : 2*(q:ℝ)*(|lam a|/(4*q))=|lam a|/2*(q/q) := by ring
          rw [hx,div_self hq,mul_one]
  have h1 : |lam a| ≤ |lam a*d| := by
    have h1' : (1:ℝ) ≤ |(d:ℝ)| := by exact_mod_cast Int.one_le_abs hd0
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) h1'
  have htri := abs_sub_abs_le_abs_sub (lam a*d) (slopeDifference v p k (f a))
  rw [abs_sub_comm] at htri
  have hbig : |lam a|/2 ≤ |slopeDifference v p k (f a)| := by linarith only [htri,herr,h1]
  have h2 : (|lam a|/2)^2 ≤ |slopeDifference v p k (f a)|^2 :=
    pow_le_pow_left₀ (by positivity) hbig 2
  rw [sq_abs,div_pow,sq_abs] at h2
  have h3 : (slopeDifference v p k (f a))^2 ≤ ∑ l, (slopeDifference v p k l)^2 :=
    single_le_sum (f:=fun l => (slopeDifference v p k l)^2) (fun l _ => sq_nonneg _)
      (mem_univ (f a))
  linarith only [h2,h3,hlam a]

/-- The moment of a labelled family: the weight inside a union of q labels
to the power q, plus the Gaussian tail of the smallest increment. -/
theorem dilute_gas_moment_le {m : ℕ} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (S : I → Fin m → Bool) (f : Fin m ↪ J) (lam c : Fin m → ℝ) (v : J → I → ℝ) (q : ℕ)
    {δ b : ℝ} (hlam : ∀ a, 4*δ ≤ lam a^2)
    (hv : ∀ a i, |v (f a) i-(c a+gasSlope lam a (S i))| ≤ |lam a|/(4*q))
    (hb : ∀ p ∈ (univ : Finset I).piAntidiag q, ∑ i ∈ unionLevels S p, w i ≤ b) (L : ℝ) :
    slopeMoment w v q L ≤ b^q+exp (-(L^2*δ)/2) := by
  let W := fidelityReplicaMultiplicityWeight w
  let P := (univ : Finset I).piAntidiag q
  let a (p : I → ℕ) : ℝ := (Nat.multinomial univ p:ℝ)*∏ i, w i^p i
  have ha (p : I → ℕ) : 0 ≤ a p :=
    mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ => pow_nonneg (hw i) _)
  have hW (p k : I → ℕ) : W p k=a p*a k := by
    dsimp only [W,a]
    unfold fidelityReplicaMultiplicityWeight
    ring
  have hterm (p k : I → ℕ) (hp : p ∈ P) (hk : k ∈ P) :
      W p k*exp (-(∑ l, (L*slopeDifference v p k l)^2)/2) ≤
        (if labelOcc S p=labelOcc S k then W p k else 0)+W p k*exp (-(L^2*δ)/2) := by
    have hn : 0 ≤ W p k := fidelityReplicaMultiplicityWeight_nonneg hw p k
    by_cases h : labelOcc S p=labelOcc S k
    · rw [if_pos h]
      have hneg : -(∑ l, (L*slopeDifference v p k l)^2)/2 ≤ 0 := by
        have h0 := sum_nonneg fun l (_ : l ∈ (univ : Finset J)) =>
          sq_nonneg (L*slopeDifference v p k l)
        linarith only [h0]
      exact (mul_le_of_le_one_right hn (exp_le_one_iff.mpr hneg)).trans
        (le_add_of_nonneg_right (mul_nonneg hn (exp_pos _).le))
    · rw [if_neg h,zero_add]
      apply mul_le_mul_of_nonneg_left _ hn
      apply exp_le_exp.mpr
      have he : (∑ l, (L*slopeDifference v p k l)^2)=L^2*∑ l, (slopeDifference v p k l)^2 := by
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by ring
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left (label_separated S f lam c v q hlam hv hp hk h)
        (sq_nonneg L)]
  have htotal : (∑ p ∈ P, ∑ k ∈ P, W p k)=1 := sum_fidelityReplicaMultiplicityWeight_eq_one w q hsum
  have hmass : (∑ p ∈ P, a p)=1 := by
    have h := sum_pow_eq_sum_piAntidiag (univ : Finset I) w q
    rw [hsum,one_pow] at h
    exact h.symm
  -- a multiset colliding with p lies inside the union of the labels of p
  have hinner (p : I → ℕ) (hp : p ∈ P) :
      (∑ k ∈ P, if labelOcc S p=labelOcc S k then a k else 0) ≤ b^q := by
    let w' : I → ℝ := fun i => if i ∈ unionLevels S p then w i else 0
    have hw' (i : I) : 0 ≤ w' i := by
      dsimp only [w']
      split_ifs
      · exact hw i
      · exact le_rfl
    have hpow : (∑ i, w' i)^q=∑ k ∈ P, (Nat.multinomial univ k:ℝ)*∏ i, w' i^k i :=
      sum_pow_eq_sum_piAntidiag (univ : Finset I) w' q
    have hs : (∑ i, w' i)=∑ i ∈ unionLevels S p, w i := by
      dsimp only [w']
      rw [sum_ite_mem,univ_inter]
    have hle : (∑ k ∈ P, if labelOcc S p=labelOcc S k then a k else 0) ≤
        ∑ k ∈ P, (Nat.multinomial univ k:ℝ)*∏ i, w' i^k i := by
      apply sum_le_sum
      intro k _
      by_cases h : labelOcc S p=labelOcc S k
      · rw [if_pos h]
        apply le_of_eq
        dsimp only [a]
        congr 1
        apply prod_congr rfl
        intro i _
        by_cases hki : k i=0
        · rw [hki,pow_zero,pow_zero]
        · have hi : i ∈ unionLevels S p := by
            rw [unionLevels,mem_filter]
            refine ⟨mem_univ _,fun e he => ?_⟩
            have hpos : 0<labelOcc S k e := by
              unfold labelOcc
              apply sum_pos' (fun j _ => Nat.zero_le _) ⟨i,mem_univ _,?_⟩
              rw [if_pos he]
              exact Nat.pos_of_ne_zero hki
            rw [←h] at hpos
            unfold labelOcc at hpos
            obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
            by_cases hSj : S j e=true
            · rw [if_pos hSj] at hj
              exact ⟨j,Nat.pos_of_ne_zero hj,hSj⟩
            · rw [if_neg hSj] at hj
              exact absurd rfl hj
          dsimp only [w']
          rw [if_pos hi]
      · rw [if_neg h]
        exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ => pow_nonneg (hw' i) _)
    rw [←hpow,hs] at hle
    exact hle.trans (pow_le_pow_left₀ (sum_nonneg fun i _ => hw i) (hb p hp) q)
  have hcoll : (∑ p ∈ P, ∑ k ∈ P, if labelOcc S p=labelOcc S k then W p k else 0) ≤ b^q := by
    calc
      (∑ p ∈ P, ∑ k ∈ P, if labelOcc S p=labelOcc S k then W p k else 0) =
          ∑ p ∈ P, a p*∑ k ∈ P, if labelOcc S p=labelOcc S k then a k else 0 := by
        apply sum_congr rfl
        intro p _
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [hW,mul_ite,mul_zero]
      _ ≤ ∑ p ∈ P, a p*b^q :=
        sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hinner p hp) (ha p)
      _ = b^q := by rw [←sum_mul,hmass,one_mul]
  calc
    slopeMoment w v q L ≤ ∑ p ∈ P, ∑ k ∈ P,
        ((if labelOcc S p=labelOcc S k then W p k else 0)+W p k*exp (-(L^2*δ)/2)) :=
      sum_le_sum fun p hp => sum_le_sum fun k hk => hterm p k hp hk
    _ = (∑ p ∈ P, ∑ k ∈ P, if labelOcc S p=labelOcc S k then W p k else 0)+
        exp (-(L^2*δ)/2) := by
      simp only [sum_add_distrib,←sum_mul]
      rw [htotal,one_mul]
    _ ≤ _ := add_le_add hcoll le_rfl

/-- A dilute gas among the levels: every level is labelled by a set of the
m excitations and, outside at most β card I levels, has the gas form in m
coordinates; the union of the labels of any q levels contains the labels of
at most B levels. -/
def diluteGas (v : J → I → ℝ) (m q : ℕ) (δ β B : ℝ) : Prop :=
  ∃ (S : I → Fin m → Bool) (f : Fin m ↪ J) (lam c : Fin m → ℝ) (Bad : Finset I),
    (∀ a, 4*δ ≤ lam a^2) ∧ (Bad.card:ℝ) ≤ β*Fintype.card I ∧
      (∀ i ∉ Bad, ∀ a, |v (f a) i-(c a+gasSlope lam a (S i))| ≤ |lam a|/(4*q)) ∧
        ∀ p ∈ (univ : Finset I).piAntidiag q, ((unionLevels S p).card:ℝ) ≤ B

/-- Uniform weights on all levels of a dilute gas. -/
theorem diluteGas_moment [Nonempty I] {v : J → I → ℝ} {m q : ℕ} {δ β B : ℝ}
    (h : diluteGas v m q δ β B) (L : ℝ) :
    slopeMoment (fun _ : I => (Fintype.card I:ℝ)⁻¹) v q L ≤
      (4^q*((B/Fintype.card I)^q+exp (-(L^2*δ)/2))+(4*β)^(2*q))/2 := by
  classical
  obtain ⟨S,f,lam,c,Bad,hlam,hbad,hv,hB⟩ := h
  have hN : (0:ℝ)<Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : (0:ℝ) ≤ (Fintype.card I:ℝ)⁻¹ := (inv_pos.mpr hN).le
  have hone : ∑ _i : I, (Fintype.card I:ℝ)⁻¹=1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hN.ne'
  -- the exempt levels receive the gas vectors of their labels
  let v' : J → I → ℝ := fun l i =>
    if i ∈ Bad then ∑ a, (if f a=l then c a+gasSlope lam a (S i) else 0) else v l i
  have hv' (a : Fin m) (i : I) : |v' (f a) i-(c a+gasSlope lam a (S i))| ≤ |lam a|/(4*q) := by
    by_cases hi : i ∈ Bad
    · have hfill : v' (f a) i=c a+gasSlope lam a (S i) := by
        dsimp only [v']
        rw [if_pos hi]
        simp only [f.injective.eq_iff]
        rw [sum_ite_eq' univ a,if_pos (mem_univ a)]
      rw [hfill,sub_self,abs_zero]
      positivity
    · dsimp only [v']
      rw [if_neg hi]
      exact hv i hi a
  have hgas := dilute_gas_moment_le (fun _ => hinv) hone S f lam c v' q hlam hv'
    (b:=B/Fintype.card I) (fun p hp => by
      rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hB p hp) hinv) L
  have hBw : ∑ _i ∈ Bad, (Fintype.card I:ℝ)⁻¹ ≤ β := by
    rw [sum_const,nsmul_eq_mul]
    calc
      (Bad.card:ℝ)*(Fintype.card I:ℝ)⁻¹ ≤ β*Fintype.card I*(Fintype.card I:ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hbad hinv
      _ = β := by rw [mul_assoc,mul_inv_cancel₀ hN.ne',mul_one]
  have hper := slopeMoment_perturb (w:=fun _ : I => (Fintype.card I:ℝ)⁻¹) (fun _ => hinv) v v'
    Bad hBw (fun i hi l => by dsimp only [v']; rw [if_neg hi]) q L
  refine hper.trans ?_
  have h4 : (0:ℝ) ≤ 4^q := by positivity
  linarith only [mul_le_mul_of_nonneg_left hgas h4]

/-- Subsets of size at most w of a set of N elements. -/
private theorem sum_choose_le (N w : ℕ) : ∑ j ∈ range (w+1), N.choose j ≤ (N+1)^w := by
  rw [add_pow]
  simp only [Nat.cast_id]
  apply sum_le_sum
  intro j hj
  have h2 : 1 ≤ w.choose j := Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hj))
  calc
    N.choose j ≤ N^j := Nat.choose_le_pow N j
    _ = N^j*1^(w-j)*1 := by rw [one_pow,mul_one,mul_one]
    _ ≤ N^j*1^(w-j)*w.choose j := Nat.mul_le_mul_left _ h2

/-- Distinct labels with at most w excitations: a union of q labels has at
most q w excitations and contains at most (q w + 1)^w labels. -/
theorem unionLevels_card_le {m : ℕ} (S : I → Fin m → Bool) (hS : Function.Injective S) (w q : ℕ)
    (hw : ∀ i, (univ.filter fun a => S i a=true).card ≤ w) {p : I → ℕ}
    (hp : p ∈ (univ : Finset I).piAntidiag q) : (unionLevels S p).card ≤ (q*w+1)^w := by
  classical
  let lab (i : I) : Finset (Fin m) := univ.filter fun a => S i a=true
  let supp : Finset I := univ.filter fun j => 0<p j
  let U : Finset (Fin m) := supp.biUnion lab
  have hsupp : supp.card ≤ q := by
    have h1 : supp.card ≤ ∑ j ∈ supp, p j := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun j hj => (mem_filter.mp hj).2
    have h2 : ∑ j ∈ supp, p j ≤ ∑ j, p j := sum_le_sum_of_subset (subset_univ _)
    exact h1.trans (h2.trans_eq (mem_piAntidiag.mp hp).1)
  have hU : U.card ≤ q*w := by
    calc
      U.card ≤ ∑ j ∈ supp, (lab j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ supp, w := sum_le_sum fun j _ => hw j
      _ = supp.card*w := by rw [sum_const,smul_eq_mul]
      _ ≤ q*w := Nat.mul_le_mul_right w hsupp
  -- the labels of the levels in the union are subsets of U of size at most w
  let T : Finset (Finset (Fin m)) := (range (w+1)).biUnion fun j => U.powersetCard j
  have hmaps : Set.MapsTo lab (unionLevels S p) T := by
    intro i hi
    have hi' : ∀ a, S i a=true → ∃ j, 0<p j ∧ S j a=true := by
      have h0 := mem_coe.mp hi
      rw [unionLevels,mem_filter] at h0
      exact h0.2
    rw [mem_coe,mem_biUnion]
    refine ⟨(lab i).card,mem_range.mpr (Nat.lt_succ_of_le (hw i)),mem_powersetCard.mpr ⟨?_,rfl⟩⟩
    intro a ha
    obtain ⟨j,hj,hja⟩ := hi' a (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,mem_filter.mpr ⟨mem_univ _,hja⟩⟩
  have hinj : Set.InjOn lab (unionLevels S p) := by
    intro i _ i' _ h
    apply hS
    funext a
    have h1 : a ∈ lab i ↔ a ∈ lab i' := by rw [h]
    simp only [lab,mem_filter,mem_univ,true_and] at h1
    exact Bool.eq_iff_iff.mpr h1
  calc
    (unionLevels S p).card ≤ T.card := card_le_card_of_injOn lab hmaps hinj
    _ ≤ ∑ j ∈ range (w+1), (U.powersetCard j).card := card_biUnion_le
    _ = ∑ j ∈ range (w+1), U.card.choose j := by simp only [card_powersetCard]
    _ ≤ (U.card+1)^w := sum_choose_le _ _
    _ ≤ (q*w+1)^w := Nat.pow_le_pow_left (Nat.succ_le_succ hU) w

/-- A sparse gas: the levels carry distinct sets of at most w of the m
excitations and, outside at most β card I levels, have the gas form. -/
def sparseGas (v : J → I → ℝ) (m q w : ℕ) (δ β : ℝ) : Prop :=
  ∃ (S : I → Fin m → Bool) (f : Fin m ↪ J) (lam c : Fin m → ℝ) (Bad : Finset I),
    Function.Injective S ∧ (∀ i, (univ.filter fun a => S i a=true).card ≤ w) ∧
      (∀ a, 4*δ ≤ lam a^2) ∧ (Bad.card:ℝ) ≤ β*Fintype.card I ∧
        ∀ i ∉ Bad, ∀ a, |v (f a) i-(c a+gasSlope lam a (S i))| ≤ |lam a|/(4*q)

omit [Fintype J] in
theorem sparseGas.diluteGas {v : J → I → ℝ} {m q w : ℕ} {δ β : ℝ} (h : sparseGas v m q w δ β) :
    diluteGas v m q δ β (((q*w+1)^w:ℕ):ℝ) := by
  obtain ⟨S,f,lam,c,Bad,hS,hw,hlam,hbad,hv⟩ := h
  exact ⟨S,f,lam,c,Bad,hlam,hbad,hv,fun p hp => by
    exact_mod_cast unionLevels_card_le S hS w q hw hp⟩

local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

/-- If the first r levels form a dilute gas outside an event of the base
field, every date of the octave [T/2,T] costs more than s gates. The
reading error is that of uniform weights, linear in r. -/
theorem dilute_gas_edge_octave (n r m : ℕ) (hr : r ≤ Fintype.card (Fin (n+2) → Bool))
    (hr₀ : 0<r) {T L ρ δ β B η A : ℝ} (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (hη : 0<η)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (q s : ℕ) (ε : ℝ) (hε : ε+A*η+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    pathPauliDisorderLaw.real {ω | ∃ t ∈ Set.Icc (T/2) T, HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)} ≤
      pathPauliDisorderLaw.real {ω | A<‖pathHamiltonian (pathPauliDisorderShell ω n)‖} +
        ((fieldLaw n).real {h | ¬diluteGas (v h) m q δ β B} +
          ((⌊T/(2*η)⌋₊:ℝ)+1)*(atMostQuarterCircuitEntropyBound (n+2) s*
            ((4^q*((B/r)^q+Real.exp (-(L^2*δ)/8))+(4*β)^(2*q))/2)/
              (1-(ε+A*η+ρ+1/4))^(2*q)) +
          4*Fintype.card (PathLabel n)*(r:ℝ)*L^2/(T*ρ)) := by
  intro R v
  have hr' : (0:ℝ)<r := Nat.cast_pos.mpr hr₀
  have hcard : Fintype.card R=r := by
    rw [Fintype.card_coe]
    change (firstRanks (Fin (n+2) → Bool) r hr).card=r
    rw [firstRanks,card_map,card_univ,Fintype.card_fin]
  haveI : Nonempty R := Fintype.card_pos_iff.mp (by rw [hcard]; exact hr₀)
  have hμ : 0 ≤ (4^q*((B/r)^q+Real.exp (-(L^2*δ)/8))+(4*β)^(2*q))/2 :=
    div_nonneg (add_nonneg (mul_nonneg (by positivity)
      (add_nonneg (pow_nonneg (div_nonneg hB hr'.le) _) (Real.exp_pos _).le))
        ((even_two_mul q).pow_nonneg _)) (by norm_num)
  have h := moment_edge_octave n r hr hT hL hρ (inv_pos.mpr hr') hμ hη hA q s ε hε
  have hprice : 4*(Fintype.card (PathLabel n):ℝ)*(r:ℝ)^2*(r:ℝ)⁻¹*L^2/(T*ρ) =
      4*Fintype.card (PathLabel n)*(r:ℝ)*L^2/(T*ρ) := by
    field_simp
  rw [←hprice]
  refine h.trans (add_le_add le_rfl (add_le_add (add_le_add (measureReal_mono ?_) le_rfl) le_rfl))
  intro h hh hgas
  apply hh
  have hm := diluteGas_moment hgas (L/2)
  rw [hcard] at hm
  have he : -((L/2)^2*δ)/2=-(L^2*δ)/8 := by ring
  rw [he] at hm
  refine ⟨fun _ => (r:ℝ)⁻¹,fun _ => ⟨(inv_pos.mpr hr').le,le_rfl⟩,?_,hm⟩
  rw [sum_const,card_univ,hcard,nsmul_eq_mul]
  exact mul_inv_cancel₀ hr'.ne'

/-- The first r levels carry distinct sets of at most w excitations: the
collision term is ((q w + 1)^w / r)^q, small as soon as r exceeds the
number of labels inside a union of q labels. -/
theorem sparse_gas_edge_octave (n r m w : ℕ) (hr : r ≤ Fintype.card (Fin (n+2) → Bool))
    (hr₀ : 0<r) {T L ρ δ β η A : ℝ} (hT : 0<T) (hL : |L| ≤ T) (hρ : 0<ρ) (hη : 0<η)
    (hA : 0 ≤ A) (q s : ℕ) (ε : ℝ) (hε : ε+A*η+ρ<3/4) :
    let R := firstRanks (Fin (n+2) → Bool) r hr
    let v (h : Coeff n) (l : PathLabel n) (i : R) :=
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 h) l i.val
    pathPauliDisorderLaw.real {ω | ∃ t ∈ Set.Icc (T/2) T, HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)} ≤
      pathPauliDisorderLaw.real {ω | A<‖pathHamiltonian (pathPauliDisorderShell ω n)‖} +
        ((fieldLaw n).real {h | ¬sparseGas (v h) m q w δ β} +
          ((⌊T/(2*η)⌋₊:ℝ)+1)*(atMostQuarterCircuitEntropyBound (n+2) s*
            ((4^q*(((((q*w+1)^w:ℕ):ℝ)/r)^q+Real.exp (-(L^2*δ)/8))+(4*β)^(2*q))/2)/
              (1-(ε+A*η+ρ+1/4))^(2*q)) +
          4*Fintype.card (PathLabel n)*(r:ℝ)*L^2/(T*ρ)) := by
  intro R v
  have h := dilute_gas_edge_octave n r m hr hr₀ hT hL hρ hη hA
    (Nat.cast_nonneg _ : (0:ℝ) ≤ (((q*w+1)^w:ℕ):ℝ)) q s ε hε (δ:=δ) (β:=β)
  exact h.trans (add_le_add le_rfl (add_le_add (add_le_add
    (measureReal_mono fun h hh hs => hh hs.diluteGas) le_rfl) le_rfl))

#print axioms dilute_gas_moment_le
#print axioms dilute_gas_edge_octave
#print axioms sparse_gas_edge_octave
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge