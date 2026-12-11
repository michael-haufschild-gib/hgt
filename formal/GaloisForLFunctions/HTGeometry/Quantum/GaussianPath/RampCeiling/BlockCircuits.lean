import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeCeiling.BlockFit
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Subregister.Evolution
import GaloisForLFunctions.HTGeometry.FiniteHorizonCStarPerturbationLaw

/-!
# Circuits for the three-layer fit, sliced in time

A chain whose couplings respect a partition of the sites into classes of
diameter at most D evolves as the product of the evolutions of its classes,
and each factor is an exact circuit of packetCost(2D+3) gates. The three
layers of the block fit with marks every w sites therefore cost
3((n+1)/w+2) · packetCost(4w+3) gates. Slicing [0,t] into r steps and
fitting each step: a circuit of r times that many gates within

  r · 4K (18 M t/r)^w / (w-2)!

of U_t, for couplings at most M in modulus.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RampCeiling
open NonFolding UntouchedSites Dephasing.GappedSpin.CentralCut ShallowTargets DiagonalSynthesis
  Subregister
open private restricted_supported from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.PacketSplit
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
local instance instCStarRegRamp (N : ℕ) : CStarAlgebra (Reg N) where
local instance instRatRegRamp (N : ℕ) : NormedAlgebra ℚ (Reg N) := .restrictScalars ℚ ℂ _

variable {n : ℕ}

theorem realizes_mono {N P Q : ℕ} {U : Register N} (h : Realizes P U) (hPQ : P ≤ Q) :
    Realizes Q U := by
  obtain ⟨z,hz,C,hC,rfl⟩ := h
  exact ⟨z,hz,C,hC.trans hPQ,rfl⟩

theorem realizes_pow {N P : ℕ} {U : Register N} (h : Realizes P U) (r : ℕ) :
    Realizes (r*P) (U^r) := by
  induction r with
  | zero => simpa using Realizes.one N
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h

theorem packetCost_mono {j k : ℕ} (h : j ≤ k) : packetCost j ≤ packetCost k := by
  unfold packetCost
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) h) 2)

theorem unitaryEvolution_nat_mul {N : ℕ} (H : Reg N) (r : ℕ) (τ : ℝ) :
    unitaryEvolution H (r*τ)=unitaryEvolution H τ^r := by
  induction r with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero]
    unfold unitaryEvolution
    rw [zero_smul,NormedSpace.exp_zero]
  | succ k ih =>
    rw [pow_succ,←ih,Nat.cast_succ,add_mul,one_mul]
    unfold unitaryEvolution
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)

theorem pathHamiltonian_zero_shell : pathHamiltonian (0 : PathShell n)=0 := by
  rw [pathHamiltonian_eq_sum]
  exact sum_eq_zero fun l _ => by rw [PiLp.zero_apply,Complex.ofReal_zero,zero_smul]

section Classes

/-- The part of a shell on the classes in s. -/
def classPart (κ : ℕ → ℕ) (v : PathShell n) (s : Finset ℕ) : PathShell n :=
  restricted (fun l => κ (labelLo l) ∈ s ∧ v l ≠ 0) v

variable (κ : ℕ → ℕ) (v : PathShell n)

theorem classPart_supported (hv : ∀ l, v l ≠ 0 → κ (labelLo l)=κ (labelHi l)) (s : Finset ℕ) :
    IsSiteSupported (univ.filter fun j : Fin (n+2) => κ j.val ∈ s)
      (pathHamiltonian (classPart κ v s)) :=
  restricted_supported _ _ v fun l hl i hi => pathWord_none l i (by
    by_contra hc
    push Not at hc
    apply hi
    have := labelHi_le l
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases (by omega : i.val=labelLo l ∨ i.val=labelHi l) with h | h
    · rw [h]
      exact hl.1
    · rw [h,←hv l hl.2]
      exact hl.1)

theorem classPart_insert {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) :
    pathHamiltonian (classPart κ v (insert a s))=
      pathHamiltonian (classPart κ v {a})+pathHamiltonian (classPart κ v s) := by
  unfold classPart
  exact restricted_add v (fun l => by simp only [mem_insert,mem_singleton]; tauto)
    fun l h1 h2 => ha (mem_singleton.mp h1.1 ▸ h2.1)

theorem classPart_empty : classPart κ v ∅=0 := by
  ext l
  exact restricted_zero _ fun h => (notMem_empty _ h.1).elim

theorem classPart_univ :
    classPart κ v (univ.image fun j : Fin (n+2) => κ j.val)=v := by
  ext l
  by_cases h : v l=0
  · rw [classPart,restricted_zero _ (fun h' => h'.2 h),h]
  · have h1 := labelLo_le_hi l
    have h2 := labelHi_lt l
    exact restricted_eq _ ⟨mem_image.mpr ⟨⟨labelLo l,by omega⟩,mem_univ _,rfl⟩,h⟩

/-- A class of diameter at most D has at most 2D+1 sites. -/
theorem class_card (D : ℕ) (hD : ∀ i j : Fin (n+2), κ i.val=κ j.val → i.val ≤ j.val+D) (a : ℕ) :
    (univ.filter fun j : Fin (n+2) => κ j.val ∈ ({a} : Finset ℕ)).card ≤ 2*D+1 := by
  set F := univ.filter fun j : Fin (n+2) => κ j.val ∈ ({a} : Finset ℕ)
  rcases F.eq_empty_or_nonempty with h | ⟨j0,hj0⟩
  · rw [h,card_empty]
    omega
  · have hsub : F.image Fin.val ⊆ Icc (j0.val-D) (j0.val+D) := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have e : κ j.val=κ j0.val := by
        rw [mem_singleton.mp (mem_filter.mp hj).2,mem_singleton.mp (mem_filter.mp hj0).2]
      have h1 := hD j j0 e
      have h2 := hD j0 j e.symm
      rw [mem_Icc]
      omega
    calc F.card=(F.image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Icc (j0.val-D) (j0.val+D)).card := card_le_card hsub
      _ ≤ 2*D+1 := by
          rw [Nat.card_Icc]
          omega

/-- **One class as an exact circuit.** -/
theorem single_class_realizes (D : ℕ) (hD : ∀ i j : Fin (n+2), κ i.val=κ j.val → i.val ≤ j.val+D)
    (hv : ∀ l, v l ≠ 0 → κ (labelLo l)=κ (labelHi l)) (a : ℕ) (t : ℝ) :
    Realizes (packetCost (2*D+3)) (unitaryEvolution (pathHamiltonian (classPart κ v {a})) t) := by
  let e : Finset (Fin (n+2)) := {⟨0,by omega⟩,⟨1,by omega⟩}
  have he : e.card=2 := card_pair (by simp)
  have hF := class_card κ D hD a
  have h2 : 2 ≤ ((univ.filter fun j : Fin (n+2) => κ j.val ∈ ({a} : Finset ℕ)) ∪ e).card :=
    (le_of_eq he.symm).trans (card_le_card subset_union_right)
  have hc : ((univ.filter fun j : Fin (n+2) => κ j.val ∈ ({a} : Finset ℕ)) ∪ e).card ≤ 2*D+3 :=
    (card_union_le _ _).trans (by rw [he]; omega)
  exact realizes_mono (exact_supported_evolution _ h2
    ⟨_,isSelfAdjoint_pathHamiltonian (classPart κ v {a})⟩
    ((classPart_supported κ v hv {a}).mono subset_union_left) t) (packetCost_mono hc)

/-- **A decoupled chain as an exact circuit**: one packet per class. -/
theorem classPart_realizes (D : ℕ) (hD : ∀ i j : Fin (n+2), κ i.val=κ j.val → i.val ≤ j.val+D)
    (hv : ∀ l, v l ≠ 0 → κ (labelLo l)=κ (labelHi l)) (t : ℝ) (s : Finset ℕ) :
    Realizes (s.card*packetCost (2*D+3)) (unitaryEvolution (pathHamiltonian (classPart κ v s)) t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [classPart_empty,pathHamiltonian_zero_shell,card_empty,zero_mul]
    unfold unitaryEvolution
    rw [smul_zero,smul_zero,NormedSpace.exp_zero]
    exact Realizes.one _
  | insert a s ha ih =>
    have hdisj : Disjoint (univ.filter fun j : Fin (n+2) => κ j.val ∈ ({a} : Finset ℕ))
        (univ.filter fun j : Fin (n+2) => κ j.val ∈ s) :=
      disjoint_filter.mpr fun j _ h1 h2 => ha (mem_singleton.mp h1 ▸ h2)
    rw [classPart_insert κ v ha,unitaryEvolution_add_of_isSiteSupported_disjoint hdisj
      (classPart_supported κ v hv _) (classPart_supported κ v hv _),card_insert_of_notMem ha,
      Nat.succ_mul]
    exact realizes_mono ((single_class_realizes κ v D hD hv a t).mul ih) (by omega)

/-- **A decoupled chain as an exact circuit**, counted by the classes of a
monotone class function. -/
theorem decoupled_realizes (hκ : Monotone κ) (D : ℕ)
    (hD : ∀ i j : Fin (n+2), κ i.val=κ j.val → i.val ≤ j.val+D)
    (hv : ∀ l, v l ≠ 0 → κ (labelLo l)=κ (labelHi l)) (t : ℝ) :
    Realizes ((κ (n+1)+1)*packetCost (2*D+3)) (unitaryEvolution (pathHamiltonian v) t) := by
  have h := classPart_realizes κ v D hD hv t (univ.image fun j : Fin (n+2) => κ j.val)
  rw [classPart_univ] at h
  refine realizes_mono h (Nat.mul_le_mul_right _ ?_)
  refine (card_le_card fun x hx => ?_).trans (card_range _).le
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.lt_succ_of_le (hκ (by omega : j.val ≤ n+1)))

end Classes

section Layers

variable (u : PathShell n) {w : ℕ}

theorem bLayer_realizes (hw : 0 < w) (t : ℝ) :
    Realizes (((n+1)/w+2)*packetCost (4*w+3)) (unitaryEvolution (pathHamiltonian (bShell w u)) t) :=
  realizes_mono (decoupled_realizes (fun j => j/w) _ (fun a b h => Nat.div_le_div_right h) (2*w)
    (bClass_diam hw) (bShell_coupled u w) t)
    (Nat.mul_le_mul (by omega) (packetCost_mono (by omega)))

theorem pLayer_realizes (hw : 0 < w) (t : ℝ) :
    Realizes (((n+1)/w+2)*packetCost (4*w+3)) (unitaryEvolution (pathHamiltonian (pShell w u)) t) :=
  realizes_mono (decoupled_realizes (fun j => (j/w+1)/2) _
    (fun a b h => Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_right h) 1)) (2*w)
    (pClass_diam hw) (pShell_coupled u w) t)
    (Nat.mul_le_mul (by show ((n+1)/w+1)/2+1 ≤ (n+1)/w+2; generalize (n+1)/w=q; omega) (packetCost_mono (by omega)))

theorem cLayer_realizes (hw : 0 < w) (t : ℝ) :
    Realizes (((n+1)/w+2)*packetCost (4*w+3)) (unitaryEvolution (pathHamiltonian (cShell w u)) t) :=
  realizes_mono (decoupled_realizes (fun j => j/w/2) _
    (fun a b h => Nat.div_le_div_right (Nat.div_le_div_right h)) (2*w)
    (cClass_diam hw) (cShell_coupled u w) t)
    (Nat.mul_le_mul (by show (n+1)/w/2+1 ≤ (n+1)/w+2; generalize (n+1)/w=q; omega) (packetCost_mono (by omega)))

end Layers

/-- Gates of one step of the three-layer fit with marks every w sites. -/
def stepCost (n w : ℕ) : ℕ := 3*(((n+1)/w+2)*packetCost (4*w+3))

theorem step_realizes (u : PathShell n) {w : ℕ} (hw : 0 < w) (τ : ℝ) :
    Realizes (stepCost n w) (unitaryEvolution (pathHamiltonian (pShell w u)) τ*
      unitaryEvolution (pathHamiltonian (bShell w u)) (-τ)*
        unitaryEvolution (pathHamiltonian (cShell w u)) τ) := by
  have h := ((pLayer_realizes u hw τ).mul (bLayer_realizes u hw (-τ))).mul (cLayer_realizes u hw τ)
  unfold stepCost
  rwa [show 3*(((n+1)/w+2)*packetCost (4*w+3))=((n+1)/w+2)*packetCost (4*w+3)+
    ((n+1)/w+2)*packetCost (4*w+3)+((n+1)/w+2)*packetCost (4*w+3) by ring]

/-- **The sliced three-layer circuit.** For couplings at most M in modulus,
marks every w ≥ 3 sites, t ≥ 0 and r ≥ 1 steps: a circuit of r · stepCost
gates within r · 4K(18M t/r)^w/(w-2)! of U_t. -/
theorem sliced_fit (u : PathShell n) {w : ℕ} (hw : 3 ≤ w) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ l, |u l| ≤ M) {t : ℝ} (ht : 0 ≤ t) {r : ℕ} (hr : 0 < r) :
    HasProjectiveCircuitApproximation (n+2)
      (r*(4*((n:ℝ)+2)*(18*M*(t/r))^w/((w-2).factorial:ℝ))) (r*stepCost n w)
      (unitaryEvolution (pathHamiltonian u) t) := by
  have hτ0 : 0 ≤ t/r := div_nonneg ht r.cast_nonneg
  have htr : t=r*(t/r) := by rw [mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]
  have hu' (v : PathShell n) := unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian v)
  have hVu := mul_mem (mul_mem (hu' (pShell w u) (t/r)) (hu' (bShell w u) (-(t/r))))
    (hu' (cShell w u) (t/r))
  have herr := three_layer_error u hw hM hu hτ0
  have hpow := unitary_pow_norm_sub_pow_le _ _ (hu' u (t/r)) hVu r
  obtain ⟨z,hz,C,hC,hCV⟩ := realizes_pow (step_realizes u (w := w) (by omega) (t/r)) r
  have hU : unitaryEvolution (pathHamiltonian u) t=unitaryEvolution (pathHamiltonian u) (t/r)^r := by
    rw [←unitaryEvolution_nat_mul,←htr]
  have key := hpow.trans (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg r))
  rw [←hU,hCV] at key
  exact ⟨z,hz,C,hC,key⟩

#print axioms sliced_fit
end
end GaloisForLFunctions.HTGeometry.RampCeiling
