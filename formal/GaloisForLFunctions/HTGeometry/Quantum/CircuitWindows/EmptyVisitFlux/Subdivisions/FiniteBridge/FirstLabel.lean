import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.ExactMidpoint
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.HardMidpoints

/-! # First waits to prescribed scalar-entry signs on a frozen Gaussian chain -/

open Filter MeasureTheory Set
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation ReturnSpacing.PhysicalComponents
noncomputable section

/-- Genuine scalar entries after the observation origin bearing a specific
anchored spectral sign at their absolute midpoint. -/
def signedEntriesAfter {K d : ℕ} (H : selfAdjoint (Register K))
    (e : (Fin K → Bool) ≃ Fin (d+1)) (a : ℝ) (x : Fin d → Bool) : Set ℝ :=
  {t | a≤t ∧ Entry (visitSet H 0 (1/10)) t ∧ ∃ z : ℂ, ‖z‖=1 ∧
    ‖unitaryEvolution H.val (t/2)-z • anchoredSpectralBooleanReflection e
      (hermitianEigenbasisUnitary H.2.isHermitian) x‖ ≤ 1/12}

/-- Labels whose first genuine entry after the origin is reached by lag L. -/
def firstLabelsBy {K d : ℕ} (H : selfAdjoint (Register K))
    (e : (Fin K → Bool) ≃ Fin (d+1)) (a L : ℝ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun x => sInf (signedEntriesAfter H e a x) ≤ a+L

/-- Dates more than B apart occupy distinct half-open bins of width B. -/
private theorem count_bins {X : Type*} [Fintype X] (v : X → ℝ) (a L B : ℝ)
    (hB : 0<B) (ha : ∀ x, a≤v x) (hi : Function.Injective v)
    (hg : ∀ x y, v x<v y → B<v y-v x) :
    (Finset.univ.filter fun x => v x≤a+L).card ≤ ⌊L/B⌋₊+1 := by
  classical
  let b (x : X) := ⌊(v x-a)/B⌋₊
  have hlow (x) : (b x:ℝ) ≤ (v x-a)/B := Nat.floor_le (div_nonneg (sub_nonneg.mpr (ha x)) hB.le)
  have hup (x) : (v x-a)/B < (b x:ℝ)+1 := Nat.lt_floor_add_one _
  have hdiff (x y : X) (he : b x=b y) : v y-v x<B := by
    have h := hup y
    rw [←he] at h
    have hl := (le_div_iff₀ hB).mp (hlow x)
    have hu := (div_lt_iff₀ hB).mp h
    linarith only [hl,hu]
  calc
    _ ≤ (Finset.range (⌊L/B⌋₊+1)).card := by
      apply Finset.card_le_card_of_injOn b
      · intro x hx
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
          (div_le_div_of_nonneg_right (by linarith only [(Finset.mem_filter.mp hx).2]) hB.le)))
      · intro x _ y _ he
        apply hi
        rcases lt_trichotomy (v x) (v y) with h|h|h
        · exact False.elim ((hdiff x y he).not_gt (hg x y h))
        · exact h
        · exact False.elim ((hdiff y x he.symm).not_gt (hg y x h))
    _ = _ := Finset.card_range _

/-- Every sign has a least entry after every real origin. At most one sign
per physical separation bin can arrive early. At a horizon 2^j this bounds
the exceptional fraction by 2^(j+1-d), where d is the number of phase gaps. -/
theorem gaussian_first_signed_entry_waits :
    ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let d := 2^K-1
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let G := (2:ℝ)^((2^K:ℕ)^q)
      let B := max 1 ((K:ℝ)^((48:ℝ)⁻¹)/4)
      ∃ e : (Fin K → Bool) ≃ Fin (d+1), ∀ a : ℝ,
        (∀ x, let S := signedEntriesAfter H e a x
          IsLeast S (sInf S) ∧ sInf S ≤ a+1+2*G) ∧
        (∀ L : ℝ, (firstLabelsBy H e a L).card ≤ ⌊L/B⌋₊+1) ∧
        ∀ j : ℕ, j+1≤d → (firstLabelsBy H e a ((2:ℝ)^j)).card*2^(d-(j+1)) ≤ 2^d := by
  obtain ⟨q,hlabels⟩ := gaussian_sign_at_scalar_entry
  refine ⟨q,?_⟩
  filter_upwards [hlabels,eventual_unit_separation,gaussian_physical_entry_gap] with ω hf hu hp
  filter_upwards [hf,(tendsto_add_atTop_nat 1).eventually hu,(tendsto_add_atTop_nat 1).eventually hp]
    with k hf hu hp
  intro K d H G B
  obtain ⟨e,he⟩ := hf
  refine ⟨e,?_⟩
  intro a
  let E := visitSet H 0 (1/10)
  let S := signedEntriesAfter H e a
  let v (x : Fin d → Bool) := sInf (S x)
  have hB : 1≤B := le_max_left ..
  have hsep {s t : ℝ} (hs : Entry E s) (ht : Entry E t) (hlt : s<t) : B<t-s :=
    max_lt ((hu (1/10) ⟨by norm_num,le_rfl⟩).2 s hs.1 t ht hlt)
      (hp (1/10) ⟨by norm_num,le_rfl⟩ s hs.1 t ht.1 hlt ht.2)
  have hmin (x : Fin d → Bool) : IsLeast (S x) (v x) ∧ v x ≤ a+1+2*G := by
    obtain ⟨t,u,ht,hen,_,_,hz⟩ := he a x
    have hmem : t∈S x := ⟨ht.1,hen,hz⟩
    have hne : (S x).Nonempty := ⟨t,hmem⟩
    have hb : BddBelow (S x) := ⟨a,fun _ h => h.1⟩
    obtain ⟨w,hw,hnear⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (v x) zero_lt_one)
    have hleast : IsLeast (S x) w := by
      refine ⟨hw,fun s hs => ?_⟩
      by_contra! hlt
      have hlow : v x ≤ s := csInf_le hb hs
      linarith only [hsep hs.2.1 hw.2.1 hlt,hnear,hlow,hB]
    have hdate : v x = w := hleast.csInf_eq
    exact ⟨hdate.symm ▸ hleast,(csInf_le hb hmem).trans ht.2⟩
  have hentry (x) : Entry E (v x) := (hmin x).1.1.2.1
  have hinj : Function.Injective v := by
    intro x y h
    obtain ⟨z,hz,hx⟩ := (hmin x).1.1.2.2
    obtain ⟨w,hw,hy⟩ := (hmin y).1.1.2.2
    change ‖unitaryEvolution H.val (v x/2)-_‖ ≤ 1/12 at hx
    rw [h] at hx
    exact same_sign_of_common_midpoint e _ _ x y z w hz hw (hx.trans (by norm_num)) (hy.trans (by norm_num))
  have hcount (L : ℝ) : (firstLabelsBy H e a L).card ≤ ⌊L/B⌋₊+1 :=
    count_bins v a L B (zero_lt_one.trans_le hB) (fun x => (hmin x).1.1.1) hinj
      (fun x y => hsep (hentry x) (hentry y))
  refine ⟨hmin,hcount,?_⟩
  intro j hj
  have hpow : (0:ℝ) ≤ 2^j := by positivity
  have hfloor : ⌊(2:ℝ)^j/B⌋₊ ≤ (2:ℕ)^j := by
    calc _ ≤ ⌊(2:ℝ)^j⌋₊ := Nat.floor_mono (div_le_self hpow hB)
         _ = _ := by rw [show (2:ℝ)^j = ((2^j:ℕ):ℝ) by norm_cast,Nat.floor_natCast]
  calc
    _ ≤ ((2:ℕ)^j+1)*2^(d-(j+1)) := Nat.mul_le_mul_right _ ((hcount _).trans (Nat.add_le_add_right hfloor 1))
    _ ≤ 2^(j+1)*2^(d-(j+1)) := Nat.mul_le_mul_right _ (by
      rw [pow_succ]; have := Nat.two_pow_pos j; omega)
    _ = _ := by rw [←pow_add,show j+1+(d-(j+1)) = d by omega]

#print axioms gaussian_first_signed_entry_waits
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
