import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneSegmentLayers
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneMonodromyMultiplicity
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilScalarTwistIrreducible

/-! The intertwiner multiplicities at consecutive monodromy
layers recover the number of segments of each length and
endpoint. Untwisting the endpoint recovers the initial class. -/

noncomputable section

open NumberField IsDedekindDomain Module Representation
open scoped Classical
open WindowedLandauTheory.ConjugateSelfDual

namespace GlobalTheory.WeilDeligne

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

private theorem lpTw_injective (s : ℝ) : Function.Injective (fun x : WD h => x.lpTw s) := by
  intro x y he
  have h' := congrArg (fun z : WD h => z.lpTw (-s)) he
  simpa only [WD.lpTw_add, add_neg_cancel, WD.lpTw_zero] using h'

private theorem last_specialEigenvalue (n : ℕ) :
    specialEigenvalue w (n + 1) (Fin.last n) = qPow w ((n : ℝ) / 2) := by
  unfold specialEigenvalue
  congr 1
  simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
  ring

private theorem mk_eq_iff_weil_equiv_of_irreducible {U V : Type}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (a : WDRep h U) (b : WDRep h V) (ha : a.ρ.IsIrreducible) (hb : b.ρ.IsIrreducible) :
    WD.mk a = WD.mk b ↔ Nonempty (a.ρ.Equiv b.ρ) := by
  rw [WD.mk_eq_mk]
  constructor
  · rintro ⟨e, hρ, -⟩
    exact ⟨Representation.Equiv.mk e fun σ => LinearMap.ext (hρ σ)⟩
  · rintro ⟨e⟩
    refine ⟨e.toLinearEquiv, IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap, fun v => ?_⟩
    rw [a.monodromy_eq_zero_of_irreducible ha, b.monodromy_eq_zero_of_irreducible hb,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

private theorem monodromyMultiplicity_special {U : Type}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] (τ : WDRep h U)
    (hτ : τ.ρ.IsIrreducible) (x : WD h) (hx : x.Irreducible) (n k : ℕ) :
    (x.lpTensor (WD.lpSp (n + 1))).monodromyMultiplicity τ.ρ k =
      if k ≤ n ∧ WD.mk τ = x.lpTw ((n : ℝ) / 2) then 1 else 0 := by
  classical
  letI := hτ
  obtain ⟨m, a, rfl, ha⟩ := hx
  letI := ha
  have hN := a.monodromy_eq_zero_of_irreducible ha
  rw [WD.lpSp, WD.lpTensor_mk, WD.monodromyMultiplicity_mk]
  let L := (a.tensor (WDRep.sp h (n + 1))).monodromyLayer k
  change finrank ℂ (τ.ρ.IntertwiningMap L.toRepresentation) = _
  by_cases hk : k ≤ n
  · obtain ⟨e⟩ := a.monodromyLayer_special_equiv hN hk
    rw [last_specialEigenvalue] at e
    let ξ := unrChar h (qPow w ((n : ℝ) / 2))
    let hξ := isSmooth_unrChar h (qPow w ((n : ℝ) / 2))
    letI : (a.twist ξ hξ).ρ.IsIrreducible := a.irreducible_twist ξ hξ
    have hEq := mk_eq_iff_weil_equiv_of_irreducible τ (a.twist ξ hξ) hτ inferInstance
    have e' : L.toRepresentation.Equiv (a.twist ξ hξ).ρ := e
    have he : finrank ℂ (τ.ρ.IntertwiningMap L.toRepresentation) =
        finrank ℂ (τ.ρ.IntertwiningMap (a.twist ξ hξ).ρ) :=
      @Representation.finrank_intertwiningMap_equiv_target (Weil h) U L.toSubmodule
        (Fin m → ℂ) _ _ _ _ _ _ _ τ.ρ L.toRepresentation (a.twist ξ hξ).ρ e'
    rw [he, finrank_intertwiningMap_irreducible τ.ρ]
    simp only [hk, true_and, WD.lpTw, WD.lpTwist_mk]
    exact if_congr hEq.symm rfl rfl
  · letI : Subsingleton L.toSubmodule := a.subsingleton_monodromyLayer_special hN (lt_of_not_ge hk)
    rw [if_neg (fun hn => hk hn.1)]
    exact @Representation.finrank_intertwiningMap_of_subsingleton (Weil h) U L.toSubmodule
      _ _ _ _ _ τ.ρ L.toRepresentation inferInstance

private def specialSum (l : List (WD h × ℕ)) : WD h :=
  WD.sumList (l.map fun p => p.1.lpTensor (WD.lpSp (p.2 + 1)))

private theorem monodromyMultiplicity_sub_succ {U : Type}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] (τ : WDRep h U)
    (hτ : τ.ρ.IsIrreducible) (q : WD h × ℕ) (hEnd : WD.mk τ = q.1.lpTw ((q.2 : ℝ) / 2))
    (l : List (WD h × ℕ)) (hl : ∀ p ∈ l, p.1.Irreducible) [DecidableEq (WD h × ℕ)] :
    (specialSum l).monodromyMultiplicity τ.ρ q.2 =
      (specialSum l).monodromyMultiplicity τ.ρ (q.2 + 1) + l.count q := by
  classical
  induction l with
  | nil => simp [specialSum, WD.sumList, WD.monodromyMultiplicity_zero]
  | cons p l ih =>
    have hp := hl p (List.mem_cons_self)
    specialize ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    change ((p.1.lpTensor (WD.lpSp (p.2 + 1))).lpSum (specialSum l)).monodromyMultiplicity τ.ρ q.2 =
      ((p.1.lpTensor (WD.lpSp (p.2 + 1))).lpSum (specialSum l)).monodromyMultiplicity τ.ρ (q.2 + 1) + _
    simp only [WD.monodromyMultiplicity_sum, monodromyMultiplicity_special τ hτ _ hp, ih, hEnd]
    by_cases hlt : p.2 < q.2
    · have hne : p ≠ q := fun he => hlt.ne (congrArg Prod.snd he)
      rw [List.count_cons_of_ne hne]
      simp [show ¬q.2 ≤ p.2 by omega, show ¬q.2 + 1 ≤ p.2 by omega]
    · by_cases hlt' : q.2 < p.2
      · have hne : p ≠ q := fun he => hlt'.ne (congrArg Prod.snd he.symm)
        rw [List.count_cons_of_ne hne]
        simp only [show q.2 ≤ p.2 by omega, show q.2 + 1 ≤ p.2 by omega, true_and]
        omega
      · have hlen : p.2 = q.2 := by omega
        have hEq : q.1.lpTw ((q.2 : ℝ) / 2) = p.1.lpTw ((p.2 : ℝ) / 2) ↔ p = q := by
          rw [hlen]
          exact ⟨fun e => Prod.ext ((lpTw_injective _ e).symm) hlen, fun e =>
            (congrArg (fun y : WD h × ℕ => y.1.lpTw ((q.2 : ℝ) / 2)) e).symm⟩
        simp only [show q.2 ≤ p.2 by omega, true_and, hEq,
          show ¬q.2 + 1 ≤ p.2 by omega, false_and, if_false, zero_add]
        by_cases hqp : p = q
        · subst p
          rw [List.count_cons_self, if_pos rfl]
          omega
        · rw [List.count_cons_of_ne hqp, if_neg hqp, zero_add]

theorem perm_of_special_tensor_sum_eq (l l' : List (WD h × ℕ))
    (hl : ∀ p ∈ l, p.1.Irreducible) (hl' : ∀ p ∈ l', p.1.Irreducible)
    (he : specialSum l = specialSum l') : l.Perm l' := by
  classical
  apply List.perm_iff_count.mpr
  intro q
  by_cases hm : q ∈ l ∨ q ∈ l'
  · have hq : q.1.Irreducible := hm.elim (hl q) (hl' q)
    have hu : (q.1.lpTw ((q.2 : ℝ) / 2)).Irreducible := hq.twist _ _
    obtain ⟨n, τ, hτ, hi⟩ := hu
    have he₁ := monodromyMultiplicity_sub_succ τ hi q hτ l hl
    have he₂ := monodromyMultiplicity_sub_succ τ hi q hτ l' hl'
    rw [he] at he₁
    omega
  · simp only [not_or] at hm
    rw [List.count_eq_zero_of_not_mem hm.1, List.count_eq_zero_of_not_mem hm.2]

end GlobalTheory.WeilDeligne

#print axioms GlobalTheory.WeilDeligne.perm_of_special_tensor_sum_eq
