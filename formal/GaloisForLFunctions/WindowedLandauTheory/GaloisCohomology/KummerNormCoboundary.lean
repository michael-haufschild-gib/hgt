import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.CyclicCharacterFixedField
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.KummerNormPrimitive
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.LinearCombination

/-! A norm from the cyclic character's fixed field makes the Kummer cup product a continuous coboundary. -/

noncomputable section

open IntermediateField

namespace GlobalTheory.CompanionTheory.KummerNorm

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsGalois K Ω]

omit [IsGalois K Ω] in
private theorem locallyConstant_unitOrbit (b : Ωˣ) :
    IsLocallyConstant (fun g : Gal(Ω/K) => g • b) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro g
  have ho := stabilizer_isOpen_of_isIntegral (K := K) (b : Ω)
  have h := ho.preimage (continuous_const_mul g⁻¹)
  have hg : g ∈ (fun s : Gal(Ω/K) => g⁻¹ * s) ⁻¹'
      (MulAction.stabilizer Gal(Ω/K) (b : Ω) : Set Gal(Ω/K)) := by simp
  filter_upwards [h.mem_nhds hg] with s hs
  apply Units.ext
  change s (b : Ω) = g (b : Ω)
  change (g⁻¹ * s) • (b : Ω) = (b : Ω) at hs
  rw [mul_smul, inv_smul_eq_iff] at hs
  exact hs

omit [IsAlgClosure K Ω] in
private theorem normPrefix_val_mem {N : ℕ} [NeZero N]
    (ψ : Gal(Ω/K) →* Multiplicative (ZMod N)) (σ : Gal(Ω/K))
    (v : (fixedField ψ.ker)ˣ) (i : ℕ) :
    ((normPrefix σ (Units.map (algebraMap (fixedField ψ.ker) Ω : fixedField ψ.ker →* Ω) v) i : Ωˣ) : Ω)
      ∈ fixedField ψ.ker := by
  change Units.coeHom Ω (normPrefix σ _ i) ∈ fixedField ψ.ker
  rw [normPrefix, map_prod]
  exact prod_mem fun j _ => action_pow_charField ψ (σ ^ j) (v : fixedField ψ.ker)

private theorem pow_val_add {N : ℕ} [NeZero N] {ζ : Ω} (hζ : ζ ^ N = 1) (a b : ZMod N) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add]

private theorem pow_val_mul {N : ℕ} [NeZero N] {ζ : Ω} (hζ : ζ ^ N = 1) (a b : ZMod N) :
    ζ ^ (a * b).val = (ζ ^ a.val) ^ b.val := by
  have hab : a * b = ((a.val * b.val : ℕ) : ZMod N) := by
    simp [Nat.cast_mul]
  rw [← pow_mul, hab, ZMod.val_natCast, ← pow_eq_pow_mod _ hζ]

/-- Cyclic norms give an explicit locally constant coboundary in cyclotomic coordinates. -/
theorem kummerCup_eq_coboundary_of_surjective {N : ℕ} [NeZero N] {ζ T : Ω}
    (hζ : IsPrimitiveRoot ζ N) (c₀ : Gal(Ω/K) → ZMod N)
    (hc₀ : ∀ g, g ζ = ζ ^ (c₀ g).val) (ψ : Gal(Ω/K) →* Multiplicative (ZMod N))
    (hopen : IsOpen (ψ.ker : Set Gal(Ω/K))) (hψ : Function.Surjective ψ)
    (hχ : IsLocallyConstant (fun g => Multiplicative.toAdd (ψ g)))
    (U : Kˣ) (v : (fixedField ψ.ker)ˣ) (hv : Algebra.norm K (v : fixedField ψ.ker) = (U : K))
    (κ : Gal(Ω/K) → ZMod N) (hT : T ^ N = algebraMap K Ω (U : K))
    (hκ : ∀ g, g T = ζ ^ (κ g).val * T) :
    ∃ c : Gal(Ω/K) → ZMod N, IsLocallyConstant c ∧ ∀ g h,
      c₀ g * c h - c (g * h) + c g = κ g * Multiplicative.toAdd (ψ h) := by
  classical
  let χ : Gal(Ω/K) → ZMod N := fun g => Multiplicative.toAdd (ψ g)
  obtain ⟨σ, hσ⟩ := hψ (Multiplicative.ofAdd 1)
  let x : Ωˣ := Units.map (algebraMap (fixedField ψ.ker) Ω : fixedField ψ.ker →* Ω) v
  have hT0 : T ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne N)] at hT
    exact (map_ne_zero _).2 U.ne_zero hT.symm
  let t : Ωˣ := Units.mk0 T hT0
  have ht : t ^ N = normPrefix σ x N := by
    apply Units.ext
    change T ^ N = ((normPrefix σ x N : Ωˣ) : Ω)
    rw [normPrefix_eq_norm ψ hopen hσ hψ v, hv, hT]
  have htu (g : Gal(Ω/K)) : g • t ^ N = t ^ N := by
    apply Units.ext
    change g (T ^ N) = T ^ N
    rw [hT, AlgEquiv.commutes]
  have hσN : (σ ^ N) • x = x := by
    apply Units.ext
    have hm : σ ^ N ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, char_pow_apply ψ hσ, ZMod.natCast_self]
      rfl
    exact (mem_fixedField_iff _ _).mp (v : fixedField ψ.ker).2 _ hm
  have hx (g : Gal(Ω/K)) (i : ℕ) : g • ((σ ^ i) • x) = (σ ^ (χ g).val) • ((σ ^ i) • x) := by
    apply Units.ext
    exact charField_smul_agrees ψ hopen hψ hσ g ⟨_, action_pow_charField ψ (σ ^ i) (v : fixedField ψ.ker)⟩
  let b : Ωˣ := ∏ i ∈ Finset.range N, normPrefix σ x i
  have hbm : (b : Ω) ∈ fixedField ψ.ker := by
    change Units.coeHom Ω (∏ i ∈ Finset.range N, normPrefix σ x i) ∈ fixedField ψ.ker
    rw [map_prod]
    exact prod_mem fun j _ => normPrefix_val_mem ψ σ v j
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨B₀, hB₀⟩ := IsAlgClosed.exists_pow_nat_eq (b : Ω) (NeZero.pos N)
  have hBne : B₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne N)] at hB₀
    exact b.ne_zero hB₀.symm
  let B : Ωˣ := Units.mk0 B₀ hBne
  have hB : B ^ N = b := Units.ext hB₀
  have hactB (g : Gal(Ω/K)) : g • B ^ N = (σ ^ (χ g).val) • B ^ N := by
    rw [hB]
    apply Units.ext
    exact charField_smul_agrees ψ hopen hψ hσ g ⟨b, hbm⟩
  obtain ⟨hn, hd⟩ := normPrimitive_properties σ x t B χ
    (fun g h => by simp only [χ, map_mul, toAdd_mul]) ht htu hσN hx hB hactB
  let μ := normPrimitive σ x t B χ
  have ex (g : Gal(Ω/K)) : ∃ c : ZMod N, (μ g : Ω) = ζ ^ c.val := by
    obtain ⟨i, hi, he⟩ := hζ.eq_pow_of_pow_eq_one (show (μ g : Ω) ^ N = 1 from
      congrArg Units.val (hn g))
    exact ⟨i, by rw [ZMod.val_natCast_of_lt hi, he]⟩
  choose c hc using ex
  have hinj (a b : ZMod N) (e : ζ ^ a.val = ζ ^ b.val) : a = b :=
    ZMod.val_injective N (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e)
  refine ⟨c, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).2
    intro g
    have hχg := (IsLocallyConstant.iff_eventually_eq _).1 hχ g
    have hBg := (IsLocallyConstant.iff_eventually_eq _).1 (locallyConstant_unitOrbit (K := K) B) g
    filter_upwards [hχg, hBg] with s hs hBs
    apply hinj
    rw [← hc, ← hc]
    exact congrArg Units.val (by simp only [μ, normPrimitive, χ, hs, hBs])
  · intro g h
    have e := congrArg Units.val ((div_eq_iff_eq_mul).mp (hd g h))
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val] at e
    change g (μ h : Ω) * (μ g : Ω) = (g T / T) ^ (χ h).val * (μ (g * h) : Ω) at e
    rw [hc, hc, hc, map_pow, hc₀, hκ g, mul_div_cancel_right₀ _ hT0] at e
    have e' : c₀ g * c h + c g = κ g * χ h + c (g * h) := by
      apply hinj
      rw [pow_val_add hζ.pow_eq_one, pow_val_add hζ.pow_eq_one,
        pow_val_mul hζ.pow_eq_one, pow_val_mul hζ.pow_eq_one]
      exact e
    change c₀ g * c h - c (g * h) + c g = κ g * χ h
    linear_combination e'

end GlobalTheory.CompanionTheory.KummerNorm

end

#print axioms GlobalTheory.CompanionTheory.KummerNorm.kummerCup_eq_coboundary_of_surjective
