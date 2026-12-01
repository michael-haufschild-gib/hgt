import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.PrincipalUnitFiltrations
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.FiniteExtensionTopology

/-! A scaled normal basis gives Galois-stable integer lattices whose products enter deeper lattices. -/

noncomputable section

namespace GroundTheory.LocalField

open ValuativeRel Finset

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [Algebra K L]

theorem integer_smul_eq (c : 𝒪[K]) (y : L) : c • y = algebraMap K L (c : K) * y := by
  rw [← Algebra.smul_def]
  rfl

theorem integer_smul_cancel {c : 𝒪[K]} (hc : c ≠ 0) {y z : L} (h : c • y = c • z) : y = z := by
  rw [integer_smul_eq, integer_smul_eq] at h
  refine mul_left_cancel₀ ?_ h
  rw [ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]
  exact fun h0 => hc (Subtype.ext h0)

variable [FiniteDimensional K L]

section Lattice

def normalLattice (π : 𝒪[K]) (θ : L) (s : ℕ) : Submodule 𝒪[K] L :=
  Submodule.span 𝒪[K] (Set.range fun σ : Gal(L/K) => π ^ s • σ θ)

variable (π : 𝒪[K]) (θ : L)

theorem mem_normalLattice_iff {s : ℕ} {x : L} :
    x ∈ normalLattice π θ s ↔ ∃ c : Gal(L/K) → 𝒪[K], π ^ s • ∑ σ, c σ • σ θ = x := by
  rw [normalLattice, Submodule.mem_span_range_iff_exists_fun]
  simp_rw [smul_sum, smul_comm (π ^ s)]

theorem smul_sum_mem_normalLattice (s : ℕ) (c : Gal(L/K) → 𝒪[K]) :
    π ^ s • ∑ σ, c σ • σ θ ∈ normalLattice π θ s :=
  (mem_normalLattice_iff π θ).mpr ⟨c, rfl⟩

theorem coeff_injective (hθ : LinearIndependent K fun σ : Gal(L/K) => σ θ)
    {c d : Gal(L/K) → 𝒪[K]} (h : ∑ σ, c σ • σ θ = ∑ σ, d σ • σ θ) : c = d := by
  have h0 : ∑ σ, ((c σ : K) - d σ) • σ θ = 0 := by
    simp_rw [sub_smul, sum_sub_distrib]
    exact sub_eq_zero.mpr h
  funext σ
  exact Subtype.ext (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hθ _ h0 σ))

theorem smul_sum_mem_normalLattice_add_iff (hπ : π ≠ 0)
    (hθ : LinearIndependent K fun σ : Gal(L/K) => σ θ) (s N : ℕ) (c : Gal(L/K) → 𝒪[K]) :
    π ^ s • ∑ σ, c σ • σ θ ∈ normalLattice π θ (s + N) ↔ ∀ σ, π ^ N ∣ c σ := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := (mem_normalLattice_iff π θ).mp h
    have e : π ^ s • ∑ σ, (π ^ N * d σ) • σ θ = π ^ s • ∑ σ, c σ • σ θ := by
      rw [← hd, pow_add, mul_smul]
      simp_rw [smul_sum, mul_smul]
    have := coeff_injective θ hθ (integer_smul_cancel (pow_ne_zero s hπ) e)
    intro σ
    exact ⟨d σ, (congrFun this σ).symm⟩
  · intro h
    choose d hd using h
    refine (mem_normalLattice_iff π θ).mpr ⟨d, ?_⟩
    rw [pow_add, mul_smul]
    simp_rw [smul_sum, ← mul_smul, hd]

omit [FiniteDimensional K L] in

theorem normalLattice_antitone : Antitone (normalLattice π θ) := by
  refine antitone_nat_of_succ_le fun s => Submodule.span_le.mpr ?_
  rintro _ ⟨σ, rfl⟩
  simp only [SetLike.mem_coe, pow_succ', mul_smul]
  exact Submodule.smul_mem _ π (Submodule.subset_span ⟨σ, rfl⟩)

theorem pow_smul_mem_normalLattice {t u : ℕ} {x : L} (hx : x ∈ normalLattice π θ t) :
    π ^ u • x ∈ normalLattice π θ (t + u) := by
  obtain ⟨c, rfl⟩ := (mem_normalLattice_iff π θ).mp hx
  rw [← mul_smul, ← pow_add, add_comm u t]
  exact smul_sum_mem_normalLattice π θ _ c

theorem algEquiv_smul_sum (τ : Gal(L/K)) (s : ℕ) (c : Gal(L/K) → 𝒪[K]) :
    τ (π ^ s • ∑ σ, c σ • σ θ) = π ^ s • ∑ σ, c (τ⁻¹ * σ) • σ θ := by
  have h : ∀ (a : 𝒪[K]) (y : L), τ (a • y) = a • τ y := fun a y => by
    rw [integer_smul_eq, integer_smul_eq, map_mul, AlgEquiv.commutes]
  rw [h, map_sum]
  congr 1
  simp_rw [h, ← AlgEquiv.mul_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => by simp)

theorem algEquiv_mem_normalLattice (τ : Gal(L/K)) {s : ℕ} {x : L} (hx : x ∈ normalLattice π θ s) :
    τ x ∈ normalLattice π θ s := by
  obtain ⟨c, rfl⟩ := (mem_normalLattice_iff π θ).mp hx
  rw [algEquiv_smul_sum]
  exact smul_sum_mem_normalLattice π θ s _

end Lattice

section Integral

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L]
  [ValuativeExtension K L]

variable (π : 𝒪[K]) (θ : L)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in

theorem mem_integer_of_mem_normalLattice (hθO : ∀ σ : Gal(L/K), σ θ ∈ 𝒪[L]) {s : ℕ} {x : L}
    (hx : x ∈ normalLattice π θ s) : x ∈ 𝒪[L] := by
  obtain ⟨c, rfl⟩ := (mem_normalLattice_iff π θ).mp hx
  rw [integer_smul_eq]
  refine mul_mem ((algebraMap_mem_integer_iff K L _).mpr (π ^ s).2) (sum_mem fun σ _ => ?_)
  rw [integer_smul_eq]
  exact mul_mem ((algebraMap_mem_integer_iff K L _).mpr (c σ).2) (hθO σ)

omit [ValuativeRel L] [ValuativeExtension K L] [FiniteDimensional K L] in

theorem exists_pow_mul_mem_integer_of_lt_one {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {t : F}
    (ht : valuation F t < 1) (a : F) : ∃ n, ∀ m ≥ n, t ^ m * a ∈ 𝒪[F] := by
  have ht1 : t ∈ 𝒪[F] := (Valuation.mem_integer_iff _ _).mpr ht.le
  have key : ∃ n, t ^ n * a ∈ 𝒪[F] := by
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    have hva : valuation F a ≠ 0 := by simpa using ha
    obtain ⟨n, hn⟩ := exists_pow_lt₀ ht (Units.mk0 (valuation F a)⁻¹ (inv_ne_zero hva))
    refine ⟨n, (Valuation.mem_integer_iff _ _).mpr (le_of_lt ?_)⟩
    calc valuation F (t ^ n * a) = valuation F t ^ n * valuation F a := by simp
      _ < (valuation F a)⁻¹ * valuation F a :=
          mul_lt_mul_of_pos_right (by simpa using hn) (zero_lt_iff.mpr hva)
      _ = 1 := inv_mul_cancel₀ hva
  obtain ⟨n, hn⟩ := key
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, mul_comm (t ^ n), mul_assoc]
  exact mul_mem (pow_mem ht1 d) hn

omit [ValuativeRel L] [ValuativeExtension K L] [FiniteDimensional K L] in

theorem exists_pow_mul_mem_integer (hπ : Irreducible π) (a : K) :
    ∃ n, ∀ m ≥ n, (π : K) ^ m * a ∈ 𝒪[K] :=
  exists_pow_mul_mem_integer_of_lt_one
    (valuation_lt_one_of_mem_maximalIdeal ((IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit)) a

variable [IsGalois K L]

omit [ValuativeRel L] [ValuativeExtension K L] in

theorem exists_pow_smul_mem_normalLattice (hπ : Irreducible π)
    (hθ : LinearIndependent K fun σ : Gal(L/K) => σ θ) (y : L) :
    ∃ n, ∀ m ≥ n, π ^ m • y ∈ normalLattice π θ 0 := by
  let b : Module.Basis Gal(L/K) K L := basisOfLinearIndependentOfCardEqFinrank hθ
    (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K L))
  have hb : ∀ σ, b σ = σ θ := fun σ => by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  choose n hn using fun σ => exists_pow_mul_mem_integer π hπ (b.repr y σ)
  refine ⟨univ.sup n, fun m hm => (mem_normalLattice_iff π θ).mpr
    ⟨fun σ => ⟨_, hn σ m ((le_sup (mem_univ σ)).trans hm)⟩, ?_⟩⟩
  conv_rhs => rw [← b.sum_repr y]
  rw [pow_zero, one_smul, smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [hb, integer_smul_eq, integer_smul_eq, Algebra.smul_def, ← mul_assoc, ← map_mul]
  simp

omit [ValuativeRel L] [ValuativeExtension K L] in

theorem exists_pow_smul_mul_mem_normalLattice (hπ : Irreducible π)
    (hθ : LinearIndependent K fun σ : Gal(L/K) => σ θ) :
    ∃ r, ∀ σ τ : Gal(L/K), π ^ r • (σ θ * τ θ) ∈ normalLattice π θ 0 := by
  choose n hn using fun p : Gal(L/K) × Gal(L/K) =>
    exists_pow_smul_mem_normalLattice π θ hπ hθ (p.1 θ * p.2 θ)
  exact ⟨univ.sup n, fun σ τ => hn (σ, τ) _ (le_sup (mem_univ (σ, τ)))⟩

end Integral

section Product

variable (π : 𝒪[K]) (θ : L)

theorem mul_mem_normalLattice {r : ℕ}
    (hr : ∀ σ τ : Gal(L/K), π ^ r • (σ θ * τ θ) ∈ normalLattice π θ 0) {a b : ℕ} {x y : L}
    (hx : x ∈ normalLattice π θ (a + r)) (hy : y ∈ normalLattice π θ b) :
    x * y ∈ normalLattice π θ (a + b) := by
  obtain ⟨c, rfl⟩ := (mem_normalLattice_iff π θ).mp hx
  obtain ⟨d, rfl⟩ := (mem_normalLattice_iff π θ).mp hy
  have h0 : π ^ r • ∑ σ, ∑ τ, (c σ * d τ) • (σ θ * τ θ) ∈ normalLattice π θ 0 := by
    rw [smul_sum]
    refine Submodule.sum_mem _ fun σ _ => ?_
    rw [smul_sum]
    refine Submodule.sum_mem _ fun τ _ => ?_
    rw [smul_comm]
    exact Submodule.smul_mem _ _ (hr σ τ)
  have e : (π ^ (a + r) • ∑ σ, c σ • σ θ) * (π ^ b • ∑ τ, d τ • τ θ) =
      π ^ (a + b) • (π ^ r • ∑ σ, ∑ τ, (c σ * d τ) • (σ θ * τ θ)) := by
    rw [smul_smul, ← pow_add, smul_mul_smul_comm, ← pow_add, Finset.sum_mul_sum,
      add_right_comm]
    simp_rw [smul_mul_smul_comm]
  rw [e]
  simpa using pow_smul_mem_normalLattice π θ (u := a + b) h0

theorem mul_mem_normalLattice_succ {r : ℕ}
    (hr : ∀ σ τ : Gal(L/K), π ^ r • (σ θ * τ θ) ∈ normalLattice π θ 0) {s t : ℕ} (hs : r < s)
    {x y : L} (hx : x ∈ normalLattice π θ s) (hy : y ∈ normalLattice π θ t) :
    x * y ∈ normalLattice π θ (t + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hs
  have h := mul_mem_normalLattice π θ hr (a := d + 1) (b := t)
    (by rwa [show d + 1 + r = r + d + 1 by omega]) hy
  exact normalLattice_antitone π θ (show t + 1 ≤ d + 1 + t by omega) h

end Product

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.mul_mem_normalLattice_succ
