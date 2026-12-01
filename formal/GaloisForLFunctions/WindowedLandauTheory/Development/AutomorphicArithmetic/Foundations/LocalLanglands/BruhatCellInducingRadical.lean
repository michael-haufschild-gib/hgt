import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BruhatCellLeviSplit

/-! The inducing fibre projects onto the unipotent radical inside
the inducing Levi. This identifies the coefficient coinvariants of
a Bruhat cell with the corresponding inducing Jacquet coinvariants. -/

noncomputable section

open Matrix Representation

namespace GlobalTheory.GLp

variable {K : Type} [Field K] {n : ℕ}

theorem conj_blockPermMatrix_apply (w : Equiv.Perm (Fin n))
    (g : GL (Fin n) K) (i j : Fin n) :
    (blockPermMatrix K w * g * (blockPermMatrix K w)⁻¹).val i j = g.val (w⁻¹ i) (w⁻¹ j) := by
  rw [← map_inv, Units.val_mul, Units.val_mul, mul_blockPermMatrix_apply, blockPermMatrix_mul_apply]

theorem conj_blockPermMatrix_mem_radical_iff (w : Equiv.Perm (Fin n))
    (b : Fin n → ℕ) (g : GL (Fin n) K) :
    blockPermMatrix K w * g * (blockPermMatrix K w)⁻¹ ∈ blockUnipotentRadical K b ↔
      g ∈ blockUnipotentRadical K (b ∘ w) := by
  simp only [mem_blockUnipotentRadical, Matrix.sub_apply, sub_eq_zero, conj_blockPermMatrix_apply]
  constructor
  · intro h i j hij
    simpa [Matrix.one_apply] using h (w i) (w j) hij
  · intro h i j hij
    have he : (b ∘ w) (w⁻¹ j) ≤ (b ∘ w) (w⁻¹ i) := by
      simpa using hij
    simpa only [Matrix.one_apply, Equiv.apply_eq_iff_eq] using h (w⁻¹ i) (w⁻¹ j) he

variable {p : ℕ} {dβ : Fin p → ℕ} (eβ : (Σ i : Fin p, Fin (dβ i)) ≃ Fin n)

local notation "β" => parabolicLabel dβ eβ
local notation "P" => blockParabolic K β

private theorem blockDiagonalPart_mem_radical (b : Fin n → ℕ)
    (g : P) (hg : g.val ∈ blockUnipotentRadical K b) :
    (blockDiagonalPart eβ g).val ∈ blockUnipotentRadical K b := by
  apply mem_blockUnipotentRadical.mpr
  intro i j hij
  change (blockDiagonalPart eβ g).val.val i j - (1 : Matrix (Fin n) (Fin n) K) i j = 0
  rw [blockDiagonalPart_apply]
  by_cases he : β i = β j
  · rw [if_pos he]
    exact mem_blockUnipotentRadical.mp hg i j hij
  · rw [if_neg he, Matrix.one_apply_ne (fun e => he (congrArg β e)), sub_zero]

theorem blockDiagonalPart_eq_of_mem_range (g : P)
    (hg : g.val ∈ (blockDiagonalGL eβ).range) :
    (blockDiagonalPart eβ g).val = g.val := by
  apply Units.ext
  ext i j
  rw [blockDiagonalPart_apply]
  by_cases h : β i = β j
  · rw [if_pos h]
  · rw [if_neg h, (mem_blockDiagonalGL_range_iff eβ g.val).1 hg i j h]

variable {m : ℕ} {dγ : Fin m → ℕ} (eγ : (Σ j : Fin m, Fin (dγ j)) ≃ Fin n)
    (w : Equiv.Perm (Fin n))

local notation "γ" => parabolicLabel dγ eγ
local notation "Q" => blockParabolic K γ
local notation "N" => MonoidHom.ker (coordinateLeviOver (k := K) dγ eγ)
local notation "A" => cellIntersection P Q (blockPermMatrix K w)
local notation "U" => cellIntersection A N 1

def bruhatFibreToLeftParabolic : U →* P :=
  (cellIntersectionToLeft P Q (blockPermMatrix K w)).comp (cellIntersectionToLeft A N 1)

def bruhatFibreLeftLevi : U →* GL (Fin n) K :=
  (blockDiagonalGL eβ).comp ((coordinateLeviOver dβ eβ).comp
    (bruhatFibreToLeftParabolic eβ eγ w))

variable [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]

theorem bruhatFibreLeftLevi_range :
    (bruhatFibreLeftLevi (K := K) eβ eγ w).range =
      (blockDiagonalGL eβ).range ⊓ blockUnipotentRadical K (γ ∘ ⇑(w⁻¹)) := by
  let d := blockPermMatrix K w
  have hlabel : (γ ∘ ⇑(w⁻¹)) ∘ ⇑w = γ := by
    funext i
    simp
  ext g
  constructor
  · rintro ⟨u, rfl⟩
    let z := cellIntersectionToLeft A N 1 u
    let t := cellIntersectionToLeft P Q (blockPermMatrix K w) z
    have ht : t.val ∈ blockUnipotentRadical K (γ ∘ ⇑(w⁻¹)) := by
      have hu : u.val.val.val ∈ blockUnipotentRadical K γ :=
        (mem_coordinateLeviOver_ker_iff eγ _).1 u.val.2
      change d * ((1 : Q) * u.val.val * (1 : Q)⁻¹).val * d⁻¹ ∈
        blockUnipotentRadical K (γ ∘ ⇑(w⁻¹))
      simp only [inv_one, one_mul, mul_one]
      rw [conj_blockPermMatrix_mem_radical_iff, hlabel]
      exact hu
    exact ⟨⟨coordinateLeviOver dβ eβ t, rfl⟩, blockDiagonalPart_mem_radical eβ _ t ht⟩
  · rintro ⟨hgD, hgU⟩
    let v := d⁻¹ * g * d
    have he : d * v * d⁻¹ = g := by dsimp [v]; group
    have hv : v ∈ blockUnipotentRadical K γ := by
      rw [← hlabel, ← conj_blockPermMatrix_mem_radical_iff w, he]
      exact hgU
    let q : Q := ⟨v, fun {i j} hij => by
      have h := mem_blockUnipotentRadical.mp hv i j hij.le
      rw [Matrix.sub_apply, Matrix.one_apply_ne (fun eq => hij.ne (congrArg γ eq).symm), sub_zero] at h
      exact h⟩
    have hq : q ∈ N := (mem_coordinateLeviOver_ker_iff eγ q).2 hv
    have hgP : g ∈ P := by
      obtain ⟨x, rfl⟩ := hgD
      exact (blockDiagonalParabolicOver eβ x).2
    have hqA : q ∈ A := by
      change d * v * d⁻¹ ∈ P
      rwa [he]
    let u₀ : N := ⟨q, hq⟩
    have hu : u₀ ∈ U := by
      change (1 : Q) * q * (1 : Q)⁻¹ ∈ A
      simpa only [inv_one, one_mul, mul_one] using hqA
    refine ⟨⟨u₀, hu⟩, ?_⟩
    let t := cellIntersectionToLeft P Q (blockPermMatrix K w)
      (cellIntersectionToLeft A N 1 ⟨u₀, hu⟩)
    have ht : t.val = g := by
      change d * ((1 : Q) * q * (1 : Q)⁻¹).val * d⁻¹ = g
      simpa only [inv_one, one_mul, mul_one] using he
    change (blockDiagonalPart eβ t).val = g
    exact (blockDiagonalPart_eq_of_mem_range eβ t (ht.symm ▸ hgD)).trans ht

def bruhatInducingRadical : Subgroup (∀ j : Fin p, GL (Fin (dβ j)) K) :=
  (blockUnipotentRadical K (γ ∘ ⇑(w⁻¹))).comap (blockDiagonalGL eβ)

def bruhatFibreToInducingRadical : U →* bruhatInducingRadical (K := K) eβ eγ w :=
  ((coordinateLeviOver (k := K) dβ eβ).comp
    (bruhatFibreToLeftParabolic (K := K) eβ eγ w)).codRestrict _
    (fun u => by
      have hu : bruhatFibreLeftLevi (K := K) eβ eγ w u ∈
          (bruhatFibreLeftLevi (K := K) eβ eγ w).range := ⟨u, rfl⟩
      rw [bruhatFibreLeftLevi_range] at hu
      exact hu.2)

theorem bruhatFibreToInducingRadical_surjective :
    Function.Surjective (bruhatFibreToInducingRadical (K := K) eβ eγ w) := by
  intro x
  have hx : blockDiagonalGL eβ x.val ∈ (bruhatFibreLeftLevi (K := K) eβ eγ w).range := by
    rw [bruhatFibreLeftLevi_range]
    exact ⟨⟨x.val, rfl⟩, x.property⟩
  obtain ⟨u, hu⟩ := hx
  refine ⟨u, Subtype.ext ?_⟩
  let y := coordinateLeviOver dβ eβ (bruhatFibreToLeftParabolic (K := K) eβ eγ w u)
  have he : blockDiagonalParabolicOver eβ y = blockDiagonalParabolicOver eβ x.val :=
    Subtype.ext hu
  have h := congrArg (coordinateLeviOver dβ eβ) he
  exact ((coordinateLeviOver_leftInverse eβ y).symm.trans h).trans
    (coordinateLeviOver_leftInverse eβ x.val)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.bruhatFibreLeftLevi_range

#print axioms GlobalTheory.GLp.bruhatFibreToInducingRadical_surjective
