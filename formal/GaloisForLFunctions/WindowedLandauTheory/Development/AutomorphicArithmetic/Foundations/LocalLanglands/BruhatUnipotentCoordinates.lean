import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockParabolicLevi
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockUnipotentRadicals

/-! The intersection of a block parabolic with a unipotent radical
has independent coordinates at the entries allowed by both block orders. -/

noncomputable section

open Matrix

namespace GlobalTheory.GLp

variable {F : Type} [Field F] {n : ℕ}

section Pattern

variable (γ : Fin n → ℕ) (T : Fin n → Fin n → Prop) [DecidableRel T]

abbrev PatIdx : Type := {p : Fin n × Fin n // T p.1 p.2}


variable (F) in
def patMat (X : PatIdx T → F) : Matrix (Fin n) (Fin n) F :=
  fun i j => if h : T i j then X ⟨(i, j), h⟩ else 0

theorem patMat_apply_of_not {X : PatIdx T → F} {i j : Fin n} (h : ¬ T i j) :
    patMat F T X i j = 0 := by
  simp [patMat, h]

theorem patMat_apply_of_mem {X : PatIdx T → F} {i j : Fin n} (h : T i j) :
    patMat F T X i j = X ⟨(i, j), h⟩ := by
  simp [patMat, h]

variable {γ T}
variable (hT : ∀ i j, T i j → γ i < γ j)
include hT

theorem ne_of_pat {i j : Fin n} (h : T i j) : i ≠ j := fun e => by
  subst e
  exact lt_irrefl _ (hT i i h)

theorem blockTriangular_one_add_patMat (X : PatIdx T → F) :
    (1 + patMat F T X).BlockTriangular γ := by
  intro i j hij
  have hij' : ¬ T i j := fun h => lt_asymm hij (hT i j h)
  rw [Matrix.add_apply, patMat_apply_of_not T hij', add_zero, one_apply_ne]
  rintro rfl
  exact lt_irrefl _ hij

theorem det_one_add_patMat (X : PatIdx T → F) : (1 + patMat F T X).det = 1 := by
  classical
  rw [(blockTriangular_one_add_patMat hT X).det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : (1 + patMat F T X).toSquareBlock γ a = 1 := by
    ext i j
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.add_apply, one_apply]
    have hij : ¬ T i j := fun h => by
      have := hT _ _ h
      rw [i.2, j.2] at this
      exact lt_irrefl _ this
    rw [patMat_apply_of_not T hij, add_zero]
    simp [Subtype.ext_iff]
  rw [this, det_one]


variable (F) in
def patUnip (X : PatIdx T → F) : GL (Fin n) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + patMat F T X)
    (by rw [det_one_add_patMat hT]; exact one_ne_zero)

theorem coe_patUnip (X : PatIdx T → F) :
    ((patUnip F hT X : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = 1 + patMat F T X := rfl

omit hT in
variable (T) in

def patCoord (g : GL (Fin n) F) : PatIdx T → F := fun p => (g : Matrix (Fin n) (Fin n) F) p.1.1 p.1.2

theorem patCoord_patUnip (X : PatIdx T → F) : patCoord T (patUnip F hT X) = X := by
  funext p
  show (1 + patMat F T X) p.1.1 p.1.2 = X p
  rw [Matrix.add_apply, one_apply_ne (ne_of_pat hT p.2), patMat_apply_of_mem T p.2, zero_add]

abbrev IsPatternGroup (U : Subgroup (GL (Fin n) F)) : Prop :=
  ∀ g : GL (Fin n) F, g ∈ U ↔ ∀ i j, ¬ T i j → (g : Matrix (Fin n) (Fin n) F) i j = (1 : Matrix (Fin n) (Fin n) F) i j

variable {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
include hU

theorem patUnip_mem (X : PatIdx T → F) : patUnip F hT X ∈ U := by
  rw [hU]
  intro i j h
  rw [coe_patUnip, Matrix.add_apply, patMat_apply_of_not T h, add_zero]

theorem patUnip_patCoord {g : GL (Fin n) F} (hg : g ∈ U) : patUnip F hT (patCoord T g) = g := by
  apply Units.ext
  ext i j
  rw [coe_patUnip, Matrix.add_apply]
  by_cases h : T i j
  · rw [patMat_apply_of_mem T h, one_apply_ne (ne_of_pat hT h), zero_add]
    rfl
  · rw [patMat_apply_of_not T h, add_zero, (hU g).1 hg i j h]


end Pattern

section Bruhat

variable (F)

def bruhatUnipotentPattern (γ δ : Fin n → ℕ) (i j : Fin n) : Prop :=
  δ i < δ j ∧ γ i ≤ γ j

instance (γ δ : Fin n → ℕ) : DecidableRel (bruhatUnipotentPattern γ δ) := fun i j =>
  inferInstanceAs (Decidable (δ i < δ j ∧ γ i ≤ γ j))

theorem isPatternGroup_bruhat_unipotent (γ δ : Fin n → ℕ) :
    IsPatternGroup (F := F) (T := bruhatUnipotentPattern γ δ)
      (blockParabolic F γ ⊓ blockUnipotentRadical F δ) := by
  intro g
  constructor
  · rintro ⟨hγ, hδ⟩ i j h
    by_cases hδij : δ i < δ j
    · have hγji : γ j < γ i := lt_of_not_ge fun hγij => h ⟨hδij, hγij⟩
      have hne : i ≠ j := fun e => by subst j; exact lt_irrefl _ hγji
      rw [Matrix.one_apply_ne hne]
      exact hγ hγji
    · exact sub_eq_zero.mp (hδ i j (le_of_not_gt hδij))
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hne : i ≠ j := fun e => by subst j; exact lt_irrefl _ hij
      rw [h i j (fun ht => (not_le_of_gt hij) ht.2), Matrix.one_apply_ne hne]
    · intro i j hij
      rw [Matrix.sub_apply, h i j (fun ht => (not_lt_of_ge hij) ht.1), sub_self]

def bruhatUnipotentCoordinates (γ δ : Fin n → ℕ) :
    ↥(blockParabolic F γ ⊓ blockUnipotentRadical F δ : Subgroup (GL (Fin n) F)) ≃
      (PatIdx (bruhatUnipotentPattern γ δ) → F) where
  toFun g := patCoord _ g.val
  invFun x := ⟨patUnip F (fun i j (h : bruhatUnipotentPattern γ δ i j) => h.1) x,
    patUnip_mem (fun i j (h : bruhatUnipotentPattern γ δ i j) => h.1) (isPatternGroup_bruhat_unipotent F γ δ) x⟩
  left_inv g := Subtype.ext
    (patUnip_patCoord (fun i j (h : bruhatUnipotentPattern γ δ i j) => h.1) (isPatternGroup_bruhat_unipotent F γ δ) g.2)
  right_inv _ := patCoord_patUnip (fun i j (h : bruhatUnipotentPattern γ δ i j) => h.1) _

end Bruhat

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.bruhatUnipotentCoordinates
