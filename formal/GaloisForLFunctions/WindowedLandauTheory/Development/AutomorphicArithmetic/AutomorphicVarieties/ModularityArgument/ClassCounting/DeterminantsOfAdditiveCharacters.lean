import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.AdditiveBarFunctions
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Determinant

/-! Transvections give the determinant formula for characters compatible with direct sums. -/

noncomputable section

namespace UpperTheory.V.ZK

private theorem gl_hom_transvection_eq_one_of_ne_zero_of_ne_one {k M : Type} [Field k] [CommGroup M] {n : ℕ} (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (Φ : GL (Fin n) k →* M) (t : Matrix.TransvectionStruct (Fin n) k) (u : GL (Fin n) k)
    (hu : (u : Matrix (Fin n) (Fin n) k) = t.toMatrix) : Φ u = 1 := by
  obtain ⟨i, j, hij, c⟩ := t
  change (u : Matrix (Fin n) (Fin n) k) = Matrix.transvection i j c at hu
  have hD : IsUnit (Matrix.diagonal (Function.update (fun _ => (1 : k)) i a)).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro l _
    rw [Function.update_apply]
    split_ifs
    · exact ha0
    · exact one_ne_zero
  have hT : ∀ x : k, IsUnit (Matrix.transvection i j x).det := by
    intro x
    rw [Matrix.det_transvection_of_ne i j hij]
    exact isUnit_one
  have hcomm : ∀ x : k, Matrix.diagonal (Function.update (fun _ => (1 : k)) i a) * Matrix.transvection i j x =
      Matrix.transvection i j (a * x) * Matrix.diagonal (Function.update (fun _ => (1 : k)) i a) := by
    intro x
    ext r s
    simp only [Matrix.transvection, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, Function.update_apply]
    rcases eq_or_ne r i with rfl | hr <;> rcases eq_or_ne s j with rfl | hs
    · simp [hij, Ne.symm hij]
    · by_cases hrs : r = s
      · subst hrs
        simp [Ne.symm hs]
      · simp [hs, Ne.symm hs, hrs]
    · by_cases hrs : r = s
      · subst hrs
        simp [hr, Ne.symm hr]
      · simp [hr, Ne.symm hr, hrs]
    · by_cases hrs : r = s
      · subst hrs
        simp [hr, Ne.symm hr]
      · simp [hr, Ne.symm hr, hrs]
  let dU := Matrix.nonsingInvUnit _ hD
  let T : k → GL (Fin n) k := fun x => Matrix.nonsingInvUnit _ (hT x)
  have e1 : ∀ x, dU * T x = T (a * x) * dU := fun x => Units.ext (hcomm x)
  have e2 : ∀ x y, T x * T y = T (x + y) := fun x y =>
    Units.ext (Matrix.transvection_mul_transvection_same i j hij x y)
  have hu' : u = T c := Units.ext hu
  have ha : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hx : a * (c / (a - 1)) = c / (a - 1) + c := by
    field_simp
    ring
  have h3 := congrArg Φ (e1 (c / (a - 1)))
  rw [map_mul, map_mul, mul_comm (Φ dU), mul_left_inj, hx, ← e2, map_mul] at h3
  rw [hu']
  exact (mul_eq_left.mp h3.symm)

open Matrix in
private lemma gl_det {k M : Type} [Field k] [CommGroup M] {n : ℕ} (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (Φ : GL (Fin n) k →* M) (w : kˣ →* M)
    (hd : ∀ (g : GL (Fin n) k) (d : Fin n → kˣ), (g : Matrix (Fin n) (Fin n) k) = diagonal (fun i => (d i : k)) →
      Φ g = ∏ i, w (d i)) (g : GL (Fin n) k) : Φ g = w (GeneralLinearGroup.det g) := by
  have key : ∀ A : Matrix (Fin n) (Fin n) k, A.det ≠ 0 →
      ∀ u : GL (Fin n) k, (u : Matrix (Fin n) (Fin n) k) = A → Φ u = w (GeneralLinearGroup.det u) := by
    intro A hA
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun A => ∀ u : GL (Fin n) k, (u : Matrix (Fin n) (Fin n) k) = A → Φ u = w (GeneralLinearGroup.det u))
      A hA ?_ ?_ ?_
    · intro D hD u hu
      rw [Matrix.det_diagonal] at hD
      have hD' : ∀ l, D l ≠ 0 := fun l => Finset.prod_ne_zero_iff.mp hD l (Finset.mem_univ l)
      have hdet : GeneralLinearGroup.det u = ∏ l, Units.mk0 (D l) (hD' l) := by
        ext
        rw [GeneralLinearGroup.val_det_apply, hu, Matrix.det_diagonal, Units.coe_prod]
        rfl
      rw [hd u (fun l => Units.mk0 (D l) (hD' l)) hu, hdet, map_prod]
    · intro t u hu
      rw [gl_hom_transvection_eq_one_of_ne_zero_of_ne_one a ha0 ha1 Φ t u hu]
      have h1 : GeneralLinearGroup.det u = 1 := by
        ext
        rw [GeneralLinearGroup.val_det_apply, hu, Matrix.TransvectionStruct.det]
        rfl
      rw [h1, map_one]
    · intro A B hA hB hPA hPB u hu
      have e : u = Matrix.nonsingInvUnit A (isUnit_iff_ne_zero.mpr hA) *
          Matrix.nonsingInvUnit B (isUnit_iff_ne_zero.mpr hB) := Units.ext hu
      rw [e, map_mul, map_mul, hPA _ rfl, hPB _ rfl, map_mul]
  refine key _ ?_ g rfl
  intro h
  have := (GeneralLinearGroup.det g).ne_zero
  rw [GeneralLinearGroup.val_det_apply] at this
  exact this h

/-- Conjugation invariance and multiplicativity on block sums extend a scalar character via determinant. -/
theorem character_family_eq_det {k M : Type} [Field k] [Finite k] [CommGroup M] (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (F : ∀ (V : Type) [AddCommGroup V] [Module k V] [Finite V], (V ≃ₗ[k] V) →* M) (w : kˣ →* M)
    (hiso : ∀ (V W : Type) [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup W] [Module k W] [Finite W]
      (φ : V ≃ₗ[k] W) (g : V ≃ₗ[k] V), F W (cj φ g) = F V g)
    (hadd : ∀ (V W : Type) [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup W] [Module k W] [Finite W]
      (g : V ≃ₗ[k] V) (h : W ≃ₗ[k] W), F (V × W) (g.prodCongr h) = F V g * F W h)
    (hone : ∀ u : kˣ, F k (scal k u) = w u)
    (V : Type) [AddCommGroup V] [Module k V] [Finite V] (g : V ≃ₗ[k] V) : F V g = w (LinearEquiv.det g) := by
  classical
  have hdiag : ∀ (n : ℕ) (d : Fin n → kˣ),
      F (Fin n → k) (LinearEquiv.piCongrRight (fun i => scal k (d i))) = ∏ i, w (d i) := by
    intro n
    induction n with
    | zero =>
      intro d
      have h1 : (LinearEquiv.piCongrRight (fun i => scal k (d i)) : (Fin 0 → k) ≃ₗ[k] (Fin 0 → k)) = 1 := by
        ext x i
        exact i.elim0
      rw [h1, map_one, Fin.prod_univ_zero]
    | succ n ih =>
      intro d
      have hc := hiso (k × (Fin n → k)) (Fin (n + 1) → k) (Fin.consLinearEquiv k (fun _ : Fin (n + 1) => k))
        ((scal k (d 0)).prodCongr (LinearEquiv.piCongrRight (fun i => scal k (d i.succ))))
      have he : cj (Fin.consLinearEquiv k (fun _ : Fin (n + 1) => k))
          ((scal k (d 0)).prodCongr (LinearEquiv.piCongrRight (fun i => scal k (d i.succ)))) =
          LinearEquiv.piCongrRight (fun i => scal k (d i)) := by
        ext x i
        refine Fin.cases ?_ ?_ i
        · simp [cj, scal]
        · intro j
          simp [cj, scal]
          rfl
      rw [he, hadd, hone, ih] at hc
      rw [Fin.prod_univ_succ]
      exact hc
  have hstd : ∀ (n : ℕ) (g₀ : (Fin n → k) ≃ₗ[k] (Fin n → k)), F (Fin n → k) g₀ = w (LinearEquiv.det g₀) := by
    intro n g₀
    let Φ : GL (Fin n) k →* M := (F (Fin n → k)).comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin n → k)).toMonoidHom.comp
        Matrix.GeneralLinearGroup.toLin.toMonoidHom)
    have hΦ : ∀ G : GL (Fin n) k, Φ G = F (Fin n → k)
        (LinearMap.GeneralLinearGroup.generalLinearEquiv k _ (Matrix.GeneralLinearGroup.toLin G)) :=
      fun G => rfl
    have key := gl_det a ha0 ha1 Φ w (by
      intro G d hG
      rw [hΦ, ← hdiag n d]
      congr 1
      ext x i
      simp [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv, hG, Matrix.mulVec_diagonal, scal,
        Units.smul_def])
      (Matrix.GeneralLinearGroup.toLin.symm ((LinearMap.GeneralLinearGroup.generalLinearEquiv k _).symm g₀))
    rw [hΦ] at key
    simp only [MulEquiv.apply_symm_apply] at key
    rw [key]
    congr 1
    ext
    set G := Matrix.GeneralLinearGroup.toLin.symm
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin n → k)).symm g₀) with hGdef
    have hG : LinearMap.GeneralLinearGroup.generalLinearEquiv k _ (Matrix.GeneralLinearGroup.toLin G) = g₀ := by
      simp [hGdef]
    rw [← hG, LinearEquiv.coe_det, LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap,
      Matrix.GeneralLinearGroup.coe_toLin, Matrix.GeneralLinearGroup.val_det_apply]
    exact (LinearMap.det_toLin' _).symm
  haveI : Module.Finite k V := Module.Finite.of_finite
  have hc := hiso V _ (Module.finBasis k V).equivFun g
  rw [← hc, hstd]
  congr 1
  exact LinearEquiv.det_conj g (Module.finBasis k V).equivFun


end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.character_family_eq_det
