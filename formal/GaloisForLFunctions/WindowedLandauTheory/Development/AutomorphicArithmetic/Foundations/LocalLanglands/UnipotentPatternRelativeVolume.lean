import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.UnipotentPatternHaarIndex
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.UnipotentPatternDiagonal
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalProductHaarScale
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactOpenRelativeVolume

/-! The relative volume of the integral pattern subgroup under a
diagonal conjugation is the product of the Haar scales of its entries. -/

noncomputable section

open Matrix MeasureTheory Measure Set ValuativeRel
open scoped ValuativeRel Pointwise ENNReal NNReal

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ} {b : Fin n → ℕ} {T : Fin n → Fin n → Prop} [DecidableRel T]
    (hT : ∀ i j, T i j → b i < b j)
    {U : Subgroup (GL (Fin n) K)} (hU : IsPatternGroup (F := K) (T := T) U)
    (hTt : ∀ i j k, T i j → T j k → T i k)

def diagonalEntryUnits (a : Fin n → ℤ) (p : PatIdx T) : Kˣ :=
  Units.mk0 (localUniformizer K) (localUniformizer_ne_zero K) ^ (a p.val.1 - a p.val.2)

include hT in
private theorem patCoord_map_diagonal (a : Fin n → ℤ) (L : Subgroup (GL (Fin n) K)) :
    patCoord T '' (↑(L.map (MulAut.conj (localDiagPow K a)).toMonoidHom) :
      Set (GL (Fin n) K)) =
      diagonalEntryUnits (T := T) (K := K) a • (patCoord T '' (L : Set (GL (Fin n) K))) := by
  let f := (MulAut.conj (localDiagPow K a)).toMonoidHom
  let u := diagonalEntryUnits (T := T) (K := K) a
  have he (g : GL (Fin n) K) : patCoord T (f g) = u • patCoord T g := by
    funext p
    change patCoord T (localDiagPow K a * g * (localDiagPow K a)⁻¹) p =
      (u p : K) * patCoord T g p
    rw [patCoord_conj_localDiagPow hT]
    rw [show (u p : K) = localUniformizer K ^ (a p.val.1 - a p.val.2) from
      Units.val_zpow_eq_zpow_val _ _]
  change patCoord T '' (↑(L.map f) : Set (GL (Fin n) K)) =
    (fun y => u • y) '' (patCoord T '' (L : Set (GL (Fin n) K)))
  ext x
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, (he g).symm⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, he g⟩

include hT hU hTt in
theorem relativeVolume_pattern_diagonal (a : Fin n → ℤ) :
    let H := U ⊓ localIntegralGL K
    Subgroup.relativeVolume H (H.map (MulAut.conj (localDiagPow K a)).toMonoidHom) =
      ((∏ p, distribHaarChar K (diagonalEntryUnits (T := T) (K := K) a p)) : ℝ≥0) := by
  classical
  intro H
  let G := GL (Fin n) K
  let I : Subgroup G := localIntegralGL K
  let d := localDiagPow K a
  let A : G ≃ₜ* G :=
    { MulAut.conj d with
      continuous_toFun := IsTopologicalGroup.continuous_conj d
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  let f := A.toMonoidHom
  let J := H.map f
  let L := H ⊓ J
  let L' := H ⊓ H.comap f
  have hUmap : U.map f = U := map_conj_localDiagPow_pattern hU a
  have hUcomap : U.comap f = U := by
    calc
      U.comap f = (U.map f).comap f := congrArg (Subgroup.comap f) hUmap.symm
      _ = U := Subgroup.comap_map_eq_self_of_injective A.injective U
  have hJ : J = U ⊓ I.map f := by
    change (U ⊓ I).map f = _
    rw [Subgroup.map_inf _ _ _ A.injective, hUmap]
  have hL : L = H ⊓ I.map f := by
    change H ⊓ J = _
    rw [hJ, ← inf_assoc, inf_eq_left.mpr (inf_le_left : H ≤ U)]
  have hL' : L' = H ⊓ I.comap f := by
    change H ⊓ (U ⊓ I).comap f = _
    rw [Subgroup.comap_inf, hUcomap, ← inf_assoc, inf_eq_left.mpr (inf_le_left : H ≤ U)]
  have hFL : L'.map f = L := by
    change (H ⊓ H.comap f).map f = H ⊓ J
    rw [Subgroup.map_inf _ _ _ A.injective,
      Subgroup.map_comap_eq_self_of_surjective A.surjective, inf_comm]
  have hIcpt : IsCompact (I : Set G) := isCompact_localIntegralGL K
  have hc : IsCompact (H : Set G) := hIcpt.inter_left (isClosed_patternGroup hU)
  have hIo : IsOpen (I : Set G) := isOpen_localIntegralGL
  have hIoc := A.toHomeomorph.isOpenMap (I : Set G) hIo
  have hIo' : IsOpen ((I.comap f) : Set G) := hIo.preimage A.continuous
  have hi : L.relIndex H ≠ 0 := by
    rw [hL, Subgroup.inf_relIndex_left]
    exact Subgroup.relIndex_ne_zero_of_compact_open hc hIoc
  have hi' : L'.relIndex H ≠ 0 := by
    rw [hL', Subgroup.inf_relIndex_left]
    exact Subgroup.relIndex_ne_zero_of_compact_open hc hIo'
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : T0Space K := ValuedRing.separated (Γ₀ := ValueGroupWithZero K)
  have hIc : IsClosed (I : Set G) := hIcpt.isClosed
  have hLc : IsCompact (L : Set G) := by
    rw [hL]
    exact hc.inter_right (hIcpt.image A.continuous).isClosed
  have hL'c : IsCompact (L' : Set G) := by
    rw [hL']
    exact hc.inter_right (hIc.preimage A.continuous)
  borelize (PatIdx T → K)
  let μ : Measure (PatIdx T → K) := Measure.addHaar
  let w := diagonalEntryUnits (T := T) (K := K) a
  let r : ℝ≥0 := ∏ p, distribHaarChar K (w p)
  let v (S : Subgroup G) : ℝ≥0∞ := μ (patCoord T '' (S : Set G))
  have e : v H = (L.relIndex H : ℝ≥0∞) * v L :=
    measure_patCoord_integralGL_eq_relIndex_mul hT hU hTt μ (inf_le_left : L ≤ H) hLc hi
  have e' : v H = (L'.relIndex H : ℝ≥0∞) * v L' :=
    measure_patCoord_integralGL_eq_relIndex_mul hT hU hTt μ (inf_le_left : L' ≤ H) hL'c hi'
  have he : v L = (r : ℝ≥0∞) * v L' := by
    change μ (patCoord T '' (L : Set G)) = _
    rw [← hFL, patCoord_map_diagonal hT a]
    exact measure_pi_units_smul μ w _
  have ho : IsOpen (patCoord T '' (H : Set G)) := by
    rw [patCoord_image_integralGL hT hU]
    have hD : IsOpen (Set.univ.pi (fun _ : PatIdx T => (𝒪[K] : Set K))) :=
      isOpen_set_pi Set.finite_univ fun _ _ => (valuation K).isOpen_valuationSubring
    convert hD using 1
    ext x
    simp
  have hvH : v H ≠ 0 := ho.measure_ne_zero μ ⟨_, 1, one_mem H, rfl⟩
  have hv' : v L' ≠ 0 := fun h => hvH (e'.trans (by rw [h, mul_zero]))
  have hv't : v L' ≠ ∞ :=
    (hL'c.image (continuous_patCoord (T := T))).measure_lt_top.ne
  have hv'_real : (v L').toReal ≠ 0 := (ENNReal.toReal_pos hv' hv't).ne'
  have eq := congrArg ENNReal.toReal (e.symm.trans e')
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at eq
  rw [he, ENNReal.toReal_mul, ENNReal.coe_toReal] at eq
  have hmul : (L.relIndex H : ℝ) * (r : ℝ) = L'.relIndex H :=
    mul_right_cancel₀ hv'_real (by simpa only [mul_assoc] using eq)
  have hidx : L'.relIndex H = H.relIndex J := by
    rw [← Subgroup.relIndex_map_map_of_injective (f := f) L' H A.injective, hFL]
    exact Subgroup.inf_relIndex_right H J
  change (H.relIndex J : ℝ) / (J.relIndex H : ℝ) = (r : ℝ)
  rw [← hidx, ← Subgroup.inf_relIndex_left H J]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr hi)).2 (hmul.symm.trans (mul_comm _ _))

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.relativeVolume_pattern_diagonal
