import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.RepairPlanes
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.ExceptionalCoordinates
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.CircularArcRange

/-! # Optimal power for measure growth under coordinate repairs -/

open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
open SharpOccupation.FreeDiagonal
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- No larger exponent holds for all measurable phase events closed under the
prescribed repairs. Shrinking boxes and their Hamming neighborhoods witness the
boundary even in the physical phase torus. -/
theorem repair_plane_exponent_sharp {d r : ℕ} (hr : r < d) {p : ℝ}
    (hp : (d:ℝ)/((d-r:ℕ):ℝ) < p) :
    ∃ A B : Set (Fin d → UnitAddCircle), IsClosed A ∧ IsClosed B ∧
      (∀ S : Finset (Fin d), S.card ≤ r → ∀ u ∈ A, ∀ v : Fin d → UnitAddCircle,
        (∀ j ∉ S, v j = u j) → v ∈ B) ∧ volume.real B ^ p < volume.real A := by
  classical
  let c := (2:ℝ)^d
  let η := ((d-r:ℕ):ℝ)*p-d
  have hdiff : 0 < ((d-r:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hr
  have hp0 : 0 ≤ p := (div_nonneg (Nat.cast_nonneg _) hdiff.le).trans hp.le
  have hη : 0 < η := sub_pos.mpr <| (div_lt_iff₀ hdiff).mp hp |>.trans_eq (mul_comm ..)
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, c^p*x^η < 1 := by
    apply ((Real.continuous_rpow_const hη.le).const_mul (c^p)).continuousAt.eventually_lt_const
    simp only [Real.zero_rpow hη.ne',mul_zero,zero_lt_one]
  have h01 : ∀ᶠ x : ℝ in 𝓝[>] 0, x∈Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨x,hx,hsmall⟩ := (h01.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  let U := forwardUnitArc x
  let A : Set (Fin d → UnitAddCircle) := Set.univ.pi (fun _ => U)
  let B := fewMisses (fun _ : Fin d => U) r
  have hU : IsClosed U := isClosed_forwardUnitArc x
  have hmeasure : volume.real U = x := by
    rw [measureReal_def,show U=forwardUnitArc x from rfl,volume_forwardUnitArc_full ⟨x,hx.1.le,hx.2.le⟩,
      ENNReal.toReal_ofReal hx.1.le]
  have hA : IsClosed A := by
    have he : A = ⋂ i, (fun y : Fin d → UnitAddCircle => y i) ⁻¹' U := by
      ext y
      simp [A]
    rw [he]
    exact isClosed_iInter (fun i => hU.preimage (continuous_apply i))
  have hB : IsClosed B := by
    have he : B = ⋃ (S : Finset (Fin d)) (_ : S.card ≤ r),
        ⋂ (i : Fin d) (_ : i∉S), (fun y : Fin d → UnitAddCircle => y i) ⁻¹' U := by
      ext y
      simp [B,fewMisses]
    rw [he]
    exact isClosed_iUnion_of_finite (fun _ => isClosed_iUnion_of_finite (fun _ =>
      isClosed_iInter (fun i => isClosed_iInter (fun _ => hU.preimage (continuous_apply i)))))
  have hseed : volume.real A = x^d := by
    rw [measureReal_def,show A = _ from rfl,volume_pi_pi,ENNReal.toReal_prod]
    simp only [←measureReal_def,hmeasure,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hbound : volume.real B ≤ c*x^(d-r) := by
    have h := few_misses_mass volume (fun _ : Fin d => U) (fun _ => hU.measurableSet)
      (fun _ => hmeasure.le) hx.1 hx.2.le r
    rw [Fintype.card_fin,←two_mul,mul_pow] at h
    apply le_of_mul_le_mul_left _ (pow_pos hx.1 r)
    have hpow : x^d = x^r*x^(d-r) := by rw [←pow_add,Nat.add_sub_of_le hr.le]
    exact h.trans_eq (by rw [hpow]; dsimp only [c]; ring)
  refine ⟨A,B,hA,hB,fun S hS u hu v hv => ⟨S,hS,fun j hj => (hv j hj).symm ▸ hu j (mem_univ _)⟩,?_⟩
  rw [hseed]
  apply (Real.rpow_le_rpow measureReal_nonneg hbound hp0).trans_lt
  have he : (c*x^(d-r))^p = (c^p*x^η)*x^d := by
    rw [Real.mul_rpow (by positivity : 0 ≤ c) (pow_nonneg hx.1.le _) ,←Real.rpow_natCast x (d-r),
      ←Real.rpow_mul hx.1.le,←Real.rpow_natCast x d,mul_assoc,←Real.rpow_add hx.1]
    congr 2
    dsimp only [η]
    ring
  rw [he]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall (pow_pos hx.1 d)

#print axioms repair_plane_exponent_sharp
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
