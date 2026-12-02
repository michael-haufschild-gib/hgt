import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.PricedPartition
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.BufferedCount

/-! # Gaussian packet counting at the measured energies of the seams and their neighbours -/

open Real MeasureTheory ProbabilityTheory Finset Set
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section
variable {n N : ℕ}

/-- Bulk field mass and energy, and separate energy caps on the chosen
cut bonds and their neighbours. -/
def seamEnergyBounds (T : Finset (PathLabel n)) (F E B R : ℝ) : Set (PathLabel n→ℝ) :=
  drawBounds T F E B ∩ drawBounds (seamNeighbourhood T\T) F E R

/-- A draw-dependent test is the finite union of its restrictions to
the measurable weakest-bond ownership cells. -/
theorem measurable_owned_test (hN : 0<N)
    (Z : (fullBuffers n N→Fin N)→Set (PathLabel n→ℝ)) (hZ : ∀ y, MeasurableSet (Z y)) :
    letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    MeasurableSet {z | z∈Z (owners (bondLabels (n:=n) hN) z)} := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let L := bondLabels (n:=n) hN
  have he : {z | z∈Z (owners L z)}=⋃ y, ownerCell L y∩Z y := by
    ext z
    constructor
    · exact fun hz => Set.mem_iUnion.mpr ⟨_,(ownerCell_iff ..).mpr rfl,hz⟩
    · intro hz
      obtain ⟨y,hy,hz⟩ := Set.mem_iUnion.mp hz
      change z∈Z (owners L z)
      rwa [←(ownerCell_iff ..).mp hy]
  rw [he]
  exact MeasurableSet.iUnion fun y => (measurable_ownerCell L y).inter (hZ y)

/-- The partition is measured on its own Gaussian draw. Selecting the
weakest bond in each buffer costs no multiplicity in the probability. -/
theorem physical_seam_energy_mass (hN : 0<N) (r s g : ℕ) {t a β : ℝ} (ht : 0≤t) (ha : 0≤a)
    (hβ : 0<β) (e F E B R : ℝ) {m C : ℝ} (hm : 0 ≤ m) (hC : 0<C) :
    letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    let b := (n+1)/(3*N)+1
    let L := 2*(3*N)
    let δ := t^2*a*(84*(β^2*B+β⁻¹^2*R))
    let μ := Measure.pi fun _ : PathLabel n => gaussianReal 0 1
    let p := owners (bondLabels (n:=n) hN)
    π≤2*(t*a)*m → 2*(e+δ)+(t*a)*C*(sqrt 21+2+2*sqrt (21*(2*(r:ℝ))))<1 →
    b*m+g*(sqrt L*C)+sqrt L/C*E<F/(1+a) →
    μ.real {z | z∈affordableDraw n s e t ∩
      seamEnergyBounds (cutLabels (bufferedOwner (n:=n) hN (p z))) F E B R}*(2:ℝ)^b ≤
      (1+a)^Fintype.card (PathLabel n)*((3^g*4^(b-g):ℕ):ℝ)/(2:ℝ)^(b-2*s/(r+1)) := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  intro b L δ μ p hcross htest hfield
  let S := bufferedMask (n:=n) hN
  let T (y : fullBuffers n N→Fin N) := cutLabels (bufferedOwner (n:=n) hN y)
  let Z (y : fullBuffers n N→Fin N) := affordableDraw n s e t ∩ seamEnergyBounds (T y) F E B R
  let M := ((3^g*4^(b-g):ℕ):ℝ)/(2:ℝ)^(b-2*s/(r+1))
  have hZ y : MeasurableSet (Z y) :=
    (measurable_affordableDraw ..).inter ((measurable_drawBounds ..).inter (measurable_drawBounds ..))
  have hc y j v k : bondLabels (n:=n) hN v (y v) k∈S y j := by
    apply Finset.mem_union_left
    rw [bufferedOwner_cut (n:=n) hN y]
    exact Finset.mem_image.mpr ⟨(v,k),Finset.mem_univ _,rfl⟩
  have h := weakest_bond_pattern_cap (bondLabels (n:=n) hN) S hc Z hZ
    (le_add_of_nonneg_right ha) M fun z => by
      let y := p z
      let o := bufferedOwner (n:=n) hN y
      have hb : Fintype.card (packetIndices n N)=b := Fintype.card_fin _
      have hbase (j : packetIndices n N→Bool) (v : PathLabel n→ℝ)
          (hj : expand (selectedLabels (sites o) j) (1+a) v∈seamEnergyBounds (T y) F E B R) :
          F/(1+a)≤∑ i : Fin (n+2), |v (.inl (i,2))| ∧ energyOn univ v≤E ∧
          ∀ k, boundaryMass (WithLp.toLp 2 v) (selectedLabels (sites o) k)≤84*(β^2*B+β⁻¹^2*R) := by
        have hB := drawBounds_precursor _ _ (le_add_of_nonneg_right ha) F E B v hj.1
        have hR := drawBounds_precursor _ _ (le_add_of_nonneg_right ha) F E R v hj.2
        refine ⟨hB.1.1,hB.1.2,fun k => ?_⟩
        apply (weak_boundary_price _ (T y) (WithLp.toLp 2 v) (internal_disjoint_cut o k)
          (fun _ hq _ hl ho => outside_bond o k hq hl ho) hβ).trans
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hB.2 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hR.2 (sq_nonneg _))) (by norm_num)
      have hn := priced_partition_count o L r s g (bufferedOwner_size (n:=n) hN y) ht ha
        (seamEnergyBounds (T y) F E B R) e F E _ hm hC hbase hcross htest (by rwa [hb]) z
      rw [hb] at hn
      apply (le_div_iff₀ (pow_pos two_pos _)).mpr
      exact_mod_cast hn
  have hJ : (Fintype.card (packetIndices n N→Bool):ℝ)=(2:ℝ)^b := by
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,b]
  rw [hJ] at h
  exact h.trans_eq (mul_div_assoc ..).symm

#print axioms physical_seam_energy_mass
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
