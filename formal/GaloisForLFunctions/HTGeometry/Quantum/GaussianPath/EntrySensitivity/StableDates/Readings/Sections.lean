import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Submersion

/-! # Replacing a reading by a date

The date differential either sees a new field direction or already
sees a combination of the measured fields. In the latter case one
free translation in reading space restores full rank. -/

namespace GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.Readings
noncomputable section
open Set Filter MeasureTheory Topology
abbrev Coords (n : ℕ) := Fin n → ℝ
variable {n r : ℕ}

/-- A coordinate direction or no displacement. -/
def axis : Option (Fin n) → Coords n
  | none => 0
  | some i => Pi.single i 1

private theorem detects (l : Coords n →ₗ[ℝ] ℝ)
    {x : Coords n} (hx : l x ≠ 0) : ∃ i : Fin n, l (axis (some i)) ≠ 0 := by
  have he : ∑ i, x i • axis (some i) = x := by
    funext j
    simp [Finset.sum_apply,axis,Pi.single_apply]
  by_contra! h
  apply hx
  rw [←he,map_sum]
  simp only [map_smul,h,smul_zero,Finset.sum_const_zero]

def tilt (B : Coords r →L[ℝ] Coords n) (a : Coords n) :
    (ℝ × Coords r) →L[ℝ] (Coords n × ℝ) :=
  let f := ContinuousLinearMap.fst ℝ ℝ (Coords r)
  let g := ContinuousLinearMap.snd ℝ ℝ (Coords r)
  ((B.comp g) + f.smulRight a).prod f

/-- Injectivity test for a choice of physical and reading axes. -/
def Separates (B : Coords r →L[ℝ] Coords n)
    (d : Coords n →L[ℝ] ℝ) (L : Coords n →L[ℝ] Coords r) (a : Coords n) (b : Coords r) :=
  ∀ (s : ℝ) (v : Coords r), d (B v + s • a) = 0 →
    L (B v + s • a) + s • b = 0 → s = 0 ∧ v = 0

theorem choice_of_axes {B : Coords r →L[ℝ] Coords n}
    {d : Coords n →L[ℝ] ℝ} {L : Coords n →L[ℝ] Coords r}
    {x : Coords n} (hx : d x ≠ 0) (hi : Function.Injective (L.comp B)) :
    ∃ i j, Separates B d L (axis i) (axis j) := by
  have hz := (injective_iff_map_eq_zero _).mp hi
  by_cases h : ∀ v, d (B v) = 0
  · obtain ⟨i,hi'⟩ := detects d.toLinearMap (x:=x) hx
    change d (axis (some i)) ≠ 0 at hi'
    refine ⟨some i,none,?_⟩
    intro s v hd hl
    rw [map_add,h,zero_add,map_smul,smul_eq_mul] at hd
    have hs := (mul_eq_zero.mp hd).resolve_right hi'
    refine ⟨hs,hz v ?_⟩
    simpa only [hs,zero_smul,add_zero] using hl
  push Not at h
  obtain ⟨v,hv⟩ := h
  let e := LinearEquiv.ofInjectiveEndo (L.comp B).toLinearMap hi
  let l := (d.comp B).toLinearMap.comp e.symm.toLinearMap
  have hl : l (e v) ≠ 0 := by
    change d (B (e.symm (e v))) ≠ 0
    rwa [e.symm_apply_apply]
  obtain ⟨i,hi'⟩ := detects l hl
  refine ⟨none,some i,?_⟩
  intro s w hd he
  change d (B w + s • (0 : Coords n)) = 0 at hd
  change L (B w + s • (0 : Coords n)) + s • axis (some i) = 0 at he
  rw [smul_zero,add_zero] at hd he
  have hw : l (L (B w)) = 0 := by
    change d (B (e.symm (e w))) = 0
    rwa [e.symm_apply_apply]
  have hs := congrArg l he
  rw [map_add,hw,zero_add,map_smul,smul_eq_mul,map_zero] at hs
  have hs' := (mul_eq_zero.mp hs).resolve_right hi'
  refine ⟨hs',hz w ?_⟩
  rwa [hs',zero_smul,add_zero] at he
end

/-! ## Absolute continuity after at most one random translation

A null test can be used even with a date selected from the field.
At most one measured coordinate needs to be translated. -/

noncomputable section
open Set Filter MeasureTheory Topology
variable {n r : ℕ}
open PathMonodromy

def report (g : Coords n → ℝ) (u : Coords n → Coords r) (b : Coords r)
    (p : Coords n × ℝ) := (g p.1,g p.1 • u p.1 + p.2 • b)

def admissible (g : Coords n → ℝ) (u : Coords n → Coords r)
    (B : Coords r →L[ℝ] Coords n) (a : Coords n) (b : Coords r) (x : Coords n) :=
  ∃ d A, HasStrictFDerivAt g d x ∧ HasStrictFDerivAt u A x ∧
    Separates B d (g x • A) a b

theorem lifted {g : Coords n → ℝ} {u : Coords n → Coords r}
    {B : Coords r →L[ℝ] Coords n} {x a : Coords n} {b : Coords r}
    (h : admissible g u B a b x) (t : ℝ) :
    ∃ C, HasStrictFDerivAt (report g u b) C (x,t) ∧ Function.Injective (C.comp (tilt B a)) := by
  obtain ⟨d,A,hd,hA,hi⟩ := h
  have hp := hasStrictFDerivAt_fst (𝕜:=ℝ) (p:=(x,t))
  have ht := hasStrictFDerivAt_snd (𝕜:=ℝ) (p:=(x,t))
  have hf := hd.comp (x,t) hp
  have hu := hA.comp (x,t) hp
  refine ⟨_,hf.prodMk ((hf.smul hu).add (ht.smul_const b)),?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨s,v⟩ h
  change (d (B v + s • a),
    g x • A (B v + s • a) + d (B v + s • a) • u x + s • b) = (0,0) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  rw [h₁,zero_smul,add_zero] at h₂
  obtain ⟨hs,hv⟩ := hi s v h₁ h₂
  rw [hs,hv]
  rfl

theorem ae_sections (g : Coords n → ℝ) (u : Coords n → Coords r)
    (B : Coords r →L[ℝ] Coords n) {N : Set (ℝ × Coords r)} (hN : volume N = 0) :
    ∀ᵐ x ∂(volume : Measure (Coords n)), ∀ i j,
      admissible g u B (axis i) (axis j) x →
      ∀ᵐ t : ℝ ∂volume, report g u (axis j) (x,t) ∉ N := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  letI : Measure.IsAddHaarMeasure (volume : Measure (Coords n × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × Coords r)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let S := {p : Coords n × ℝ | admissible g u B (axis i) (axis j) p.1}
  have hn : volume (report g u (axis j) ⁻¹' N ∩ S) = 0 :=
    submersion_null (tilt B (axis i)) (fun p hp => lifted hp p.2) hN
  rw [Measure.volume_eq_prod] at hn
  filter_upwards [Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp hn)] with x hx h
  filter_upwards [hx] with t ht
  exact fun hh => ht ⟨hh,h⟩

/-- A translated record avoiding a test almost surely in its auxiliary parameter.
The unmodified coordinates are retained on that whole section. -/
def Free (N : Set (ℝ × Coords r)) (v : ℝ) (z : Coords r) :=
  ∃ j : Option (Fin r), ∀ᵐ t : ℝ ∂volume, (v,v • z + t • axis j) ∉ N

theorem ae_free (g : Coords n → ℝ) (u : Coords n → Coords r)
    (B : Coords r →L[ℝ] Coords n) {N : Set (ℝ × Coords r)} (hN : volume N = 0) :
    ∀ᵐ x ∂(volume : Measure (Coords n)), ∀ d A,
      HasStrictFDerivAt g d x → HasStrictFDerivAt u A x → d x ≠ 0 →
      g x ≠ 0 → Function.Injective (A.comp B) → Free N (g x) (u x) := by
  filter_upwards [ae_sections g u B hN] with x hx d A hd ha hdx hg hi
  have hl : Function.Injective ((g x • A).comp B) :=
    (smul_right_injective (Coords r) hg).comp hi
  obtain ⟨i,j,hij⟩ := choice_of_axes hdx hl
  exact ⟨j,hx i j ⟨d,A,hd,ha,hij⟩⟩
end

#print axioms choice_of_axes
#print axioms ae_free
end GaloisForLFunctions.HTGeometry.EntrySensitivity.StableDates.Readings
