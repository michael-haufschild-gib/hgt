import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothInductionCellRestriction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothInductionDoubleCosetFunction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.DoubleCosetOrbitTopology
import Mathlib.Tactic.Group

/-! A smooth function on a Bruhat cell extends on a sufficiently small
open double coset about each point. The open orbit map lets the ambient
neighborhood be chosen so that its restriction to the cell lies in
left and right stabilizers of the prescribed value. -/

noncomputable section

open Set DoubleCoset Topology

namespace Representation

variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    [AddCommGroup W] [Module ℂ W] {P Q : Subgroup G}
    (ρ : Representation ℂ P W) (x : G)

theorem exists_smoothInduction_cell_extension_local
    (hP : IsClosed (P : Set G)) (hQ : IsClosed (Q : Set G))
    (hX : IsLocallyClosed (doubleCoset x (P : Set G) Q))
    (hbase : ∀ S ∈ 𝓝 (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ (K : Set G) ⊆ S)
    (hρ : ∀ v : W, IsOpen {p : P | ρ p v = v})
    {Y : Set G} (hY : IsOpen Y) (hXY : doubleCoset x (P : Set G) Q ⊆ Y)
    (hPY : ∀ (p : P) (g : G), g ∈ Y → p.val * g ∈ Y)
    (u : (coind (cellIntersection P Q x).subtype (ρ.comp (cellIntersectionToLeft P Q x))).smoothVectors)
    (q₀ : Q) :
    ∃ (K : Subgroup G) (g : (coind P.subtype ρ).smoothVectors),
      IsOpen (K : Set G) ∧ g ∈ smoothInductionSupported P.subtype ρ
        (doubleCoset (x * q₀.val) (P : Set G) K) ∧
      doubleCoset (x * q₀.val) (P : Set G) K ⊆ Y ∧
      ∀ q : Q, x * q.val ∈ doubleCoset (x * q₀.val) (P : Set G) K →
        (smoothInductionCellRestriction P Q x ρ g).val.val q = u.val.val q := by
  let y := x * q₀.val
  let v := u.val.val q₀
  let τ := coind (cellIntersection P Q x).subtype (ρ.comp (cellIntersectionToLeft P Q x))
  let U := τ.vectorStabilizer u.val
  have hU : IsOpen (U : Set Q) := (τ.mem_smoothVectors u.val).mp u.2
  obtain ⟨UQ, hUQo, hUQ⟩ := isOpen_induced_iff.mp hU
  obtain ⟨UP, hUPo, hUP⟩ := isOpen_induced_iff.mp (hρ v)
  have hUQ₁ : UQ ∈ 𝓝 (1 : G) := hUQo.mem_nhds (by
    have h : (1 : Q) ∈ (U : Set Q) := U.one_mem
    rwa [← hUQ] at h)
  have hUP₁ : UP ∈ 𝓝 (1 : G) := hUPo.mem_nhds (by
    have h : (1 : P) ∈ {p : P | ρ p v = v} := by simp
    rwa [← hUP] at h)
  have hy : y ∈ doubleCoset x (P : Set G) Q :=
    mem_doubleCoset.mpr ⟨1, P.one_mem, q₀.val, q₀.2, by rw [one_mul]⟩
  obtain ⟨V, hV, hVcell⟩ := GlobalTheory.GLp.exists_nhds_inter_doubleCoset_subset hP hQ hX
    hy hUP₁ hUQ₁
  have hV' : (fun k : G => y * k) ⁻¹' V ∈ 𝓝 (1 : G) := by
    have hc : Continuous (fun k : G => y * k) := continuous_const.mul continuous_id
    exact hc.continuousAt.preimage_mem_nhds (by simpa only [mul_one] using hV)
  have hY' : (fun k : G => y * k) ⁻¹' Y ∈ 𝓝 (1 : G) :=
    ((hY.preimage (continuous_const.mul continuous_id))).mem_nhds (by simpa using hXY hy)
  have hP' : (fun k : G => y * k * y⁻¹) ⁻¹' UP ∈ 𝓝 (1 : G) :=
    (hUPo.preimage ((continuous_const.mul continuous_id).mul continuous_const)).mem_nhds (by
      change y * 1 * y⁻¹ ∈ UP
      rw [mul_one, mul_inv_cancel]
      exact mem_of_mem_nhds hUP₁)
  obtain ⟨K, hK, hk⟩ := hbase _ (Filter.inter_mem (Filter.inter_mem hV' hY') hP')
  have hv (p : P) (hp : p.val ∈ K.map (MulAut.conj y).toMonoidHom) : ρ p v = v := by
    obtain ⟨k, hkK, he⟩ := hp
    have h := (hk hkK).2
    change y * k * y⁻¹ ∈ UP at h
    change y * k * y⁻¹ = p.val at he
    rw [he] at h
    have hp' : p ∈ (Subtype.val : P → G) ⁻¹' UP := h
    rwa [hUP] at hp'
  let g := smoothInductionDoubleCosetFunction hK hv
  refine ⟨K, g, hK, ?_, ?_, fun q hq => ?_⟩
  · intro z hz
    rw [smoothInductionDoubleCosetFunction_val]
    apply doubleCosetFunction_eq_zero
    rintro ⟨p, k, hkK, he⟩
    exact hz (mem_doubleCoset.mpr ⟨p.val, p.2, k, hkK, he⟩)
  · intro z hz
    obtain ⟨p, hp, k, hkK, rfl⟩ := mem_doubleCoset.mp hz
    have hyk : y * k ∈ Y := (hk hkK).1.2
    rw [mul_assoc]
    exact hPY ⟨p, hp⟩ _ hyk
  · obtain ⟨p, hp, k, hkK, he⟩ := mem_doubleCoset.mp hq
    have hyk : y * k ∈ doubleCoset x (P : Set G) Q := by
      refine mem_doubleCoset.mpr ⟨p⁻¹, P.inv_mem hp, q.val, q.2, ?_⟩
      change y * k = p⁻¹ * x * q.val
      have h : x * q.val = p * y * k := he
      calc
        y * k = p⁻¹ * (p * y * k) := by group
        _ = p⁻¹ * x * q.val := by rw [← h, mul_assoc]
    obtain ⟨p', hp', hpU, q', hq', hqU, he'⟩ := hVcell _ (hk hkK).1.1 hyk
    let p₁ : P := ⟨p', hp'⟩
    let q₁ : Q := ⟨q', hq'⟩
    have hp₁ : ρ p₁ v = v := by
      have h : p₁ ∈ (Subtype.val : P → G) ⁻¹' UP := hpU
      rwa [hUP] at h
    have hq₁ : τ q₁ u.val = u.val := by
      have h : q₁ ∈ (Subtype.val : Q → G) ⁻¹' UQ := hqU
      rw [hUQ] at h
      exact h
    have hval : u.val.val (q₀ * q₁) = v :=
      congrArg (fun a : coindV (cellIntersection P Q x).subtype
        (ρ.comp (cellIntersectionToLeft P Q x)) => a.val q₀) hq₁
    have hmul : x * q.val = p * p' * x * (q₀.val * q') := by
      have h : x * q.val = p * y * k := he
      change y * k = p' * y * q' at he'
      rw [h, mul_assoc p y k, he']
      dsimp [y]
      group
    let r := q * (q₀ * q₁)⁻¹
    have hr : x * r.val * x⁻¹ = p * p' := by
      change x * (q.val * (q₀.val * q')⁻¹) * x⁻¹ = _
      rw [← mul_assoc x q.val, hmul]
      group
    let r' : cellIntersection P Q x :=
      ⟨r, by
        change x * r.val * x⁻¹ ∈ P
        rw [hr]
        exact P.mul_mem hp hp'⟩
    have hr' : cellIntersectionToLeft P Q x r' = (⟨p, hp⟩ : P) * p₁ := Subtype.ext hr
    have hdecomp : r'.val * (q₀ * q₁) = q := inv_mul_cancel_right q (q₀ * q₁)
    have hu := u.val.2 r' (q₀ * q₁)
    change u.val.val (r'.val * (q₀ * q₁)) =
      ρ (cellIntersectionToLeft P Q x r') (u.val.val (q₀ * q₁)) at hu
    rw [hdecomp, hr', hval, map_mul, Module.End.mul_apply, hp₁] at hu
    rw [smoothInductionCellRestriction_apply, smoothInductionDoubleCosetFunction_val, he]
    exact (doubleCosetFunction_apply hv ⟨p, hp⟩ hkK).trans hu.symm

end Representation

#print axioms Representation.exists_smoothInduction_cell_extension_local
