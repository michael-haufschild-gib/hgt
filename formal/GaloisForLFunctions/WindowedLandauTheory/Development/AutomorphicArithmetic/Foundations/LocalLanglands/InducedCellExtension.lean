import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.InducedCellExtensionLocal
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothInductionCutoff
import Mathlib.Tactic.Group

/-! A cell function with compact support modulo the intersection extends
to the larger support piece. Finitely many open double cosets cover
the compact representatives, and cutoffs glue their extensions. -/

noncomputable section

open Set DoubleCoset Topology

namespace Representation

variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] {P Q : Subgroup G} {ρ : Representation ℂ P W}

private theorem mul_mem_doubleCoset_iff (P K : Subgroup G) (x g : G) (p : P) :
    p.val * g ∈ doubleCoset x (P : Set G) K ↔ g ∈ doubleCoset x (P : Set G) K := by
  have h (a : P) (z : G) (hz : z ∈ doubleCoset x (P : Set G) K) :
      a.val * z ∈ doubleCoset x (P : Set G) K := by
    obtain ⟨b, hb, k, hk, rfl⟩ := mem_doubleCoset.mp hz
    exact mem_doubleCoset.mpr ⟨a.val * b, P.mul_mem a.2 hb, k, hk, by group⟩
  exact ⟨fun he => by simpa only [Subgroup.coe_inv, inv_mul_cancel_left] using h p⁻¹ _ he,
    h p g⟩

private theorem mem_doubleCoset_mul_iff (P K : Subgroup G) (x g : G) (k : K) :
    g * k.val ∈ doubleCoset x (P : Set G) K ↔ g ∈ doubleCoset x (P : Set G) K := by
  have h (a : K) (z : G) (hz : z ∈ doubleCoset x (P : Set G) K) :
      z * a.val ∈ doubleCoset x (P : Set G) K := by
    obtain ⟨b, hb, k', hk', rfl⟩ := mem_doubleCoset.mp hz
    exact mem_doubleCoset.mpr ⟨b, hb, k' * a.val, K.mul_mem hk' a.2, by group⟩
  exact ⟨fun he => by simpa only [Subgroup.coe_inv, mul_inv_cancel_right] using h k⁻¹ _ he,
    h k g⟩

private theorem isOpen_doubleCoset_of_isOpen (P K : Subgroup G) {x : G}
    (hK : IsOpen (K : Set G)) : IsOpen (doubleCoset x (P : Set G) K) := by
  refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
  let e := Homeomorph.mulLeft g
  refine Filter.mem_of_superset ((e.isOpenMap _ hK).mem_nhds ⟨1, K.one_mem, mul_one g⟩) ?_
  rintro _ ⟨k, hk, rfl⟩
  exact (mem_doubleCoset_mul_iff P K x g ⟨k, hk⟩).mpr hg

variable [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]

theorem exists_smoothInduction_cell_extension
    {x : G} (hP : IsClosed (P : Set G)) (hQ : IsClosed (Q : Set G))
    (hX : IsLocallyClosed (doubleCoset x (P : Set G) Q))
    (hbase : ∀ S ∈ 𝓝 (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ (K : Set G) ⊆ S)
    (hρ : ∀ v : W, IsOpen {p : P | ρ p v = v})
    {Y : Set G} (hY : IsOpen Y) (hXY : doubleCoset x (P : Set G) Q ⊆ Y)
    (hPY : ∀ (p : P) (g : G), g ∈ Y → p.val * g ∈ Y)
    (u : (coind (cellIntersection P Q x).subtype (ρ.comp (cellIntersectionToLeft P Q x))).smoothVectors)
    {D : Set Q} (hD : IsCompact D)
    (hu : ∀ q : Q, u.val.val q ≠ 0 →
      ∃ h : cellIntersection P Q x, ∃ d ∈ D, q = h.val * d) :
    ∃ g ∈ smoothInductionSupported P.subtype ρ Y, smoothInductionCellRestriction P Q x ρ g = u := by
  classical
  have hex (q₀ : Q) := exists_smoothInduction_cell_extension_local ρ x hP hQ hX hbase hρ
    hY hXY hPY u q₀
  choose K g hK hg hKY heval using hex
  let S (q : Q) := doubleCoset (x * q.val) (P : Set G) (K q)
  let O (q : Q) := (fun r : Q => x * r.val) ⁻¹' S q
  have hO (q : Q) : IsOpen (O q) := (isOpen_doubleCoset_of_isOpen P (K q) (hK q)).preimage
    (continuous_const.mul continuous_subtype_val)
  obtain ⟨T, hT⟩ := hD.elim_nhds_subcover' (fun q _ => O q)
    (fun q _ => (hO q).mem_nhds (mem_doubleCoset_self P (K q) (x * q.val)))
  let U (t : Finset D) := ⋃ q ∈ t, S q.val
  have hUP (t : Finset D) (p : P) (a : G) : p.val * a ∈ U t ↔ a ∈ U t := by
    simp only [U, S, mem_iUnion, exists_prop, mul_mem_doubleCoset_iff]
  have hUY (t : Finset D) : U t ⊆ Y := by
    intro a ha
    obtain ⟨q, _, hq⟩ := mem_iUnion₂.mp ha
    exact hKY q.val hq
  have hglue (t : Finset D) :
      ∃ (H : Subgroup G) (f : (coind P.subtype ρ).smoothVectors),
        IsOpen (H : Set G) ∧
        (∀ (h : H) (a : G), a * h.val ∈ U t ↔ a ∈ U t) ∧
        f ∈ smoothInductionSupported P.subtype ρ (U t) ∧
        ∀ q : Q, x * q.val ∈ U t →
          (smoothInductionCellRestriction P Q x ρ f).val.val q = u.val.val q := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨⊤, 0, isOpen_univ, by simp [U], Submodule.zero_mem _, by simp [U]⟩
    | @insert a t ha ih =>
      obtain ⟨H, f, hH, hHst, hf, hfeval⟩ := ih
      let J := K a.val ⊓ H
      have hJ : IsOpen (J : Set G) := (hK a.val).inter hH
      let V := U t \ S a.val
      have hVP (p : P) (z : G) : p.val * z ∈ V ↔ z ∈ V := by
        simp only [V, mem_diff, hUP, S, mul_mem_doubleCoset_iff]
      have hVJ (j : J) (z : G) : z * j.val ∈ V ↔ z ∈ V := by
        simp only [V, mem_diff, hHst ⟨j.val, j.2.2⟩ z, S,
          mem_doubleCoset_mul_iff P (K a.val) _ z ⟨j.val, j.2.1⟩]
      let e := smoothInductionCutoff f V hVP hJ hVJ
      have he (z : G) : e.val.val z = if z ∈ V then f.val.val z else 0 := by
        have h := smoothInductionCutoff_apply f V hVP hJ hVJ z
        by_cases hz : z ∈ V
        · rw [if_pos hz] at h ⊢
          exact h
        · rw [if_neg hz] at h ⊢
          exact h
      have hU : U (insert a t) = S a.val ∪ U t := by
        ext z
        simp [U, Finset.mem_insert, or_and_right, exists_or, and_left_comm]
      refine ⟨J, g a.val + e, hJ, ?_, ?_, ?_⟩
      · intro j z
        simp only [hU, mem_union, hHst ⟨j.val, j.2.2⟩ z, S,
          mem_doubleCoset_mul_iff P (K a.val) _ z ⟨j.val, j.2.1⟩]
      · intro z hz
        rw [hU, mem_union, not_or] at hz
        change (g a.val).val.val z + e.val.val z = 0
        rw [hg a.val z hz.1, he, if_neg (fun h => hz.2 h.1), zero_add]
      · intro q hq
        rw [hU, mem_union] at hq
        change (g a.val).val.val (x * q.val) + e.val.val (x * q.val) = u.val.val q
        rw [he]
        by_cases hs : x * q.val ∈ S a.val
        · rw [if_neg (fun h => h.2 hs), add_zero]
          exact heval a.val q hs
        · rw [hg a.val _ hs, zero_add, if_pos ⟨hq.resolve_left hs, hs⟩]
          exact hfeval q (hq.resolve_left hs)
  obtain ⟨H, f, -, -, hf, hfeval⟩ := hglue T
  refine ⟨f, smoothInductionSupported_mono _ _ (hUY T) hf, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext q
  by_cases hq : x * q.val ∈ U T
  · exact hfeval q hq
  · change f.val.val (x * q.val) = u.val.val q
    rw [hf _ hq]
    by_contra! hn
    obtain ⟨h, d, hd, hqd⟩ := hu q (Ne.symm hn)
    have hdcov := hT hd
    obtain ⟨d', hd'T, hd'⟩ := mem_iUnion₂.mp hdcov
    apply hq
    apply mem_iUnion₂.mpr
    refine ⟨d', hd'T, ?_⟩
    have hEq : x * q.val = (cellIntersectionToLeft P Q x h).val * (x * d.val) := by
      rw [hqd, Subgroup.coe_mul]
      change x * (h.val.val * d.val) = x * h.val.val * x⁻¹ * (x * d.val)
      group
    rw [hEq, mul_mem_doubleCoset_iff]
    exact hd'

end Representation

#print axioms Representation.exists_smoothInduction_cell_extension
