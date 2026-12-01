import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothInductionCellRestriction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.DoubleCosetOrbitTopology
import Mathlib.Tactic.Group

/-! For a cell closed in an open support piece, the restriction
of a parabolically induced function has compact support modulo the
conjugated intersection. Compact representatives come from restricting
an Iwasawa compact set to the closed support inside the cell. -/

noncomputable section

open Set DoubleCoset Topology

namespace Representation

variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] {P Q : Subgroup G} {ρ : Representation ℂ P W}

theorem isClosed_support_smoothInduction (u : (coind P.subtype ρ).smoothVectors) :
    IsClosed (Function.support u.val.val) := by
  let U := (coind P.subtype ρ).vectorStabilizer u.val
  have hU : IsOpen (U : Set G) := ((coind P.subtype ρ).mem_smoothVectors u.val).mp u.2
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
  let e := Homeomorph.mulLeft g
  have hopen := e.isOpenMap (U : Set G) hU
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨1, U.one_mem, mul_one g⟩) ?_
  rintro _ ⟨k, hk, rfl⟩
  have hk' : coind P.subtype ρ k u.val = u.val := hk
  have hzero : u.val.val g = 0 := not_ne_iff.mp hg
  have heval : u.val.val (g * k) = u.val.val g :=
    congrArg (fun f : coindV P.subtype ρ => f.val g) hk'
  exact fun hn => hn (heval.trans hzero)

variable [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]

theorem exists_compact_cellRestriction_representatives (hP : IsClosed (P : Set G))
    (hQ : IsClosed (Q : Set G)) {x : G} {Y : Set G}
    (hY : IsOpen Y) (hcell : closure (doubleCoset x (P : Set G) Q) ∩ Y = doubleCoset x (P : Set G) Q)
    {C : Set G} (hC : IsCompact C) (hcover : ∀ g : G, ∃ p : P, ∃ c ∈ C, g = p.val * c)
    (u : (coind P.subtype ρ).smoothVectors) (hu : u ∈ smoothInductionSupported P.subtype ρ Y) :
    ∃ D : Set Q, IsCompact D ∧ ∀ q : Q,
      (smoothInductionCellRestriction P Q x ρ u).val.val q ≠ 0 →
      ∃ h : cellIntersection P Q x, ∃ d ∈ D, q = h.val * d := by
  let X := doubleCoset x (P : Set G) Q
  let B := C ∩ (Function.support u.val.val ∩ closure X)
  have hB : IsCompact B := hC.inter_right ((isClosed_support_smoothInduction u).inter isClosed_closure)
  have hBX : B ⊆ X := fun c hc => by
    have hy : c ∈ Y := by
      by_contra h
      exact hc.2.1 (hu c h)
    change c ∈ doubleCoset x (P : Set G) Q
    rw [← hcell]
    exact ⟨hc.2.2, hy⟩
  have hX : IsLocallyClosed X :=
    ⟨Y, closure X, hY, isClosed_closure, hcell.symm.trans (Set.inter_comm _ _)⟩
  obtain ⟨L, hL, hLQ, hrepr⟩ :=
    GlobalTheory.GLp.exists_isCompact_subset_doubleCoset hP hQ hX hB hBX
  let D : Set Q := Subtype.val ⁻¹' L
  have hD : IsCompact D := by
    exact hQ.isClosedEmbedding_subtypeVal.isCompact_preimage hL
  refine ⟨D, hD, fun q hq => ?_⟩
  have hxq : u.val.val (x * q.val) ≠ 0 := hq
  obtain ⟨p, c, hc, he⟩ := hcover (x * q.val)
  have hcX : c ∈ X := by
    refine mem_doubleCoset.mpr ⟨p.val⁻¹, P.inv_mem p.2, q.val, q.2, ?_⟩
    calc
      c = p.val⁻¹ * (p.val * c) := by rw [inv_mul_cancel_left]
      _ = p.val⁻¹ * x * q.val := by rw [← he, mul_assoc]
  have huc : u.val.val c ≠ 0 := by
    intro hz
    rw [he] at hxq
    change u.val.val (P.subtype p * c) ≠ 0 at hxq
    exact hxq (by rw [smoothInduction_equivariance P.subtype ρ, hz, map_zero])
  obtain ⟨a, ha, l, hl, hcl⟩ := hrepr c ⟨hc, huc, subset_closure hcX⟩
  let d : Q := ⟨l, hLQ hl⟩
  have h : q * d⁻¹ ∈ cellIntersection P Q x := by
    change x * (q.val * l⁻¹) * x⁻¹ ∈ P
    have h' : x * q.val = p.val * (a * x * l) := he.trans (congrArg (p.val * ·) hcl)
    have heq : x * (q.val * l⁻¹) * x⁻¹ = p.val * a := by
      calc
        x * (q.val * l⁻¹) * x⁻¹ = (x * q.val) * l⁻¹ * x⁻¹ := by group
        _ = p.val * a := by rw [h']; group
    rw [heq]
    exact P.mul_mem p.2 ha
  exact ⟨⟨q * d⁻¹, h⟩, d, hl, (inv_mul_cancel_right q d).symm⟩

end Representation

#print axioms Representation.exists_compact_cellRestriction_representatives
