import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCoordinates.GeneratorBounds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.OrderedBound

/-! # Finite catalogue for synchronized winding vectors on bounded coupling boxes -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Finset Real
open scoped Classical Matrix.Norms.L2Operator

/-- Uniform floor grid on a bounded real interval, including both endpoints. -/
private theorem snap (M L : ℕ) (hL : 0<L) (u : ℝ) (h₀ : 0 ≤ u) (h₁ : u ≤ M) :
    ∃ i : Fin (M*L+1), (i.val:ℝ)/L ≤ u ∧ u<(i.val:ℝ)/L+1/L := by
  let q := ⌊u*L⌋₊
  have hp : (0:ℝ)<L := by exact_mod_cast hL
  have hq : (q:ℝ) ≤ u*L := Nat.floor_le (mul_nonneg h₀ hp.le)
  have hq' : q ≤ M*L := by exact_mod_cast (hq.trans (mul_le_mul_of_nonneg_right h₁ hp.le))
  refine ⟨⟨q,by omega⟩,(div_le_iff₀ hp).mpr hq,?_⟩
  change u<(q:ℝ)/L+1/L
  rw [←add_div]
  exact (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)

private theorem snap_cost (p B : ℕ) : (2*(p:ℝ)*B)/(1024*((p:ℝ)+1)*(B+1)) ≤ 1/16 := by
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [Nat.cast_nonneg (α:=ℝ) p,Nat.cast_nonneg (α:=ℝ) B,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (Nat.cast_nonneg (α:=ℝ) B)]

/-- A common time and a common coupling vector determine every integer in the packet.
The covering exponent counts independent parameters and time. -/
theorem winding_catalogue {X I : Type*} [Fintype X] [Fintype I]
    (g : (X→ℝ) → I → I → ℝ) (B T : ℕ) (keep : (X→ℝ) → ℝ → Prop)
    (hb : ∀ x, (∀ i, |x i| ≤ (B:ℝ)) → ∀ a j, |g x a j| ≤ 2*Fintype.card X*B)
    (hl : ∀ x y, ∀ δ ≥ (0:ℝ), (∀ i, |x i-y i| ≤ δ) → ∀ a j,
      |g x a j-g y a j| ≤ 2*Fintype.card X*δ) :
    let p := Fintype.card X
    let U := 1024*(p+1)*(T+1)
    let V := 1024*(p+1)*(B+1)
    ∃ F : Finset (I→ℤ), F.card ≤ Fintype.card I*(T*V+1)*(2*B*U+1)^p ∧
      (∀ q∈F, ∃ y s a, keep y s ∧ q=fun j => ⌊s*g y a j+1/2⌋) ∧
      ∀ x, (∀ i, |x i| ≤ (B:ℝ)) → ∀ t∈Set.Icc (0:ℝ) T,
        (∀ (y : X→ℝ) (s : ℝ), 0 ≤ s → s ≤ t → t-s ≤ (1:ℝ)/V → (∀ i, |x i-y i| ≤ (1:ℝ)/U) → keep y s) → ∀ a, ∀ q : I→ℤ,
        (∀ j, |t*g x a j-q j| ≤ 1/8) → q∈F := by
  intro p U V
  have hU : 0<U := by dsimp only [U]; positivity
  have hV : 0<V := by dsimp only [V]; positivity
  let Y := X → Fin (2*B*U+1)
  let decode (w : (I × Fin (T*V+1)) × Y) (j : I) : ℤ :=
    ⌊((w.1.2.val:ℝ)/V)*g (fun i => ((w.2 i).val:ℝ)/U-B) w.1.1 j+1/2⌋
  let nodes := (univ : Finset ((I × Fin (T*V+1)) × Y)).filter fun w =>
    keep (fun i => ((w.2 i).val:ℝ)/U-B) ((w.1.2.val:ℝ)/V)
  let F := nodes.image decode
  refine ⟨F,?_,?_,?_⟩
  · apply (card_image_le.trans (card_filter_le ..)).trans
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Y,p,le_refl]
  · intro q hq
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
    exact ⟨_,_,w.1.1,(mem_filter.mp hw).2,rfl⟩
  · intro x hx t ht hkeep a q hq
    have bounds (i) : 0 ≤ x i+B ∧ x i+B ≤ (2*B:ℕ) := by
      have hi := abs_le.mp (hx i)
      push_cast
      constructor <;> linarith only [hi.1,hi.2]
    choose y hy using fun i => snap (2*B) U hU (x i+B) (bounds i).1 (bounds i).2
    obtain ⟨s,hs₀,hs₁⟩ := snap T V hV t ht.1 ht.2
    let x' (i : X) := ((y i).val:ℝ)/U-B
    let t' := (s.val:ℝ)/V
    have ht' : 0 ≤ t' := by dsimp only [t']; positivity
    have hdx (i) : |x i-x' i| ≤ 1/U := by
      have h := hy i
      dsimp only [x']
      apply abs_le.mpr
      constructor <;> linarith only [h.1,h.2,show 0 ≤ (1:ℝ)/U by positivity]
    have hdt : |t-t'| ≤ 1/V := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs₀)]
      linarith only [hs₁]
    refine mem_image.mpr ⟨((a,s),y),mem_filter.mpr ⟨mem_univ _,hkeep x' t' ht' hs₀ ((le_abs_self _).trans hdt) hdx⟩,funext fun j => ?_⟩
    let A := g x a j
    let A' := g x' a j
    have hpert : |t*A-t'*A'| ≤ 1/8 := by
      have htri := abs_add_le ((t-t')*A) (t'*(A-A'))
      rw [show (t-t')*A+t'*(A-A')=t*A-t'*A' by ring,abs_mul,abs_mul,abs_of_nonneg ht'] at htri
      have h₁ := mul_le_mul hdt (hb x hx a j) (abs_nonneg A) (show 0 ≤ (1:ℝ)/V by positivity)
      have h₂ := mul_le_mul (hs₀.trans ht.2) (hl x x' (1/U) (by positivity) hdx a j)
        (abs_nonneg (A-A')) (Nat.cast_nonneg T)
      have hc₁ : 1/(V:ℝ)*(2*p*B) ≤ 1/16 := by
        simpa only [V,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,one_div,div_eq_inv_mul,mul_one] using snap_cost p B
      have hc₂ : (T:ℝ)*(2*p*(1/U)) ≤ 1/16 := by
        convert snap_cost p T using 1
        dsimp only [U]; push_cast; ring
      linarith only [htri,h₁,h₂,hc₁,hc₂]
    have near := abs_le.mp hpert
    have h := abs_le.mp (hq j)
    change ⌊t'*A'+1/2⌋=q j
    rw [Int.floor_eq_iff]
    constructor <;> linarith only [h.1,h.2,near.1,near.2]

#print axioms winding_catalogue
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
