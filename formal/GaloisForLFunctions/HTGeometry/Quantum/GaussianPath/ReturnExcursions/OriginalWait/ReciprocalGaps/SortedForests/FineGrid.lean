import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Catalogue

/-! # A single fine grid for all anchored scaled spectra -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests
noncomputable section
open Finset
open private snap from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Catalogue
open scoped Classical

/-- A signed coordinate cube with floor grid spacing 1/L. -/
private def cube (X : Type*) [Fintype X] (B L : ℕ) : Finset (X→ℝ) :=
  (univ : Finset (X→Fin (2*B*L+1))).image fun z i => ((z i).val:ℝ)/L-B

private theorem cube_card (X : Type*) [Fintype X] (B L : ℕ) :
    (cube X B L).card ≤ (2*B*L+1)^Fintype.card X := by
  simpa only [cube,card_univ,Fintype.card_fun,Fintype.card_fin] using
    (card_image_le (f:=fun (z : X→Fin (2*B*L+1)) i => ((z i).val:ℝ)/L-B) (s:=univ))

private theorem cube_close {X : Type*} [Fintype X] (x : X→ℝ) (B L : ℕ) (hL : 0<L) (hx : ∀ i, |x i| ≤ (B:ℝ)) :
    ∃ y∈cube X B L, ∀ i, |x i-y i| ≤ (1:ℝ)/L ∧ |y i| ≤ B := by
  have bounds (i) : 0 ≤ x i+B ∧ x i+B ≤ (2*B:ℕ) := by
    have h := abs_le.mp (hx i); push_cast; constructor <;> linarith only [h.1,h.2]
  choose y hy using fun i => snap (2*B) L hL (x i+B) (bounds i).1 (bounds i).2
  refine ⟨_,mem_image.mpr ⟨y,mem_univ _,rfl⟩,?_⟩
  intro i
  have hp : (0:ℝ) ≤ ((y i).val:ℝ)/L := by positivity
  have hmax := abs_le.mp (hx i)
  have h := hy i
  exact ⟨abs_le.mpr ⟨by linarith only [h.1,show 0 ≤ (1:ℝ)/L by positivity],by linarith only [h.2]⟩,
    abs_le.mpr ⟨by linarith only [hp],by linarith only [h.1,hmax.2]⟩⟩

/-- All unwrapped anchored actions through the horizon admit coordinatewise precision
1/(256D) on a catalogue whose exponent counts couplings and time only. -/
theorem fine_grid {X I : Type*} [Fintype X] [Fintype I] (g : (X→ℝ) → I → I → ℝ)
    (B D : ℕ) (hD : 0<D)
    (hb : ∀ x, (∀ i, |x i| ≤ (B:ℝ)) → ∀ a j, |g x a j| ≤ 2*Fintype.card X*B)
    (hl : ∀ x y, ∀ δ ≥ (0:ℝ), (∀ i, |x i-y i| ≤ δ) → ∀ a j, |g x a j-g y a j| ≤ 2*Fintype.card X*δ) :
    let p := Fintype.card X
    let L := 1024*D*(p+1)*(B+1)
    ∃ G : Finset (I→ℝ), G.card ≤ Fintype.card I*(2*B*L+1)^(p+1) ∧
      ∀ x, (∀ i, |x i| ≤ (B:ℝ)) → ∀ t : ℝ, |t| ≤ B → ∀ a, ∃ z∈G,
        ∀ j, |t*g x a j-z j| ≤ 1/(256*(D:ℝ)) := by
  intro p L
  have hL : 0<L := by dsimp only [L]; positivity
  let G₀ := cube (Option X) B L
  let f (q : I × (Option X→ℝ)) := fun j => q.2 none*g (fun i => q.2 (some i)) q.1 j
  let G := (univ ×ˢ G₀).image f
  refine ⟨G,?_,?_⟩
  · apply card_image_le.trans
    rw [card_product,card_univ]
    simpa only [Fintype.card_option,p] using Nat.mul_le_mul_left (Fintype.card I) (cube_card (Option X) B L)
  · intro x hx t ht a
    let v (i : Option X) := i.elim t x
    have hv (i) : |v i| ≤ (B:ℝ) := by cases i with | none => exact ht | some i => exact hx i
    obtain ⟨y,hy,hd⟩ := cube_close v B L hL hv
    let s := y none
    let y' := fun i => y (some i)
    refine ⟨_,mem_image.mpr ⟨(a,y),mem_product.mpr ⟨mem_univ a,hy⟩,rfl⟩,?_⟩
    intro j
    let h := g x a j
    let h' := g y' a j
    have htri := abs_add_le ((t-s)*h) (s*(h-h'))
    rw [show (t-s)*h+s*(h-h')=t*h-s*h' by ring,abs_mul,abs_mul] at htri
    have ha := mul_le_mul (hd none).1 (hb x hx a j) (abs_nonneg _) (show 0 ≤ (1:ℝ)/L by positivity)
    have hb' := mul_le_mul (hd none).2 (hl x y' (1/L) (by positivity) (fun i => (hd (some i)).1) a j)
      (abs_nonneg _) (Nat.cast_nonneg B)
    have hc : 4*(p:ℝ)*B/L ≤ 1/(256*(D:ℝ)) := by
      apply (div_le_div_iff₀ (by exact_mod_cast hL : (0:ℝ)<L) (by positivity)).mpr
      dsimp only [L]; push_cast
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (Nat.cast_nonneg (α:=ℝ) p),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (Nat.cast_nonneg (α:=ℝ) B),Nat.cast_nonneg (α:=ℝ) D]
    change |t*h-s*h'| ≤ _
    apply (htri.trans (add_le_add ha hb')).trans
    apply le_trans _ hc
    change (1/(L:ℝ))*(2*p*B)+(B:ℝ)*(2*p*(1/L)) ≤ 4*p*B/L
    exact le_of_eq (by ring)

#print axioms fine_grid
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests
