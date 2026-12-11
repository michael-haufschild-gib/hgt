import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.DisconnectedSpectra.ProductPacket

/-! # Rounding a product phase spectrum near a reflection

The multiplicative rectangle identity makes the rounded Boolean table a
product of row and column signs. Even-dimensional factors force even
negative multiplicity.
-/
open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralApproximation.Multiplicity
noncomputable section

private theorem sign_mul {a b : ℂ} (ha : a=1 ∨ a=(-1)) (hb : b=1 ∨ b=(-1)) :
    a*b=1 ∨ a*b=(-1) := by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

private theorem product_shadow {p q u v : ℂ} {δ : ℝ} (hp : ‖p‖=1) (hv : ‖v‖=1)
    (hu : ‖p-u‖ ≤ δ) (hq : ‖q-v‖ ≤ δ) : ‖p*q-u*v‖ ≤ 2*δ := by
  rw [show p*q-u*v=(p-u)*v+p*(q-v) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,hp,hv,mul_one,one_mul]
  linarith only [hu,hq]

/-- The rounded sign of a rectangular product of phases factors exactly
whenever all phases are within less than one half of their signs. -/
theorem product_sign_factors {I J : Type*} [Nonempty I] [Nonempty J]
    (a : I → ℂ) (b : J → ℂ) (s : I → J → ℂ) {δ : ℝ} (hδ : δ<1/2)
    (hunit : ∀ i j, ‖a i*b j‖=1) (hs : ∀ i j, s i j=1 ∨ s i j=(-1))
    (hfit : ∀ i j, ‖a i*b j-s i j‖ ≤ δ) :
    ∃ u : I → ℂ, ∃ v : J → ℂ, (∀ i, u i=1 ∨ u i=(-1)) ∧ (∀ j, v j=1 ∨ v j=(-1)) ∧
      ∀ i j, s i j=u i*v j := by
  let i₀ := Classical.arbitrary I
  let j₀ := Classical.arbitrary J
  have hn i j : ‖s i j‖=1 := by rcases hs i j with h|h <;> simp [h]
  refine ⟨fun i => s i j₀,fun j => s i₀ j*s i₀ j₀,fun i => hs i j₀,
    fun j => sign_mul (hs i₀ j) (hs i₀ j₀),?_⟩
  intro i j
  have h₁ := product_shadow (hunit i j) (hn i₀ j₀) (hfit i j) (hfit i₀ j₀)
  have h₂ := product_shadow (hunit i j₀) (hn i₀ j) (hfit i j₀) (hfit i₀ j)
  rw [show a i*b j*(a i₀*b j₀)=a i*b j₀*(a i₀*b j) by ring] at h₁
  have htri := norm_sub_le_norm_sub_add_norm_sub (s i j*s i₀ j₀) (a i*b j₀*(a i₀*b j)) (s i j₀*s i₀ j)
  rw [norm_sub_rev] at h₁
  have hlt : ‖s i j*s i₀ j₀-s i j₀*s i₀ j‖<2 := by linarith only [h₁,h₂,htri,hδ]
  have he : s i j*s i₀ j₀=s i j₀*s i₀ j := by
    rcases sign_mul (hs i j) (hs i₀ j₀) with h|h <;>
      rcases sign_mul (hs i j₀) (hs i₀ j) with h'|h' <;> rw [h,h'] at hlt ⊢ <;> norm_num at *
  have hsq : s i₀ j₀*s i₀ j₀=1 := by rcases hs i₀ j₀ with h|h <;> simp [h]
  calc s i j = s i j*(s i₀ j₀*s i₀ j₀) := by rw [hsq,mul_one]
       _ = _ := by rw [←mul_assoc,he,mul_assoc]

private theorem sign_sum_count {I : Type*} [Fintype I] (u : I → ℂ) (hu : ∀ i, u i=1 ∨ u i=(-1)) :
    ∃ l : ℕ, ∑ i, u i=(Fintype.card I:ℂ)-2*l := by
  classical
  refine ⟨(univ.filter fun i => u i=(-1)).card,?_⟩
  have he i : u i=1-2*(if u i=(-1) then 1 else 0) := by rcases hu i with h|h <;> norm_num [h]
  rw [sum_congr rfl (fun i _ => he i),sum_sub_distrib,←mul_sum,Finset.sum_boole]
  simp

/-- If a two-factor product phase table rounds to a reflection trace
with negative multiplicity r, even factor dimensions force r even. -/
theorem even_count_of_product_shadow {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (a : I → ℂ) (b : J → ℂ) (s : I → J → ℂ) {δ : ℝ} (hδ : δ<1/2)
    (hunit : ∀ i j, ‖a i*b j‖=1) (hs : ∀ i j, s i j=1 ∨ s i j=(-1))
    (hfit : ∀ i j, ‖a i*b j-s i j‖ ≤ δ) (r : ℕ)
    (htrace : (Fintype.card I:ℂ)*(Fintype.card J:ℂ)-2*r=∑ i, ∑ j, s i j)
    (hI : Even (Fintype.card I)) (hJ : Even (Fintype.card J)) : Even r := by
  obtain ⟨u,v,hu,hv,he⟩ := product_sign_factors a b s hδ hunit hs hfit
  obtain ⟨l,hl⟩ := sign_sum_count u hu
  obtain ⟨k,hk⟩ := sign_sum_count v hv
  obtain ⟨m,hm⟩ := hI
  obtain ⟨n,hn⟩ := hJ
  simp only [he,←mul_sum,←sum_mul,hl,hk,hm,hn,Nat.cast_add] at htrace
  have hr : (r:ℂ)=2*((m:ℂ)*k+n*l-l*k) := by linear_combination -(1/2:ℂ)*htrace
  have hr' : (r:ℤ)=2*((m:ℤ)*k+n*l-l*k) := by exact_mod_cast hr
  have hd : (2:ℤ) ∣ (r:ℤ) := ⟨_,hr'⟩
  have : 2 ∣ r := by exact_mod_cast hd
  exact even_iff_two_dvd.mpr this

#print axioms even_count_of_product_shadow
end
end GaloisForLFunctions.HTGeometry.SpectralApproximation.Multiplicity
