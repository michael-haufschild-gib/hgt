import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Response
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Orbit.Section

/-! # Gaussian anti-concentration uniform over all clock corrections -/

open Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {n : ℕ}
open Orbit

/-- Only the longitudinal onsite coefficients need to vary. -/
def longitudinal (y : Coeff n) : Coeff n :=
  fun l => match l with
    | .inl (_,a) => if a=2 then y l else 0
    | .inr _ => 0

def Usable (x y : Coeff n) :=
  ∃ f : Labels n, ∀ a : ℝ, ∃ S : Finset (Fin (n+2)), S.card ≤ (n+2)/8+1 ∧
    separated S (predicted x y a 1 f) (r (n+2)^19)

private def tested {K : ℕ} (S : Finset (Fin K)) : Finset (Charge K × Charge K) := by
  classical
  exact ((charges K) ×ˢ (charges K)).filter fun p =>
    p.2 ≠ 0 ∧ silent S p.1 ∧ silent S p.2 ∧ ∃ i, p.1 i ≠ 0 ∧ p.2 i = 0

private def normal (x : Coeff n) (f : Labels n) (m u : Charge (n+2)) :=
  let E := (generator x).2.isHermitian.eigenvalues ∘ f
  contrast x f m u (form E u / form E m)

private def strip (x : Coeff n) (f : Labels n) (δ : ℝ) (p : Charge (n+2) × Charge (n+2)) :=
  {y : Coeff n | |0+∑ l, y l * normal x f p.1 p.2 l| < 2*δ}

private theorem prune (x y : Coeff n) (f : Labels n) (S : Finset (Fin (n+2))) (δ a : ℝ)
    (h : ∀ p ∈ tested S, y ∉ strip x f δ p) :
    ∃ S' : Finset (Fin (n+2)), S'.card ≤ S.card+1 ∧
      separated S' (predicted x y a 1 f) δ := by
  classical
  let E := (generator x).2.isHermitian.eigenvalues ∘ f
  let F := predicted x y a 1 f
  let B := (charges (n+2)).filter fun m => m ≠ 0 ∧ silent S m ∧ |form F m| < δ
  by_cases hB : B.Nonempty
  · obtain ⟨m,hm,hmax⟩ := exists_max_image B (fun m => |form E m|) hB
    obtain ⟨hm',hn,hz,hsmall⟩ := mem_filter.mp hm
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    refine ⟨insert i S,card_insert_le ..,?_⟩
    intro u hu hne hzero
    by_contra! hfail
    have hzu : silent S u := fun j hj => hzero j (mem_insert_of_mem hj)
    have hu' : u ∈ B := mem_filter.mpr ⟨hu,hne,hzu,hfail⟩
    have hv : (m,u) ∈ tested S := mem_filter.mpr
      ⟨mem_product.mpr ⟨hm',hu⟩,hne,hz,hzu,i,hi,hzero i (mem_insert_self ..)⟩
    apply h _ hv
    have hform (v : Charge (n+2)) :
        form F v = a*form E v+∑ l, y l*vector x f v l := by
      simp only [F,E,eval_form,one_mul]
    change |form F u| < δ at hfail
    rw [hform] at hfail hsmall
    have he := eliminate (hmax u hu') hsmall hfail
    change |0+∑ l, y l*(vector x f u l-(form E u/form E m)*vector x f m l)| < 2*δ
    rw [zero_add]
    simp only [mul_sub,sum_sub_distrib]
    rw [show (∑ l, y l*(form E u/form E m*vector x f m l)) =
      (form E u/form E m)*(∑ l, y l*vector x f m l) by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun l _ => by ring]
    exact he
  refine ⟨S,Nat.le_succ _,fun u hu hn hz => le_of_not_gt fun hf => ?_⟩
  exact hB ⟨u,mem_filter.mpr ⟨hu,hn,hz,hf⟩⟩

private theorem small {K : ℕ} (hk : 1 ≤ K) : 2*r K^19 ≤ r K*(r K^8/4) := by
  have hp := r_pos K
  have hh : (8:ℝ)*r K^10 ≤ 1 := by
    rw [r,div_pow,one_pow,←mul_div_assoc,mul_one,div_le_one (by positivity),←pow_mul]
    exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_right₀ (by norm_num) (by unfold rate; omega))
  apply le_trans (b:=8*r K^10*(r K*(r K^8/4))) (le_of_eq (by ring))
  exact mul_le_of_le_one_left (by positivity) hh

private theorem total {K : ℕ} (hk : 1 ≤ K) :
    ((7:ℝ)^K * 7^K)*r K ≤ 1/(K:ℝ)^2 := by
  have h : (7:ℝ)^K ≤ (2^3)^K := pow_le_pow_left₀ (by norm_num) (by norm_num) K
  have hx : (K:ℝ) ≤ 2^K := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [r,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul (mul_self_le_mul_self (by positivity) h)
    (pow_le_pow_left₀ (Nat.cast_nonneg K) hx 2) (by positivity) (by positivity)).trans
  rw [←pow_mul,←pow_add,←pow_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold rate; omega)

private theorem mask (v y : Coeff n) :
    (∑ l, longitudinal y l*v l) = ∑ l, y l*longitudinal v l := by
  refine sum_congr rfl fun l _ => ?_
  rcases l with ⟨j,a⟩ | b
  · by_cases h : a=2 <;> simp [longitudinal,h]
  · simp [longitudinal]

private theorem price_for (L : Coeff n → Coeff n)
    (hL : ∀ (v y : Coeff n), (∑ l, L y l*v l) = ∑ l, y l*L v l)
    (hZ : ∀ (v : Coeff n) (k : Fin (n+2)), L v (.inl (k,2)) = v (.inl (k,2)))
    (x : Coeff n) (hx : prepared n x) :
    (fieldLaw n).real {y | ¬Usable x (L y)} ≤ 1/((n+2:ℕ):ℝ)^2 := by
  classical
  let K := n+2
  have hK : 1 ≤ K := by unfold K; omega
  obtain ⟨f,_,S,hS,hctrl⟩ := Orbit.select x hx
  let A := fun p => L ⁻¹' strip x f (r K^19) p
  have hs : {y | ¬Usable x (L y)} ⊆ ⋃ p ∈ tested S, A p := by
    intro y hy
    by_contra hn
    apply hy
    refine ⟨f,fun a => ?_⟩
    obtain ⟨U,hU,h⟩ := prune x (L y) f S (r K^19) a
      (fun p hp hy' => hn (Set.mem_iUnion₂.mpr ⟨p,hp,hy'⟩))
    exact ⟨U,hU.trans (Nat.add_le_add_right hS _),h⟩
  have hp (p) (h : p ∈ tested S) : (fieldLaw n).real (A p) ≤ r K := by
    obtain ⟨hm,hu,h₁,h₂,i,hi,hz⟩ := mem_filter.mp h
    have hpos := r_pos K
    have hnorm : ∃ k : Fin (n+2), r K^8/4 ≤ |normal x f p.1 p.2 (.inl (k,2))| :=
      response (by positivity) hctrl (mem_product.mp hm).1 hu h₁ h₂ hi hz _
    obtain ⟨k,hk⟩ := hnorm
    let l : PathLabel n := .inl (k,2)
    let v := normal x f p.1 p.2
    have hl : r K^8/4 ≤ |L v l| := by rw [show L v l = v l from hZ v k]; exact hk
    change (fieldLaw n).real {y | |0+∑ j, L y j*v j| < 2*r K^19} ≤ _
    simp_rw [hL]
    exact affine_price _ _ l hpos.le ((by positivity : 0 < r K^8/4).trans_le hl)
      ((small hK).trans (mul_le_mul_of_nonneg_left hl hpos.le))
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ A).trans _)
  apply (sum_le_sum hp).trans
  rw [sum_const,nsmul_eq_mul]
  have hn : (tested S).card ≤ 7^K*7^K := by
    unfold tested
    exact (card_filter_le ..).trans_eq (by rw [card_product,charges_size])
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : ((tested S).card:ℝ) ≤ 7^K*7^K)
    (r_pos K).le).trans (total hK)

theorem price (x : Coeff n) (hx : prepared n x) :
    (fieldLaw n).real {y | ¬Usable x (longitudinal y)} ≤ 1/((n+2:ℕ):ℝ)^2 :=
  price_for longitudinal mask (fun v k => by simp [longitudinal]) x hx

theorem price_full (x : Coeff n) (hx : prepared n x) :
    (fieldLaw n).real {y | ¬Usable x y} ≤ 1/((n+2:ℕ):ℝ)^2 :=
  price_for id (fun _ _ => rfl) (fun _ _ => rfl) x hx

#print axioms price
#print axioms price_full

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
