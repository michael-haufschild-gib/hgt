import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeCeiling.CommutatorBound

/-!
# Three layers of block evolutions

Let a = p + G, c = b + G and p = b + F with skew-adjoint a, p, b, c. In a
chain cut into regions A, B, C (B separating A from C): a is the whole chain,
p its terms on A ∪ B, b those on B, c those on B ∪ C, G the terms touching C
and F those touching A. If G = g + g' and F = f + f' with g' commuting with
b and p, and f' commuting with b and g, then for t ≥ 0

  ‖e^{ta} - e^{tp} e^{-tb} e^{tc}‖ ≤ t² · sup_{0 ≤ σ ≤ t} ‖[f, e^{-σb} g e^{σb}]‖.

Proof: Φ(s) = e^{-sc} e^{sb} e^{-sp} e^{sa} has derivative
e^{-sc} [W(s), G] e^{sa} with W(s) = e^{sb} e^{-sp}, and
W(s)^{-1} g W(s) - g has derivative e^{sp} [F, e^{-sb} g e^{sb}] e^{-sp}.
Only the commutator of the two boundaries of B through the evolution under b
enters: a Lieb–Robinson bound across B makes the three layers of block
evolutions a good approximation of e^{ta}.
-/

open NormedSpace
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open LocalPatches SpanningDensity.BondTransfer
noncomputable section
variable {A : Type*} [CStarAlgebra A]
local instance instRatAlgebraThreeLayers : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A

private theorem exp_smul_cancel (x : A) (s : ℝ) : exp (s • x)*exp (s • (-x))=1 := by
  rw [smul_neg,←exp_add_of_commute (Commute.neg_right (Commute.refl _)),add_neg_cancel,exp_zero]

private theorem exp_smul_cancel' (x : A) (s : ℝ) : exp (s • (-x))*exp (s • x)=1 := by
  rw [smul_neg,←exp_add_of_commute (Commute.neg_left (Commute.refl _)),neg_add_cancel,exp_zero]

private theorem exp_unitary {x : A} (hx : x ∈ skewAdjoint A) (s : ℝ) : exp (s • x) ∈ unitary A :=
  exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem s hx)

private theorem commute_exp {y x : A} (h : Commute y x) (s : ℝ) : Commute y (exp (s • x)) :=
  (h.smul_right s).exp_right

/-- The commutator of W(s) = e^{sb} e^{-sp} with the boundary g. -/
private theorem inner_le {p b g f f' : A} (hp : p ∈ skewAdjoint A) (hb : b ∈ skewAdjoint A)
    (hpb : p=b+(f+f')) (hf'b : Commute f' b) (hf'g : Commute f' g) {s L : ℝ} (hs : 0 ≤ s)
    (hL : ∀ σ, 0 ≤ σ → σ ≤ s → ‖f*transported b σ g-transported b σ g*f‖ ≤ L) :
    ‖exp (s • b)*exp (s • (-p))*g-g*(exp (s • b)*exp (s • (-p)))‖ ≤ L*s := by
  have hZ (r : ℝ) : HasDerivAt
      (fun r : ℝ => exp (r • p)*(exp (r • (-b))*g*exp (r • b))*exp (r • (-p)))
      (exp (r • p)*((p-b)*(exp (r • (-b))*g*exp (r • b))-
        (exp (r • (-b))*g*exp (r • b))*(p-b))*exp (r • (-p))) r := by
    have h1 : HasDerivAt (fun r : ℝ => exp (r • p)) (exp (r • p)*p) r :=
      hasDerivAt_exp_smul_const p r
    have h2 : HasDerivAt (fun r : ℝ => exp (r • (-b))) ((-b)*exp (r • (-b))) r :=
      hasDerivAt_exp_smul_const' (-b) r
    have h3 : HasDerivAt (fun r : ℝ => exp (r • b)) (exp (r • b)*b) r :=
      hasDerivAt_exp_smul_const b r
    have h4 : HasDerivAt (fun r : ℝ => exp (r • (-p))) ((-p)*exp (r • (-p))) r :=
      hasDerivAt_exp_smul_const' (-p) r
    have h := (h1.mul ((h2.mul_const g).mul h3)).mul h4
    have h' : HasDerivAt
        (fun r : ℝ => exp (r • p)*(exp (r • (-b))*g*exp (r • b))*exp (r • (-p))) _ r := h
    convert h' using 1
    simp only [Pi.mul_apply]
    noncomm_ring
  have hpb' : p-b=f+f' := by
    rw [hpb]
    abel
  have hbound (r : ℝ) (hr : r ∈ Set.Ico 0 s) :
      ‖exp (r • p)*((p-b)*(exp (r • (-b))*g*exp (r • b))-
        (exp (r • (-b))*g*exp (r • b))*(p-b))*exp (r • (-p))‖ ≤ L := by
    rw [CStarRing.norm_mul_mem_unitary _ (exp_unitary ((skewAdjoint A).neg_mem hp) r),
      CStarRing.norm_mem_unitary_mul _ (exp_unitary hp r),hpb']
    have hc : Commute f' (exp (r • (-b))*g*exp (r • b)) :=
      ((commute_exp hf'b.neg_right r).mul_right hf'g).mul_right (commute_exp hf'b r)
    have e : (f+f')*(exp (r • (-b))*g*exp (r • b))-(exp (r • (-b))*g*exp (r • b))*(f+f')=
        f*transported b r g-transported b r g*f := by
      rw [add_mul,mul_add,hc.eq,transported]
      abel
    rw [e]
    exact hL r hr.1 hr.2.le
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=s)
    (fun r _ => (hZ r).hasDerivWithinAt) hbound s ⟨hs,le_rfl⟩
  simp only [zero_smul,exp_zero,one_mul,mul_one,sub_zero] at hmv
  have hWi : exp (s • p)*exp (s • (-b)) ∈ unitary A :=
    mul_mem (exp_unitary hp s) (exp_unitary ((skewAdjoint A).neg_mem hb) s)
  rw [←CStarRing.norm_mem_unitary_mul _ hWi]
  have e : exp (s • p)*exp (s • (-b))*(exp (s • b)*exp (s • (-p))*g-g*(exp (s • b)*exp (s • (-p))))=
      -(exp (s • p)*(exp (s • (-b))*g*exp (s • b))*exp (s • (-p))-g) := by
    have h1 : exp (s • p)*exp (s • (-b))*(exp (s • b)*exp (s • (-p)))=1 := by
      calc exp (s • p)*exp (s • (-b))*(exp (s • b)*exp (s • (-p)))=
          exp (s • p)*(exp (s • (-b))*exp (s • b))*exp (s • (-p)) := by noncomm_ring
        _ = 1 := by rw [exp_smul_cancel',mul_one,exp_smul_cancel]
    calc exp (s • p)*exp (s • (-b))*(exp (s • b)*exp (s • (-p))*g-g*(exp (s • b)*exp (s • (-p))))=
        exp (s • p)*exp (s • (-b))*(exp (s • b)*exp (s • (-p)))*g-
          exp (s • p)*(exp (s • (-b))*g*exp (s • b))*exp (s • (-p)) := by noncomm_ring
      _ = _ := by
          rw [h1,one_mul]
          abel
  rw [e,norm_neg]
  exact hmv

/-- **Three layers of block evolutions.** -/
theorem three_layers_le {a p b c g g' f f' : A} (ha : a ∈ skewAdjoint A)
    (hp : p ∈ skewAdjoint A) (hb : b ∈ skewAdjoint A) (hc : c ∈ skewAdjoint A)
    (hap : a=p+(g+g')) (hcb : c=b+(g+g')) (hpb : p=b+(f+f'))
    (hg'b : Commute g' b) (hg'p : Commute g' p) (hf'b : Commute f' b) (hf'g : Commute f' g)
    {t L : ℝ} (ht : 0 ≤ t)
    (hL : ∀ σ, 0 ≤ σ → σ ≤ t → ‖f*transported b σ g-transported b σ g*f‖ ≤ L) :
    ‖exp (t • a)-exp (t • p)*exp (t • (-b))*exp (t • c)‖ ≤ t^2*L := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 le_rfl ht)
  have hΦ (r : ℝ) : HasDerivAt
      (fun r : ℝ => exp (r • (-c))*exp (r • b)*exp (r • (-p))*exp (r • a))
      (exp (r • (-c))*((exp (r • b)*exp (r • (-p)))*(a-p)-(c-b)*(exp (r • b)*exp (r • (-p))))*
        exp (r • a)) r := by
    have h1 : HasDerivAt (fun r : ℝ => exp (r • (-c))) (exp (r • (-c))*(-c)) r :=
      hasDerivAt_exp_smul_const (-c) r
    have h2 : HasDerivAt (fun r : ℝ => exp (r • b)) (b*exp (r • b)) r :=
      hasDerivAt_exp_smul_const' b r
    have h3 : HasDerivAt (fun r : ℝ => exp (r • (-p))) (exp (r • (-p))*(-p)) r :=
      hasDerivAt_exp_smul_const (-p) r
    have h4 : HasDerivAt (fun r : ℝ => exp (r • a)) (a*exp (r • a)) r :=
      hasDerivAt_exp_smul_const' a r
    have h := ((h1.mul h2).mul h3).mul h4
    have h' : HasDerivAt
        (fun r : ℝ => exp (r • (-c))*exp (r • b)*exp (r • (-p))*exp (r • a)) _ r := h
    convert h' using 1
    simp only [Pi.mul_apply]
    noncomm_ring
  have hap' : a-p=g+g' := by
    rw [hap]
    abel
  have hcb' : c-b=g+g' := by
    rw [hcb]
    abel
  have hbound (r : ℝ) (hr : r ∈ Set.Ico 0 t) :
      ‖exp (r • (-c))*((exp (r • b)*exp (r • (-p)))*(a-p)-(c-b)*(exp (r • b)*exp (r • (-p))))*
        exp (r • a)‖ ≤ L*t := by
    rw [CStarRing.norm_mul_mem_unitary _ (exp_unitary ha r),
      CStarRing.norm_mem_unitary_mul _ (exp_unitary ((skewAdjoint A).neg_mem hc) r),hap',hcb']
    have hc' : Commute g' (exp (r • b)*exp (r • (-p))) :=
      (commute_exp hg'b r).mul_right (commute_exp hg'p.neg_right r)
    have e : exp (r • b)*exp (r • (-p))*(g+g')-(g+g')*(exp (r • b)*exp (r • (-p)))=
        exp (r • b)*exp (r • (-p))*g-g*(exp (r • b)*exp (r • (-p))) := by
      rw [mul_add,add_mul,hc'.eq]
      abel
    rw [e]
    have h1 := inner_le hp hb hpb hf'b hf'g hr.1
      (fun σ h0 hσ => hL σ h0 (hσ.trans hr.2.le))
    exact h1.trans (mul_le_mul_of_nonneg_left hr.2.le hL0)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=t)
    (fun r _ => (hΦ r).hasDerivWithinAt) hbound t ⟨ht,le_rfl⟩
  simp only [zero_smul,exp_zero,one_mul,sub_zero] at hmv
  have hV : exp (t • p)*exp (t • (-b))*exp (t • c) ∈ unitary A :=
    mul_mem (mul_mem (exp_unitary hp t) (exp_unitary ((skewAdjoint A).neg_mem hb) t))
      (exp_unitary hc t)
  have e : exp (t • a)-exp (t • p)*exp (t • (-b))*exp (t • c)=
      exp (t • p)*exp (t • (-b))*exp (t • c)*
        (exp (t • (-c))*exp (t • b)*exp (t • (-p))*exp (t • a)-1) := by
    have h1 : exp (t • p)*exp (t • (-b))*exp (t • c)*(exp (t • (-c))*exp (t • b)*exp (t • (-p))*
        exp (t • a))=exp (t • a) := by
      calc _ = exp (t • p)*(exp (t • (-b))*(exp (t • c)*exp (t • (-c)))*exp (t • b))*
            exp (t • (-p))*exp (t • a) := by noncomm_ring
        _ = exp (t • a) := by
            rw [exp_smul_cancel,mul_one,exp_smul_cancel',mul_one,exp_smul_cancel,one_mul]
    rw [mul_sub,h1,mul_one]
  rw [e,CStarRing.norm_mem_unitary_mul _ hV]
  calc _ ≤ L*t*t := hmv
    _ = t^2*L := by ring

#print axioms three_layers_le
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
