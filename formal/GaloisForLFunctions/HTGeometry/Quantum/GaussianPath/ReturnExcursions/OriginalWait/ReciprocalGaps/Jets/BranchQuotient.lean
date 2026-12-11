import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets.FormalJets
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Rank.CoordinateCalculus

/-! # Cleared reciprocal derivatives on a simple eigenvalue chart -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open Finset Filter Topology MvPolynomial SpectralJets Set
open private tangent_hasDerivAt from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BranchEvaluation
open scoped Classical
variable {n : ℕ}


def pairAt (P : PairPoly (Fin n) ℂ) (a b : ℂ) (x : (Fin n → ℂ)) :=
  eval (fun j => j.elim b (fun u => u.elim a x)) P

theorem at_anchor (p : MvPolynomial (Option (Fin n)) ℂ) (a b : (Fin n → ℂ)→ℂ) (x : (Fin n → ℂ)) :
    pairAt (anchor p) (a x) (b x) x=onRoot p a x := by simp only [pairAt,anchor,eval_rename,onRoot]; rfl

theorem at_partner (p : MvPolynomial (Option (Fin n)) ℂ) (a b : (Fin n → ℂ)→ℂ) (x : (Fin n → ℂ)) :
    pairAt (partner p) (a x) (b x) x=onRoot p b x := by
  rw [pairAt,partner,eval_rename,onRoot]
  apply congrArg (fun v => eval v p)
  funext j; cases j <;> rfl

private theorem branch_deriv (p : MvPolynomial (Option (Fin n)) ℂ) (f : (Fin n → ℂ)→ℂ) (x : (Fin n → ℂ))
    (hf : DifferentiableAt ℂ f x) (hr : onRoot p f =ᶠ[𝓝 x] fun _ => 0)
    (hs : onRoot (pderiv none p) f x≠0) (i : Fin n) :
    HasDerivAt (fun t => f (coordLine x i t)) (-(onRoot (pderiv (some i) p) f x)/onRoot (pderiv none p) f x) 0 := by
  have h := tangent_hasDerivAt p (MvPolynomial.X none) f i x hf hr hs
  simpa [SpectralJets.tangent,onRoot] using h

private theorem pair_line (P : PairPoly (Fin n) ℂ) (a b : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) (i : Fin n) {va vb : ℂ}
    (ha : HasDerivAt (fun t => a (coordLine x i t)) va 0)
    (hb : HasDerivAt (fun t => b (coordLine x i t)) vb 0) :
    let E (q : PairPoly (Fin n) ℂ) := pairAt q (a x) (b x) x
    HasDerivAt (fun t => let y := coordLine x i t; pairAt P (a y) (b y) y)
      (E (pderiv none P)*vb+(E (pderiv (some none) P)*va+E (pderiv (some (some i)) P))) 0 := by
  let v (t : ℂ) (j : Option (Option (Fin n))) := let y := coordLine x i t
    j.elim (b y) (fun k => k.elim (a y) y)
  let v' (j : Option (Option (Fin n))) := j.elim vb (fun k => k.elim va (fun l => if l=i then 1 else 0))
  have hv : HasDerivAt v v' 0 := by
    apply hasDerivAt_pi.mpr
    rintro (_|(_|j))
    · exact hb
    · exact ha
    · by_cases hj : j=i
      · subst j; simpa [v,v',coordLine] using (hasDerivAt_id (0:ℂ)).const_add (x i)
      · simpa [v,v',coordLine,hj] using (hasDerivAt_const (0:ℂ) (x j))
  simpa [v,v',pairAt,Fintype.sum_option,mul_ite] using hasDerivAt_mvPolynomial_eval_comp P hv

private theorem two_root_rule (A B C D p q r : ℂ) (hA : A≠0) (hB : B≠0) :
    (A*B*p-C*B*q-D*A*r)/(A*B)=r*(-D/B)+(q*(-C/A)+p) := by
  field_simp [hA,hB]
  ring

/-- The two root equations turn the formal tangent into an ordinary directional derivative. -/
theorem pair_deriv (p : MvPolynomial (Option (Fin n)) ℂ) (P : PairPoly (Fin n) ℂ)
    (a b : (Fin n → ℂ)→ℂ) (x : Fin n → ℂ) (i : Fin n)
    (ha : DifferentiableAt ℂ a x) (hra : onRoot p a =ᶠ[𝓝 x] fun _ => 0) (hsa : onRoot (pderiv none p) a x≠0)
    (hb : DifferentiableAt ℂ b x) (hrb : onRoot p b =ᶠ[𝓝 x] fun _ => 0) (hsb : onRoot (pderiv none p) b x≠0) :
    let E (q : PairPoly (Fin n) ℂ) := pairAt q (a x) (b x) x
    HasDerivAt (fun t => let y := coordLine x i t; pairAt P (a y) (b y) y)
      (E (Jets.tangent p i P)/E (jac p)) 0 := by
  intro E
  have hmul (u v : PairPoly (Fin n) ℂ) : E (u*v)=E u*E v := map_mul _ _ _
  have hsub (u v : PairPoly (Fin n) ℂ) : E (u-v)=E u-E v := map_sub _ _ _
  have hank (q : MvPolynomial (Option (Fin n)) ℂ) : E (anchor q)=onRoot q a x := at_anchor q a b x
  have hpart (q : MvPolynomial (Option (Fin n)) ℂ) : E (partner q)=onRoot q b x := at_partner q a b x
  have hd := pair_line P a b x i (branch_deriv p a x ha hra hsa i) (branch_deriv p b x hb hrb hsb i)
  simp only [Jets.tangent,jac,hmul,hsub,hank,hpart]
  rw [two_root_rule _ _ _ _ _ _ _ hsa hsb]
  exact hd

#print axioms pair_deriv
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open MvPolynomial Filter Topology SpectralJets Set
open scoped Classical
variable {n : ℕ}

theorem at_jac (p : MvPolynomial (Option (Fin n)) ℂ) (a b : (Fin n → ℂ)→ℂ) (x : (Fin n → ℂ)) :
    pairAt (jac p) (a x) (b x) x=onRoot (pderiv none p) a x*onRoot (pderiv none p) b x := by
  change eval _ (_*_) = _
  rw [map_mul]
  exact congrArg₂ (· * ·) (at_anchor _ a b x) (at_partner _ a b x)

private theorem at_gap (u v : ℂ) (x : (Fin n → ℂ)) : pairAt gap u v x=u-v := by simp [pairAt,gap]

/-- On a simple two-branch chart, evaluation of the polynomial jet is the
mixed derivative times a fixed power of the joint gap and both root Jacobians. -/
theorem eval_jet (p : MvPolynomial (Option (Fin n)) ℂ) (a b : (Fin n → ℂ)→ℂ)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (hra : ∀ x∈U, onRoot p a x=0) (hrb : ∀ x∈U, onRoot p b x=0)
    (hsa : ∀ x∈U, onRoot (pderiv none p) a x≠0) (hsb : ∀ x∈U, onRoot (pderiv none p) b x≠0)
    (hneq : ∀ x∈U, a x≠b x) (w : List (Fin n)) (x : (Fin n → ℂ)) (hx : x∈U) :
    mixed w (fun y => (a y-b y)⁻¹) x=
      pairAt (jet p w) (a x) (b x) x/(pairAt (divisor p) (a x) (b x) x)^(1+2*w.length) := by
  let E (x : (Fin n → ℂ)) (P : PairPoly (Fin n) ℂ) := pairAt P (a x) (b x) x
  have hgap (x) (_ : x∈U) : E x gap=a x-b x := at_gap _ _ _
  have hj (x) (h : x∈U) : E x (jac p)≠0 := (at_jac p a b x).trans_ne (mul_ne_zero (hsa x h) (hsb x h))
  have hM (x) : E x (divisor p)=E x gap*E x (jac p) := map_mul _ _ _
  have hMne (x) (h : x∈U) : E x (divisor p)≠0 := (hM x).trans_ne (mul_ne_zero
    ((hgap x h).trans_ne (sub_ne_zero.mpr (hneq x h))) (hj x h))
  induction w generalizing x with
  | nil =>
    change (a x-b x)⁻¹=E x (jac p)/E x (divisor p)^(1+2*0)
    rw [hM,hgap x hx]
    simp [hj x hx,div_eq_mul_inv]
  | cons i w ih =>
    let e := 1+2*w.length
    let N := jet p w
    let M := divisor p
    have hnear := (coordLine_tendsto x i).eventually (hU.mem_nhds hx)
    have he := hnear.mono fun t ht => ih (coordLine x i t) ht
    have hcurve (P : PairPoly (Fin n) ℂ) := pair_deriv p P a b x i
      (ha.differentiableAt (hU.mem_nhds hx)) (Filter.mem_of_superset (hU.mem_nhds hx) (fun z hz => hra z hz)) (hsa x hx)
      (hb.differentiableAt (hU.mem_nhds hx)) (Filter.mem_of_superset (hU.mem_nhds hx) (fun z hz => hrb z hz)) (hsb x hx)
    have hN := hcurve N
    have hD := hcurve M
    have hd := ((hN.div (hD.fun_pow e) (by simpa using pow_ne_zero e (hMne x hx))).congr_of_eventuallyEq he).deriv
    change deriv (fun t => mixed w _ (coordLine x i t)) 0=_
    rw [hd]
    simp only [coordLine_zero,List.length_cons,jet,pairAt,map_mul,map_sub,map_nsmul]
    have hh := (clear_step (E x gap) (E x (jac p)) (E x N) (E x (Jets.tangent p i N))
      (E x M) (E x (Jets.tangent p i M)) e (by rw [hgap x hx]; exact sub_ne_zero.mpr (hneq x hx))
      (hj x hx) (hM x)).symm
    simpa only [nsmul_eq_mul,e,show 1+2*(w.length+1)=1+2*w.length+2 by omega,N,M,E,pairAt,mul_assoc] using hh

#print axioms eval_jet
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open SpectralJets MvPolynomial Filter Set Topology
variable {n : ℕ}

theorem padded_self (p : MvPolynomial (Option (Fin n)) ℂ) (K : ℕ) (w : List (Fin n)) (u : ℂ) (x : (Fin n → ℂ)) :
    pairAt (padded p K w) u u x=0 := by
  simp only [pairAt,padded,gap,map_mul,map_sub,eval_X,Option.elim_some,Option.elim_none,sub_self,zero_mul]

/-- Every row acquires the same nonzero column multiplier independent of its order. -/
theorem padded_response (p : MvPolynomial (Option (Fin n)) ℂ) (a b : (Fin n → ℂ)→ℂ)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (hra : ∀ x∈U, onRoot p a x=0) (hrb : ∀ x∈U, onRoot p b x=0)
    (hsa : ∀ x∈U, onRoot (pderiv none p) a x≠0) (hsb : ∀ x∈U, onRoot (pderiv none p) b x≠0)
    (hneq : ∀ x∈U, a x≠b x) {K : ℕ} (w : List (Fin n)) (hw : w.length≤K) (x : (Fin n → ℂ)) (hx : x∈U) :
    let u := a x
    let v := b x
    let d := (u-v)*(pairAt (divisor p) u v x)^(1+2*K)
    d≠0 ∧ pairAt (padded p K w) u v x=mixed w (fun y => (a y-b y)⁻¹) x*d := by
  intro u v d
  let M := pairAt (divisor p) u v x
  have hgap : pairAt gap u v x=u-v := by simp only [gap,pairAt,map_sub,eval_X]; rfl
  have hg := sub_ne_zero.mpr (hneq x hx)
  have hj : pairAt (jac p) u v x≠0 := (at_jac p a b x).trans_ne (mul_ne_zero (hsa x hx) (hsb x hx))
  have hM : M≠0 := by
    have hM₀ : M=pairAt gap u v x*pairAt (jac p) u v x := map_mul _ _ _
    rw [hM₀,hgap]; exact mul_ne_zero hg hj
  refine ⟨mul_ne_zero hg (pow_ne_zero _ hM),?_⟩
  rw [eval_jet p a b hU ha hb hra hrb hsa hsb hneq w x hx]
  have hs : pairAt (padded p K w) u v x=(pairAt gap u v x*pairAt (jet p w) u v x)*M^(2*(K-w.length)) := by
    simp only [padded,pairAt,map_mul,map_pow,M]
  rw [hs]
  change (pairAt gap u v x*pairAt (jet p w) u v x)*M^(2*(K-w.length))=
    pairAt (jet p w) u v x / M^(1+2*w.length)*((u-v)*M^(1+2*K))
  rw [hgap,show 1+2*K=1+2*w.length+2*(K-w.length) by omega,pow_add]
  field_simp [hM]
  ring

#print axioms padded_response
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
