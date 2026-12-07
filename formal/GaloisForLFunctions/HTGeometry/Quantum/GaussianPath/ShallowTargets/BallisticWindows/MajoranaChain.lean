import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.ConjugationTaylor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.FrontierWord
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.BallisticWindows.PathWave

/-!
# The chain of bonds moves a Pauli matrix as a wave on a path

Let f_0, …, f_L be pairwise anticommuting elements of a C*-algebra with
f_k² = 1, and a = ∑_{j<L} f_j f_{j+1}. The bracket B y = y a - a y maps the
span of the f_k into itself,

  B (∑ v_k f_k) = ∑ 2 (v_{k-1} - v_{k+1}) f_k,

so e^{-ta} f_0 e^{ta} = ∑ c_k(2t) f_k with c the wave on the path started at 0.
Moreover (∑ v_k f_k)² = ∑ v_k², and if q² = 1 commutes with f_k for k ≤ r and
anticommutes with f_k for k > r then [∑ v_k f_k, q] = 2 (∑_{k>r} v_k f_k) q, of
norm at least 2 (∑_{k>r} v_k²)^(1/2).

For distinct sites x_0, …, x_{R+1} of a register the frontier words
f_k = σ²_{x_0} ⋯ σ²_{x_{k-1}} σ⁰_{x_k} are such a family, with
∑_{j ≤ R} f_j f_{j+1} = -i ∑_{j ≤ R} σ¹_{x_j} σ⁰_{x_{j+1}}, and q = σ⁰_{x_m} is a
detector at r = m. Hence under the chain of bonds the commutator of the
evolved σ⁰_{x_0} with σ⁰_{x_m} has squared norm at least 4 ∑_{k>m} c_k(2t)².
-/

open NormedSpace Finset
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open LocalPatches SpanningDensity.BondTransfer
open private transport_deriv from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.RelativeRemainder
noncomputable section

/-- Reindexing of the bracket of a combination: the bonds j and j+1 feed the
coefficient of the site k = j+1 and k = j. -/
theorem sum_hop_reindex {E : Type*} [AddCommGroup E] [Module ℝ E] (g : ℕ → E) (v : ℕ → ℝ)
    (L : ℕ) :
    ∑ j ∈ range L, ((2*v j) • g (j+1)-(2*v (j+1)) • g j)=
      ∑ k ∈ range (L+1), (2*hop v k) • g k+(2*v (L+1)) • g L := by
  induction L with
  | zero =>
    rw [sum_range_zero,sum_range_one,←add_smul]
    change 0=(2*(-v 1)+2*v 1) • g 0
    rw [show 2*(-v 1)+2*v 1=(0:ℝ) by ring,zero_smul]
  | succ L ih =>
    rw [sum_range_succ (fun j => (2*v j) • g (j+1)-(2*v (j+1)) • g j) L,ih,
      sum_range_succ (fun k => (2*hop v k) • g k) (L+1)]
    change ∑ k ∈ range (L+1), (2*hop v k) • g k+(2*v (L+1)) • g L+
      ((2*v L) • g (L+1)-(2*v (L+1)) • g L)=
        ∑ k ∈ range (L+1), (2*hop v k) • g k+(2*(v L-v (L+2))) • g (L+1)+(2*v (L+2)) • g (L+1)
    have e : (2*v L) • g (L+1)=(2*(v L-v (L+2))) • g (L+1)+(2*v (L+2)) • g (L+1) := by
      rw [←add_smul]
      congr 1
      ring
    rw [e]
    abel

section Abstract
variable {A : Type*} [CStarAlgebra A]

/-- Pairwise anticommuting reflections f_0, …, f_L. -/
structure IsMajoranaFamily (L : ℕ) (f : ℕ → A) : Prop where
  sq : ∀ k, k ≤ L → f k*f k=1
  anti : ∀ k l, k ≤ L → l ≤ L → k ≠ l → f k*f l= -(f l*f k)

/-- The hopping generator ∑_{j<L} f_j f_{j+1}. -/
def hopGen (L : ℕ) (f : ℕ → A) : A := ∑ j ∈ range L, f j*f (j+1)

/-- The combination ∑_{k ≤ L} v_k f_k. -/
def combo (L : ℕ) (f : ℕ → A) (v : ℕ → ℝ) : A := ∑ k ∈ range (L+1), v k • f k

theorem bracket_sum_smul (a : A) (S : Finset ℕ) (u : ℕ → ℝ) (y : ℕ → A) :
    bracketStep a (∑ k ∈ S, u k • y k)=∑ k ∈ S, u k • bracketStep a (y k) := by
  rw [bracketStep,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [bracketStep,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem transported_sum_smul (a : A) (s : ℝ) (S : Finset ℕ) (u : ℕ → ℝ) (y : ℕ → A) :
    transported a s (∑ k ∈ S, u k • y k)=∑ k ∈ S, u k • transported a s (y k) := by
  rw [transported,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [transported,mul_smul_comm,smul_mul_assoc]

theorem bracket_hopGen (L : ℕ) (f : ℕ → A) (y : A) :
    bracketStep (hopGen L f) y=∑ j ∈ range L, bracketStep (f j*f (j+1)) y := by
  rw [bracketStep,hopGen,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  rfl

namespace IsMajoranaFamily
variable {L : ℕ} {f : ℕ → A} (hf : IsMajoranaFamily L f)
include hf

/-- One bond moves the coefficients of its two ends. -/
theorem bracket_bond {j : ℕ} (hj : j < L) (v : ℕ → ℝ) :
    bracketStep (f j*f (j+1)) (combo L f v)=(2*v j) • f (j+1)-(2*v (j+1)) • f j := by
  have key : ∀ k ∈ range (L+1), v k • bracketStep (f j*f (j+1)) (f k)=
      (if k=j then (2*v k) • f (j+1) else 0)+(if k=j+1 then (-(2*v k)) • f j else 0) := by
    intro k hk
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [bracketStep]
    by_cases h1 : k=j
    · subst h1
      rw [if_pos rfl,if_neg (by omega),add_zero]
      have e : f k*(f k*f (k+1))-f k*f (k+1)*f k=(2:ℝ) • f (k+1) := by
        rw [←mul_assoc (f k) (f k),hf.sq k hkL,one_mul,mul_assoc (f k) (f (k+1)) (f k),
          hf.anti (k+1) k (by omega) hkL (by omega),mul_neg,←mul_assoc,hf.sq k hkL,one_mul,
          sub_neg_eq_add,two_smul ℝ]
      rw [e,smul_smul,mul_comm]
    · by_cases h2 : k=j+1
      · subst h2
        rw [if_neg h1,if_pos rfl,zero_add]
        have e : f (j+1)*(f j*f (j+1))-f j*f (j+1)*f (j+1)=(-2:ℝ) • f j := by
          rw [←mul_assoc (f (j+1)) (f j),hf.anti (j+1) j hkL (by omega) (by omega),neg_mul,
            mul_assoc (f j) (f (j+1)) (f (j+1)),hf.sq (j+1) hkL,mul_one,neg_smul,two_smul ℝ]
          abel
        rw [e,smul_smul]
        congr 1
        ring
      · rw [if_neg h1,if_neg h2,add_zero]
        have e : f k*(f j*f (j+1))-f j*f (j+1)*f k=0 := by
          rw [←mul_assoc (f k) (f j),hf.anti k j hkL (by omega) h1,neg_mul,
            mul_assoc (f j) (f k),hf.anti k (j+1) hkL (by omega) h2,mul_neg,neg_neg,←mul_assoc,
            sub_self]
        rw [e,smul_zero]
  rw [combo,bracket_sum_smul,sum_congr rfl key,sum_add_distrib,sum_ite_eq',sum_ite_eq',
    if_pos (mem_range.mpr (by omega)),if_pos (mem_range.mpr (by omega)),neg_smul,
    sub_eq_add_neg]

/-- **The bracket acts on the coefficients as twice the hopping operator.** -/
theorem bracket_combo (v : ℕ → ℝ) (hv : v (L+1)=0) :
    bracketStep (hopGen L f) (combo L f v)=combo L f fun k => 2*hop v k := by
  rw [bracket_hopGen,sum_congr rfl fun j hj => hf.bracket_bond (mem_range.mp hj) v,
    sum_hop_reindex,hv,mul_zero,zero_smul,add_zero]
  rfl

/-- **The evolved head of the chain is the wave on the path.** -/
theorem transported_head {c : ℝ → ℕ → ℝ} (hc : IsPathWave L c) (t : ℝ) :
    transported (hopGen L f) t (f 0)=combo L f (c (2*t)) := by
  obtain ⟨a,ha⟩ : ∃ a : A, a=hopGen L f := ⟨_,rfl⟩
  rw [←ha]
  obtain ⟨Ψ,hΨ⟩ : ∃ Ψ : ℝ → A,
      Ψ=fun s => ∑ k ∈ range (L+1), c (s*(-2)+2*t) k • transported a s (f k) := ⟨_,rfl⟩
  have hd (s : ℝ) : HasDerivAt Ψ 0 s := by
    rw [hΨ]
    have hk : ∀ k ∈ range (L+1),
        HasDerivAt (fun r => c (r*(-2)+2*t) k • transported a r (f k))
          (c (s*(-2)+2*t) k • transported a s (bracketStep a (f k))+
            (hop (c (s*(-2)+2*t)) k*(-2)) • transported a s (f k)) s := fun k hk => by
      have h1 : HasDerivAt (fun r : ℝ => r*(-2)+2*t) (-2) s :=
        (hasDerivAt_mul_const (-2:ℝ)).add_const (2*t)
      have h2 : HasDerivAt (fun r => c (r*(-2)+2*t) k) (hop (c (s*(-2)+2*t)) k*(-2)) s :=
        HasDerivAt.comp (h₂ := fun r => c r k) (h := fun r : ℝ => r*(-2)+2*t) s
          (hc.deriv (s*(-2)+2*t) k (Nat.lt_succ_iff.mp (mem_range.mp hk))) h1
      exact h2.smul (transport_deriv a (f k) s)
    have h := HasDerivAt.fun_sum hk
    have e : ∑ k ∈ range (L+1), (c (s*(-2)+2*t) k • transported a s (bracketStep a (f k))+
        (hop (c (s*(-2)+2*t)) k*(-2)) • transported a s (f k))=0 := by
      obtain ⟨v,hv⟩ : ∃ v : ℕ → ℝ, v=c (s*(-2)+2*t) := ⟨_,rfl⟩
      rw [←hv]
      have hb := hf.bracket_combo v (by
        rw [hv]
        exact hc.far _ _ (Nat.lt_succ_self L))
      rw [combo,←ha] at hb
      rw [sum_add_distrib,←transported_sum_smul,←bracket_sum_smul,hb,combo,
        transported_sum_smul,←sum_add_distrib]
      refine sum_eq_zero fun k _ => ?_
      rw [←add_smul,show 2*hop v k+hop v k*(-2)=0 by ring,zero_smul]
    rwa [e] at h
  have hconst : Ψ t=Ψ 0 :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have h0 : Ψ 0=combo L f (c (2*t)) := by
    rw [hΨ,combo]
    refine sum_congr rfl fun k _ => ?_
    have e0 : transported a 0 (f k)=f k := by simp [transported]
    rw [e0,zero_mul,zero_add]
  have ht : Ψ t=transported a t (f 0) := by
    have hΨt : Ψ t=∑ k ∈ range (L+1), c (t*(-2)+2*t) k • transported a t (f k) := by rw [hΨ]
    rw [hΨt,show t*(-2)+2*t=0 by ring,sum_range_succ']
    have hz : ∑ k ∈ range L, c 0 (k+1) • transported a t (f (k+1))=0 :=
      sum_eq_zero fun k _ => by
        rw [hc.init (k+1),if_neg (Nat.succ_ne_zero k),zero_smul]
    rw [hz,zero_add,hc.init 0,if_pos rfl,one_smul]
  rw [←ht,hconst,h0]

theorem partial_anti (v : ℕ → ℝ) {M l : ℕ} (hMl : M ≤ l) (hl : l ≤ L) :
    (∑ k ∈ range M, v k • f k)*f l= -(f l*∑ k ∈ range M, v k • f k) := by
  rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hkM := mem_range.mp hk
  rw [smul_mul_assoc,hf.anti k l (by omega) hl (by omega),smul_neg,mul_smul_comm]

/-- **Square of a combination.** -/
theorem combo_sq (v : ℕ → ℝ) :
    combo L f v*combo L f v=(∑ k ∈ range (L+1), v k^2) • (1:A) := by
  have key : ∀ M, M ≤ L+1 → (∑ k ∈ range M, v k • f k)*(∑ k ∈ range M, v k • f k)=
      (∑ k ∈ range M, v k^2) • (1:A) := by
    intro M
    induction M with
    | zero =>
      intro _
      rw [sum_range_zero,sum_range_zero,mul_zero,zero_smul]
    | succ M ih =>
      intro hM
      have hML : M ≤ L := by omega
      obtain ⟨S,hS⟩ : ∃ S : A, S=∑ k ∈ range M, v k • f k := ⟨_,rfl⟩
      have hanti := hf.partial_anti v (le_refl M) hML
      have ih' := ih (by omega)
      rw [←hS] at hanti ih'
      rw [sum_range_succ (fun k => v k • f k) M,sum_range_succ (fun k => v k^2) M,←hS,add_smul,
        ←ih']
      have e1 : S*(v M • f M)= -((v M • f M)*S) := by
        rw [mul_smul_comm,hanti,smul_neg,smul_mul_assoc]
      have e2 : (v M • f M)*(v M • f M)=(v M^2) • (1:A) := by
        rw [smul_mul_assoc,mul_smul_comm,hf.sq M hML,smul_smul,pow_two]
      rw [add_mul,mul_add,mul_add,e1,e2]
      abel
  exact key (L+1) le_rfl

omit hf in
/-- **Commutator with a detector.** -/
theorem detector (v : ℕ → ℝ) {r : ℕ} {q : A} (hcomm : ∀ k, k ≤ L → k ≤ r → f k*q=q*f k)
    (hanti : ∀ k, k ≤ L → r < k → f k*q= -(q*f k)) :
    combo L f v*q-q*combo L f v=
      (2:ℝ) • (combo L f (fun k => if r < k then v k else 0)*q) := by
  simp only [combo]
  rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_mul,Finset.smul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkL : k ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hk)
  by_cases h : r < k
  · rw [if_pos h,smul_mul_assoc,mul_smul_comm,←smul_sub,hanti k hkL h,smul_comm]
    congr 1
    rw [two_smul ℝ]
    abel
  · rw [if_neg h,zero_smul,zero_mul,smul_zero,smul_mul_assoc,mul_smul_comm,
      hcomm k hkL (Nat.le_of_not_lt h),sub_self]

/-- **Signal at a detector.** -/
theorem detector_norm (v : ℕ → ℝ) {r : ℕ} {q : A} (hq : q*q=1) (hq1 : ‖q‖ ≤ 1)
    (hone : ‖(1:A)‖=1) (hcomm : ∀ k, k ≤ L → k ≤ r → f k*q=q*f k)
    (hanti : ∀ k, k ≤ L → r < k → f k*q= -(q*f k)) :
    4*∑ k ∈ range (L+1), (if r < k then v k^2 else 0) ≤ ‖combo L f v*q-q*combo L f v‖^2 := by
  obtain ⟨T,hT⟩ : ∃ T : A, T=combo L f (fun k => if r < k then v k else 0) := ⟨_,rfl⟩
  have hd := detector (L := L) (f := f) v hcomm hanti
  rw [←hT] at hd
  have hsq := hf.combo_sq (fun k => if r < k then v k else 0)
  rw [←hT] at hsq
  have hsum : ∑ k ∈ range (L+1), (if r < k then v k else 0)^2=
      ∑ k ∈ range (L+1), (if r < k then v k^2 else 0) := sum_congr rfl fun k _ => by
    by_cases h : r < k
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h]
      ring
  have hnn : 0 ≤ ∑ k ∈ range (L+1), (if r < k then v k^2 else 0) := sum_nonneg fun k _ => by
    by_cases h : r < k
    · rw [if_pos h]
      positivity
    · rw [if_neg h]
  have h1 : ∑ k ∈ range (L+1), (if r < k then v k^2 else 0) ≤ ‖T‖*‖T‖ := by
    have h := norm_mul_le T T
    rw [hsq,norm_smul,hone,mul_one,hsum,Real.norm_of_nonneg hnn] at h
    exact h
  have h2 : ‖T‖ ≤ ‖T*q‖ := by
    have h := norm_mul_le (T*q) q
    rw [mul_assoc,hq,mul_one] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hq1)
  rw [hd,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith only [h1,mul_self_le_mul_self (norm_nonneg T) h2]

end IsMajoranaFamily
end Abstract

section Chain
open Matrix UntouchedSites
open scoped Matrix.Norms.L2Operator

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance instCStarRegMajoranaChain (K : ℕ) : CStarAlgebra (Reg K) where
variable {K : ℕ}

/-- Different Pauli matrices of one site anticommute. -/
theorem spin_anti (v : Fin K) {a b : Fin 3} (hab : a ≠ b) :
    spin v a*spin v b= -(spin v b*spin v a) := by
  have hs : finitePauliConjugationSign (siteLabel v a) (siteLabel v b)= -1 := by
    unfold finitePauliConjugationSign
    rw [Finset.prod_eq_single v]
    · simp [siteLabel,boolPauliConjugationSign,hab]
    · intro w _ hw
      simp [siteLabel,hw,boolPauliConjugationSign]
    · simp
  have h : spin v a*spin v b*spin v a=(-1:ℂ) • spin v b := by
    rw [←hs]
    exact finitePauliMatrix_conj (siteLabel v a) (siteLabel v b)
  calc spin v a*spin v b=spin v a*spin v b*(spin v a*spin v a) := by rw [spin_sq,mul_one]
    _ = spin v a*spin v b*spin v a*spin v a := by rw [←mul_assoc]
    _ = -(spin v b*spin v a) := by rw [h,neg_one_smul,neg_mul]

theorem spin_zero_two (v : Fin K) : spin v 0*spin v 2=(-Complex.I) • spin v 1 := by
  have hb : spin v 2*spin v 0-spin v 0*spin v 2=(2*Complex.I) • spin v 1 := spin_bracket v 2
  rw [spin_anti v (show (2:Fin 3) ≠ 0 by decide),←neg_add',←two_smul ℂ] at hb
  have h' : (2:ℂ)⁻¹ • ((2:ℂ) • (spin v 0*spin v 2))=
      (2:ℂ)⁻¹ • (-((2*Complex.I) • spin v 1)) := by rw [←hb,neg_neg]
  rw [smul_smul,inv_mul_cancel₀ two_ne_zero,one_smul,←neg_smul,smul_smul] at h'
  rw [h',show (2:ℂ)⁻¹*(-(2*Complex.I))= -Complex.I by ring]

theorem spin_comm_same (v w : Fin K) (a : Fin 3) : Commute (spin v a) (spin w a) := by
  rcases eq_or_ne v w with rfl | h
  · exact Commute.refl _
  · exact spin_comm h a a

/-- The frontier words σ²_{x_0} ⋯ σ²_{x_{k-1}} σ⁰_{x_k}. -/
def frontier (x : ℕ → Fin K) (k : ℕ) : Reg K := prefixWord x k*spin (x k) 0

section Words
variable (x : ℕ → Fin K)

theorem prefix_comm_two (k j : ℕ) : Commute (prefixWord x k) (spin (x j) 2) := by
  induction k with
  | zero => exact Commute.one_left _
  | succ k ih =>
    change Commute (prefixWord x k*spin (x k) 2) (spin (x j) 2)
    exact ih.mul_left (spin_comm_same (x k) (x j) 2)

theorem prefix_comm_prefix (k l : ℕ) : Commute (prefixWord x k) (prefixWord x l) := by
  induction l with
  | zero => exact Commute.one_right _
  | succ l ih =>
    change Commute (prefixWord x k) (prefixWord x l*spin (x l) 2)
    exact ih.mul_right (prefix_comm_two x k l)

theorem prefix_sq (k : ℕ) : prefixWord x k*prefixWord x k=1 := by
  induction k with
  | zero => exact one_mul _
  | succ k ih =>
    have c := prefix_comm_two x k k
    change prefixWord x k*spin (x k) 2*(prefixWord x k*spin (x k) 2)=1
    calc prefixWord x k*spin (x k) 2*(prefixWord x k*spin (x k) 2)
        =prefixWord x k*(spin (x k) 2*prefixWord x k)*spin (x k) 2 := by simp only [mul_assoc]
      _ = prefixWord x k*(prefixWord x k*spin (x k) 2)*spin (x k) 2 := by rw [c.eq]
      _ = prefixWord x k*prefixWord x k*(spin (x k) 2*spin (x k) 2) := by simp only [mul_assoc]
      _ = 1 := by rw [ih,spin_sq,one_mul]

end Words

section Distinct
variable {x : ℕ → Fin K} {R : ℕ} (hx : ∀ i j, i ≤ R+1 → j ≤ R+1 → x i=x j → i=j)
include hx

theorem prefix_comm_spin {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ R+1) (a : Fin 3) :
    Commute (prefixWord x k) (spin (x j) a) :=
  mem_behind.mp (prefixWord_mem_behind hx k (by omega)) j a hkj hj

/-- The string of σ² over the first l sites anticommutes with σ⁰ at each of them. -/
theorem prefix_anti_zero : ∀ l, l ≤ R+1 → ∀ k, k < l →
    prefixWord x l*spin (x k) 0= -(spin (x k) 0*prefixWord x l)
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | l+1, hl, k, hk => by
    change prefixWord x l*spin (x l) 2*spin (x k) 0=
      -(spin (x k) 0*(prefixWord x l*spin (x l) 2))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · have ih := prefix_anti_zero l (by omega) k h
      have hne : x l ≠ x k := fun e => by
        have := hx l k (by omega) (by omega) e
        omega
      have c := spin_comm hne 2 0
      calc prefixWord x l*spin (x l) 2*spin (x k) 0
          =prefixWord x l*(spin (x l) 2*spin (x k) 0) := mul_assoc _ _ _
        _ = prefixWord x l*spin (x k) 0*spin (x l) 2 := by rw [c.eq,mul_assoc]
        _ = -(spin (x k) 0*(prefixWord x l*spin (x l) 2)) := by rw [ih,neg_mul,mul_assoc]
    · subst h
      have c := prefix_comm_spin hx (le_refl k) (by omega) 0
      calc prefixWord x k*spin (x k) 2*spin (x k) 0
          =prefixWord x k*(spin (x k) 2*spin (x k) 0) := mul_assoc _ _ _
        _ = -(prefixWord x k*spin (x k) 0*spin (x k) 2) := by
          rw [spin_anti (x k) (show (2:Fin 3) ≠ 0 by decide),mul_neg,mul_assoc]
        _ = -(spin (x k) 0*(prefixWord x k*spin (x k) 2)) := by rw [c.eq,mul_assoc]

theorem frontier_sq {k : ℕ} (hk : k ≤ R+1) : frontier x k*frontier x k=1 := by
  have c := prefix_comm_spin hx (le_refl k) hk 0
  unfold frontier
  calc prefixWord x k*spin (x k) 0*(prefixWord x k*spin (x k) 0)
      =prefixWord x k*(spin (x k) 0*prefixWord x k)*spin (x k) 0 := by simp only [mul_assoc]
    _ = prefixWord x k*(prefixWord x k*spin (x k) 0)*spin (x k) 0 := by rw [c.eq]
    _ = prefixWord x k*prefixWord x k*(spin (x k) 0*spin (x k) 0) := by simp only [mul_assoc]
    _ = 1 := by rw [prefix_sq,spin_sq,one_mul]

theorem frontier_anti_lt {k l : ℕ} (hkl : k < l) (hl : l ≤ R+1) :
    frontier x k*frontier x l= -(frontier x l*frontier x k) := by
  have hbc : spin (x k) 0*prefixWord x l= -(prefixWord x l*spin (x k) 0) := by
    rw [prefix_anti_zero hx l hl k hkl,neg_neg]
  have hac := prefix_comm_prefix x k l
  have had := prefix_comm_spin hx hkl.le hl 0
  have hne : x k ≠ x l := fun e => by
    have := hx k l (by omega) hl e
    omega
  have hbd := spin_comm hne 0 0
  unfold frontier
  obtain ⟨a,ha⟩ : ∃ a : Reg K, a=prefixWord x k := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b : Reg K, b=spin (x k) 0 := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c : Reg K, c=prefixWord x l := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d : Reg K, d=spin (x l) 0 := ⟨_,rfl⟩
  rw [←hb,←hc] at hbc
  rw [←ha,←hc] at hac
  rw [←ha,←hd] at had
  rw [←hb,←hd] at hbd
  rw [←ha,←hb,←hc,←hd]
  calc a*b*(c*d)=a*(b*c)*d := by simp only [mul_assoc]
    _ = -(a*c*(b*d)) := by
      rw [hbc]
      simp only [mul_neg,neg_mul,mul_assoc]
    _ = -(c*a*(d*b)) := by rw [hac.eq,hbd.eq]
    _ = -(c*(a*d)*b) := by simp only [mul_assoc]
    _ = -(c*(d*a)*b) := by rw [had.eq]
    _ = -(c*d*(a*b)) := by simp only [mul_assoc]

/-- **The frontier words are anticommuting reflections.** -/
theorem frontier_isMajorana : IsMajoranaFamily (R+1) (frontier x) where
  sq k hk := frontier_sq hx hk
  anti k l hk hl hkl := by
    rcases Nat.lt_or_gt_of_ne hkl with h | h
    · exact frontier_anti_lt hx h hl
    · rw [frontier_anti_lt hx h hk,neg_neg]

theorem frontier_bond {j : ℕ} (hj : j ≤ R) :
    frontier x j*frontier x (j+1)=(-Complex.I) • pathBond x j := by
  have c := prefix_comm_spin hx (le_refl j) (by omega) 0
  change prefixWord x j*spin (x j) 0*(prefixWord x j*spin (x j) 2*spin (x (j+1)) 0)=
    (-Complex.I) • (spin (x j) 1*spin (x (j+1)) 0)
  calc prefixWord x j*spin (x j) 0*(prefixWord x j*spin (x j) 2*spin (x (j+1)) 0)
      =prefixWord x j*(spin (x j) 0*prefixWord x j)*(spin (x j) 2*spin (x (j+1)) 0) := by
        simp only [mul_assoc]
    _ = prefixWord x j*prefixWord x j*(spin (x j) 0*spin (x j) 2)*spin (x (j+1)) 0 := by
        rw [←c.eq]
        simp only [mul_assoc]
    _ = (-Complex.I) • (spin (x j) 1*spin (x (j+1)) 0) := by
        rw [prefix_sq,one_mul,spin_zero_two,smul_mul_assoc]

/-- The hopping generator of the frontier words is the chain of bonds. -/
theorem hopGen_frontier : hopGen (R+1) (frontier x)=(-Complex.I) • pathChain x R := by
  rw [hopGen,pathChain,Finset.smul_sum]
  exact sum_congr rfl fun j hj => frontier_bond hx (by
    have := mem_range.mp hj
    omega)

theorem frontier_comm_detector {k m : ℕ} (hk : k ≤ m) (hm : m ≤ R+1) :
    frontier x k*spin (x m) 0=spin (x m) 0*frontier x k :=
  ((prefix_comm_spin hx hk hm 0).mul_left (spin_comm_same (x k) (x m) 0)).eq

theorem frontier_anti_detector {k m : ℕ} (hmk : m < k) (hk : k ≤ R+1) :
    frontier x k*spin (x m) 0= -(spin (x m) 0*frontier x k) := by
  have h1 := prefix_anti_zero hx k hk m hmk
  have hne : x k ≠ x m := fun e => by
    have := hx k m hk (by omega) e
    omega
  have c2 := spin_comm hne 0 0
  unfold frontier
  calc prefixWord x k*spin (x k) 0*spin (x m) 0
      =prefixWord x k*spin (x m) 0*spin (x k) 0 := by rw [mul_assoc,c2.eq,←mul_assoc]
    _ = -(spin (x m) 0*(prefixWord x k*spin (x k) 0)) := by rw [h1,neg_mul,mul_assoc]

/-- **Exact evolution under the chain of bonds.** -/
theorem pathChain_flow {c : ℝ → ℕ → ℝ} (hc : IsPathWave (R+1) c) (t : ℝ) :
    transported ((-Complex.I) • pathChain x R) t (spin (x 0) 0)=
      combo (R+1) (frontier x) (c (2*t)) := by
  have h := (frontier_isMajorana hx).transported_head hc t
  rw [hopGen_frontier hx] at h
  have e : frontier x 0=spin (x 0) 0 := one_mul _
  rw [e] at h
  exact h

/-- **Signal of the chain of bonds at the site x_m.** -/
theorem pathChain_signal {c : ℝ → ℕ → ℝ} (hc : IsPathWave (R+1) c) {m : ℕ} (hm : m ≤ R+1)
    (t : ℝ) :
    4*∑ k ∈ range (R+1+1), (if m < k then c (2*t) k^2 else 0) ≤
      ‖transported ((-Complex.I) • pathChain x R) t (spin (x 0) 0)*spin (x m) 0-
        spin (x m) 0*transported ((-Complex.I) • pathChain x R) t (spin (x 0) 0)‖^2 := by
  rw [pathChain_flow hx hc t]
  exact (frontier_isMajorana hx).detector_norm (c (2*t)) (spin_sq _ _)
    (CStarRing.norm_of_mem_unitary (spin_mem_unitary _ _)).le
    (CStarRing.norm_of_mem_unitary (one_mem _))
    (fun k _ hkm => frontier_comm_detector hx hkm hm)
    (fun k hk hmk => frontier_anti_detector hx hmk hk)

end Distinct
end Chain

#print axioms IsMajoranaFamily.transported_head
#print axioms pathChain_signal
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
