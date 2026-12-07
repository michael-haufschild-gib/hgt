import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.LocalMass

/-!
# Energy rotation up to distance √2

For a self-adjoint H, a unitary V and a phase z put ρ = ‖exp(-itH) - zV‖ and
B = V H V*. At every date t,

  4 (1 - ρ²/2) ‖H - B‖² ≤ π² ‖[H,B]‖.

Mechanism. Let G = exp(-isH) and P = zV. The echo G exp(isB) satisfies
G exp(isB) + 1 = (G P + P G) P* exp(isB). For every vector ξ the two vectors
G P ξ and P G ξ lie within ρ‖ξ‖ of G exp(-itH) ξ, so their sum has norm at
least (2 - ρ²)‖ξ‖: the echo plus one is bounded below by 2 - ρ². At
s = π/‖H - B‖ the flow of H - B has approximate eigenvectors with eigenvalue
-1, and the echo differs from that flow by at most s²‖[H,B]‖/2.

The threshold √2 is attained: at the date zero every Pauli word is at
distance exactly √2 for the phase i.
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SparseWords
open EnergyRotation UntouchedSites.ErrorLaw
noncomputable section
open private flow_add flow_split from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.EnergyRotation.PhysicalEcho

private abbrev Reg (n : ℕ) := Matrix (Fin n → Bool) (Fin n → Bool) ℂ
private abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)

/-- A matrix acting on vectors; its operator norm is the matrix norm. -/
private abbrev act {n : ℕ} (A : Reg n) : Vec n →L[ℂ] Vec n :=
  Matrix.toEuclideanCLM (n:=Fin n → Bool) (𝕜:=ℂ) A

private theorem act_mul {n : ℕ} (A B : Reg n) (x : Vec n) : act (A*B) x=act A (act B x) := by
  change Matrix.toEuclideanCLM (n:=Fin n → Bool) (𝕜:=ℂ) (A*B) x=_
  rw [map_mul]
  rfl

private theorem act_one {n : ℕ} (x : Vec n) : act (1 : Reg n) x=x := by
  change Matrix.toEuclideanCLM (n:=Fin n → Bool) (𝕜:=ℂ) 1 x=_
  rw [map_one]
  rfl

private theorem act_add {n : ℕ} (A B : Reg n) (x : Vec n) : act (A+B) x=act A x+act B x := by
  change Matrix.toEuclideanCLM (n:=Fin n → Bool) (𝕜:=ℂ) (A+B) x=_
  rw [map_add]
  rfl

private theorem act_sub {n : ℕ} (A B : Reg n) (x : Vec n) : act (A-B) x=act A x-act B x := by
  change Matrix.toEuclideanCLM (n:=Fin n → Bool) (𝕜:=ℂ) (A-B) x=_
  rw [map_sub]
  rfl

private theorem norm_act_le {n : ℕ} (A : Reg n) (x : Vec n) : ‖act A x‖ ≤ ‖A‖*‖x‖ :=
  (act A).le_opNorm x

private theorem norm_act_unitary {n : ℕ} {U : Reg n} (hU : U ∈ unitary (Reg n)) (x : Vec n) :
    ‖act U x‖=‖x‖ := by
  apply le_antisymm
  · have h := norm_act_le U x
    rwa [CStarRing.norm_of_mem_unitary hU,one_mul] at h
  · have h := norm_act_le (star U) (act U x)
    rwa [←act_mul,Unitary.star_mul_self_of_mem hU,act_one,
      CStarRing.norm_of_mem_unitary (Unitary.star_mem hU),one_mul] at h

/-- Two vectors of length m within ρm of a third vector of length m have a
sum of length at least (2-ρ²)m. -/
private theorem near_common_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e x y : E) {m ρ : ℝ} (hm : 0 ≤ m) (he : ‖e‖=m) (hx : ‖x‖=m) (hy : ‖y‖=m)
    (h1 : ‖x-e‖ ≤ ρ*m) (h2 : ‖y-e‖ ≤ ρ*m) : (2-ρ^2)*m ≤ ‖x+y‖ := by
  rcases hm.eq_or_lt with h0|h0
  · rw [←h0,mul_zero]
    exact norm_nonneg _
  have e1 := norm_sub_sq (𝕜:=ℂ) x e
  have e2 := norm_sub_sq (𝕜:=ℂ) y e
  have s1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hsum := re_inner_le_norm (𝕜:=ℂ) (x+y) e
  rw [inner_add_left,map_add,he] at hsum
  rw [hx,he] at e1
  rw [hy,he] at e2
  have key : (2-ρ^2)*m*m ≤ ‖x+y‖*m := by nlinarith only [e1,e2,s1,s2,hsum]
  exact le_of_mul_le_mul_right key h0

/-- An isometry at distance 2 from the identity has approximate eigenvectors
with eigenvalue -1 (parallelogram law). -/
private theorem exists_near_antipode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Y : E →L[ℂ] E) (hY : ∀ x, ‖Y x‖=‖x‖) (h : 2 ≤ ‖Y-1‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, x ≠ 0 ∧ ‖Y x+x‖ ≤ ε*‖x‖ := by
  obtain ⟨η,hη,hη1,hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 4*η ≤ ε^2 :=
    ⟨min (ε^2/4) 1,lt_min (by positivity) one_pos,min_le_right _ _,by
      linarith only [min_le_left (ε^2/4) 1]⟩
  obtain ⟨x,hx⟩ := (Y-1).exists_mul_lt_of_lt_opNorm (by linarith only [hη1] : (0:ℝ) ≤ 2-η)
    (by linarith only [hη,h] : 2-η < ‖Y-1‖)
  have hx' : (2-η)*‖x‖ < ‖Y x-x‖ := hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx'
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hp := parallelogram_law_with_norm ℂ (Y x) x
  rw [hY x] at hp
  have hd := pow_lt_pow_left₀ hx' (mul_nonneg (by linarith only [hη1]) hxn.le) two_ne_zero
  have t1 := mul_le_mul_of_nonneg_right hηε (sq_nonneg ‖x‖)
  have t2 := mul_nonneg (sq_nonneg η) (sq_nonneg ‖x‖)
  have hsq : ‖Y x+x‖^2 ≤ (ε*‖x‖)^2 := by nlinarith only [hp,hd,t1,t2]
  exact ⟨x,hx0,le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hε.le hxn.le) hsq⟩

/-- If U commutes with G, the anticommutator of G with a unitary P is
bounded below by 2-‖U-P‖². -/
private theorem anticommutator_lower {n : ℕ} {G P U : Reg n} (hG : G ∈ unitary (Reg n))
    (hP : P ∈ unitary (Reg n)) (hU : U ∈ unitary (Reg n)) (hc : G*U=U*G) (ξ : Vec n) :
    (2-‖U-P‖^2)*‖ξ‖ ≤ ‖act (G*P+P*G) ξ‖ := by
  have he : ‖act (G*U) ξ‖=‖ξ‖ := norm_act_unitary (mul_mem hG hU) ξ
  have hx : ‖act (G*P) ξ‖=‖ξ‖ := norm_act_unitary (mul_mem hG hP) ξ
  have hy : ‖act (P*G) ξ‖=‖ξ‖ := norm_act_unitary (mul_mem hP hG) ξ
  have h1 : ‖act (G*P) ξ-act (G*U) ξ‖ ≤ ‖U-P‖*‖ξ‖ := by
    rw [←act_sub,←mul_sub,act_mul,norm_act_unitary hG,norm_sub_rev U P]
    exact norm_act_le (P-U) ξ
  have h2 : ‖act (P*G) ξ-act (G*U) ξ‖ ≤ ‖U-P‖*‖ξ‖ := by
    rw [hc,←act_sub,←sub_mul,act_mul,norm_sub_rev U P]
    exact (norm_act_le (P-U) _).trans_eq (by rw [norm_act_unitary hG])
  have h := near_common_sum (act (G*U) ξ) (act (G*P) ξ) (act (P*G) ξ) (norm_nonneg ξ)
    he hx hy h1 h2
  rwa [←act_add] at h

private theorem phase_smul_unitary {n : ℕ} {V : Reg n} (hV : V ∈ unitary (Reg n)) {z : ℂ}
    (hz : ‖z‖=1) : z • V ∈ unitary (Reg n) := by
  have h1 : star z*z=1 := by
    rw [Complex.star_def,Complex.conj_mul',hz]
    norm_num
  have h2 : z*star z=1 := (mul_comm _ _).trans h1
  refine Unitary.mem_iff.mpr ⟨?_,?_⟩
  · rw [star_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h1,one_smul,
      Unitary.star_mul_self_of_mem hV]
  · rw [star_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h2,one_smul,
      Unitary.mul_star_self_of_mem hV]

/-- Let the echo G R plus one factor through the anticommutator of G with a
unitary P, let U commute with G, and let Y be a unitary at distance 2 from
the identity. Then the echo is at least 2-‖U-P‖² away from Y. -/
private theorem echo_lower {n : ℕ} {G R P U Y : Reg n} (hG : G ∈ unitary (Reg n))
    (hR : R ∈ unitary (Reg n)) (hP : P ∈ unitary (Reg n)) (hU : U ∈ unitary (Reg n))
    (hY : Y ∈ unitary (Reg n)) (hc : G*U=U*G) (hfac : G*R+1=(G*P+P*G)*(star P*R))
    (hpeak : 2 ≤ ‖Y-1‖) : 2-‖U-P‖^2 ≤ ‖G*R-Y‖ := by
  have hpeak' : 2 ≤ ‖act Y-1‖ := by
    have e : ‖act Y-1‖=‖Y-1‖ := by
      rw [←Matrix.l2_opNorm_toEuclideanCLM (Y-1),map_sub,map_one]
    rw [e]
    exact hpeak
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨φ,hφ0,hφ⟩ := exists_near_antipode (act Y) (norm_act_unitary hY) hpeak' hε
  have hφn : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
  have hξ : ‖act (star P*R) φ‖=‖φ‖ :=
    norm_act_unitary (mul_mem (Unitary.star_mem hP) hR) φ
  have hlow := anticommutator_lower hG hP hU hc (act (star P*R) φ)
  have hsplit : act (G*P+P*G) (act (star P*R) φ)=act (G*R-Y) φ+(act Y φ+φ) := by
    rw [←act_mul,←hfac,act_add,act_one,act_sub]
    abel
  rw [hsplit,hξ] at hlow
  have h1 := norm_add_le (act (G*R-Y) φ) (act Y φ+φ)
  have h2 := norm_act_le (G*R-Y) φ
  have key : (2-‖U-P‖^2)*‖φ‖ ≤ (‖G*R-Y‖+ε)*‖φ‖ := by
    linarith only [hlow,h1,h2,hφ]
  exact le_of_mul_le_mul_right key hφn

private theorem price_of_echo {N a c : ℝ} (hN : 0 < N) (h : 2-a ≤ (π/N)^2/2*c) :
    4*(1-a/2)*N^2 ≤ π^2*c := by
  have h5 := mul_le_mul_of_nonneg_right h (sq_nonneg N)
  have e5 : (π/N)^2/2*c*N^2=π^2/2*c := by
    rw [div_pow]
    field_simp
  rw [e5] at h5
  linarith only [h5]

/-- Energy rotation with the sharp threshold: a unitary V at distance ρ from
the evolution at any date, up to a phase, changes the Hamiltonian by an
amount controlled by the commutator, with the factor 1-ρ²/2. -/
theorem energy_rotation_sqrt_two {n : ℕ} (H : selfAdjoint (Reg n))
    (V : unitaryGroup (Fin n → Bool) ℂ) (t : ℝ) (z : ℂ) (hz : ‖z‖=1) :
    let B := V.val*H.val*star V.val
    4*(1-‖unitaryEvolution H.val t-z • V.val‖^2/2)*‖H.val-B‖^2 ≤ π^2*‖H.val*B-B*H.val‖ := by
  intro B
  have hB : IsSelfAdjoint B := by
    dsimp only [IsSelfAdjoint,B]; rw [star_mul,star_mul,star_star,H.2.star_eq,mul_assoc]
  let A : selfAdjoint (Reg n) := ⟨H.val-B,H.2.sub hB⟩
  by_cases hN : ‖A.val‖=0
  · change _*‖A.val‖^2 ≤ _
    rw [hN,zero_pow (by decide),mul_zero]
    positivity
  have hpos := lt_of_le_of_ne (norm_nonneg A.val) (Ne.symm hN)
  let s := π/‖A.val‖
  let G := unitaryEvolution H.val s
  let R := unitaryEvolution B (-s)
  let Y := unitaryEvolution A.val s
  let P := z • V.val
  let Ut := unitaryEvolution H.val t
  have hG : G ∈ unitary (Reg n) := unitaryEvolution_mem_unitary H.2 s
  have hR : R ∈ unitary (Reg n) := unitaryEvolution_mem_unitary hB (-s)
  have hY : Y ∈ unitary (Reg n) := unitaryEvolution_mem_unitary A.2 s
  have hUt : Ut ∈ unitary (Reg n) := unitaryEvolution_mem_unitary H.2 t
  have hP : P ∈ unitary (Reg n) := phase_smul_unitary V.property hz
  have hcomm : G*Ut=Ut*G := (flow_add H s t).trans (by rw [add_comm,←flow_add])
  have hcan : unitaryEvolution B s*R=1 := by
    have h : unitaryEvolution B s*unitaryEvolution B (-s)=1 := by
      simpa only [add_neg_cancel,unitaryEvolution,zero_smul,NormedSpace.exp_zero] using
        flow_add ⟨B,hB⟩ s (-s)
    exact h
  -- the flow of B is the conjugated flow of H
  have hconj : unitaryEvolution B s=V.val*G*star V.val := by
    have hu : IsUnit V.val := ⟨⟨V.val,star V.val,V.property.2,V.property.1⟩,rfl⟩
    have hinv := inv_eq_star_of_mem_unitary V.property
    change unitaryEvolution (V.val*H.val*star V.val) s=_
    rw [←hinv,unitaryEvolution_conj V.val H.val hu s]
  have hzz : z*star z=1 := by
    rw [Complex.star_def,Complex.mul_conj',hz]
    norm_num
  have hPG : P*G*star P=unitaryEvolution B s := by
    rw [hconj]
    dsimp only [P]
    rw [star_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hzz,one_smul]
  -- the echo plus one factors through the anticommutator of G and P
  have hfac : G*R+1=(G*P+P*G)*(star P*R) := by
    have h : (G*P+P*G)*(star P*R)=G*(P*star P)*R+P*G*star P*R := by noncomm_ring
    rw [h,Unitary.mul_star_self_of_mem hP,mul_one,hPG,hcan]
  have herr : ‖G*R-Y‖ ≤ s^2/2*‖H.val*B-B*H.val‖ :=
    flow_split H.val B H.2 hB s (div_pos pi_pos hpos).le
  have hecho := echo_lower hG hR hP hUt hY hcomm hfac (spectral_peak A hpos)
  exact price_of_echo hpos (hecho.trans herr)

variable {n : ℕ}

/-- A Pauli word at squared distance 2(1-δ) from the orbit gives the energy
rotation inequality with factor δ. -/
theorem rotation_of_fit_sq (u : PathShell n) (Q : Fin (n+2) → Option (Fin 3)) (t : ℝ) (z : ℂ)
    (hz : ‖z‖=1) {δ : ℝ}
    (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖^2 ≤ 2*(1-δ)) :
    4*δ*‖pathHamiltonian u-pathHamiltonian (flipShell Q u)‖^2 ≤
      π^2*‖pathHamiltonian u*pathHamiltonian (flipShell Q u)-
        pathHamiltonian (flipShell Q u)*pathHamiltonian u‖ := by
  have h : 4*(1-‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖^2/2)*
      ‖pathHamiltonian u-finitePauliMatrix Q*pathHamiltonian u*star (finitePauliMatrix Q)‖^2 ≤
      π^2*‖pathHamiltonian u*(finitePauliMatrix Q*pathHamiltonian u*star (finitePauliMatrix Q))-
        finitePauliMatrix Q*pathHamiltonian u*star (finitePauliMatrix Q)*pathHamiltonian u‖ :=
    energy_rotation_sqrt_two ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      ⟨finitePauliMatrix Q,finitePauliMatrix_mem_unitary Q⟩ t z hz
  rw [conj_shell] at h
  exact (mul_le_mul_of_nonneg_right (by linarith only [hfit]) (sq_nonneg _)).trans h

/-- At every date, a Pauli word at squared distance 2(1-δ) from the orbit
reverses a total transverse field of order (β·support/δ)^(1/2). -/
theorem pauli_transverse_sqrt_two (u : PathShell n) (Q : Fin (n+2) → Option (Fin 3)) (t : ℝ)
    (z : ℂ) (hz : ‖z‖=1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖^2 ≤ 2*(1-δ))
    (S : Finset (Fin (n+2))) (j : Fin (n+2) → Fin 3)
    (ha : ∀ s ∈ S, Q s ≠ none ∧ Q s ≠ some (j s)) {β : ℝ} (hβ : ∀ l, (u l)^2 ≤ β) :
    2*δ*(∑ s ∈ S, |u (.inl (s,j s))|)^2 ≤ 441*π^2*β*(labelSupport Q).card :=
  transverse_of_rotation_local u Q S j ha hβ hδ (rotation_of_fit_sq u Q t z hz hfit)

/-- At every date, the support of a Pauli word at squared distance 2(1-δ)
from the orbit is at most twice the number of weak sites plus 441π²β/(δr²). -/
theorem pauli_support_sqrt_two (u : PathShell n) (Q : Fin (n+2) → Option (Fin 3)) (t : ℝ)
    (z : ℂ) (hz : ‖z‖=1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖^2 ≤ 2*(1-δ))
    {β : ℝ} (hβ : ∀ l, (u l)^2 ≤ β) {r : ℝ} (hr : 0 ≤ r) :
    2*δ*r^2*((labelSupport Q).card-2*(weakSites u r).card) ≤ 882*π^2*β :=
  support_of_rotation u Q hβ hδ (rotation_of_fit_sq u Q t z hz hfit) hr

/-- The threshold is attained: at the date zero every Pauli word is at
distance exactly √2 for the phase i. -/
theorem norm_evolution_zero_sub_pauli_sq (u : PathShell n) (Q : Fin (n+2) → Option (Fin 3)) :
    ‖unitaryEvolution (pathHamiltonian u) 0-Complex.I • finitePauliMatrix Q‖^2=2 := by
  have h0 : unitaryEvolution (pathHamiltonian u) 0=1 := by
    simp only [unitaryEvolution,zero_smul,NormedSpace.exp_zero]
  have hQ := finitePauliMatrix_mul_self Q
  have hstar : star (finitePauliMatrix Q)=finitePauliMatrix Q := by
    have hu := Unitary.star_mul_self_of_mem (finitePauliMatrix_mem_unitary Q)
    calc star (finitePauliMatrix Q)
        = star (finitePauliMatrix Q)*(finitePauliMatrix Q*finitePauliMatrix Q) := by
          rw [hQ,mul_one]
      _ = finitePauliMatrix Q := by rw [←mul_assoc,hu,one_mul]
  have hb : (Complex.I • finitePauliMatrix Q)*(Complex.I • finitePauliMatrix Q)= -1 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hQ,Complex.I_mul_I,neg_smul,one_smul]
  have he : star (1-Complex.I • finitePauliMatrix Q)*(1-Complex.I • finitePauliMatrix Q)=
      (2:ℂ) • 1 := by
    rw [star_sub,star_one,star_smul,hstar,Complex.star_def,Complex.conj_I,neg_smul]
    generalize Complex.I • finitePauliMatrix Q=b at hb ⊢
    calc (1- -b)*(1-b)=1-b*b := by noncomm_ring
      _ = (2:ℂ) • 1 := by rw [hb,sub_neg_eq_add,two_smul]
  rw [h0,sq,←CStarRing.norm_star_mul_self,he,norm_smul,CStarRing.norm_one,mul_one]
  simp

#print axioms energy_rotation_sqrt_two
#print axioms pauli_support_sqrt_two
#print axioms norm_evolution_zero_sub_pauli_sq
end
end GaloisForLFunctions.HTGeometry.SparseWords
