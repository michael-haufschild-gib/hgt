import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.MatchgateRankThreeEscape
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.TuranNazarovChoiBounds
import GaloisForLFunctions.HTGeometry.HaferkampLiftedPauliTransport
import GaloisForLFunctions.HTGeometry.ProductCliffordLabelAction
import GaloisForLFunctions.HTGeometry.PauliParseval
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.OneGate
import GaloisForLFunctions.HTGeometry.Quantum.PhysicalCircuitInversion

/-! # Non-cut-factorizable sesquilinear Pauli/magic invariants and constant-horizon Clifford–Matchgate escape

This module classifies non-cut-factorizable sesquilinear `(r, r)` Pauli-transfer, operator
stabilizer-Rényi-`2`, and adjoint-Pauli weight invariants on `TwoQubitCircuit N` versus unbounded
Clifford and Matchgate circuits:

1. **Causal Pauli-weight conservation below `s + 1` (`twoQubitCircuit_pauliWeight_tail_eq_zero`):**
   Every `s`-gate all-to-all `TwoQubitCircuit N` maps an input Pauli string `Q` of weight `|Q| ≤ w₀`
   into the span of Pauli strings supported on at most `w₀ + s` qubits; hence all adjoint-Pauli
   moments `∑_{|P| > w₀ + s} ‖2^(-N) tr(P C Q C*)‖^(2 q)` (`q ≥ 1`) vanish identically.
2. **Simultaneous linear-gate (`s ≤ N - 1`) stabilizer-Rényi-`2` and maximal-weight saturation
   (`exists_linearGate_pauliMagic_and_weight_saturation`):**
   Using the octahedral single-qubit gate `octSingleQubitMat = (3 · 1 - i(X + Y + Z)) / (2 √3) ∈ SU(2)`
   with rational Bloch rotation `O_oct = (1/3)[[2, -1, 2], [2, 2, -1], [-1, 2, 2]]`:
   - `⌈N / 2⌉ ≤ N - 1` gates (`N ≥ 2`) already drive the global operator stabilizer-Rényi-`2` fourth
     moment to `4^(-N) ∑_{P, Q} ‖R_C(P, Q)‖^4 = (5 / 9)^N`;
   - absorbing `octSingleQubitMat^⊗N` into an `(N - 1)`-gate CNOT fan-out chain produces an
     `(N - 1)`-gate circuit `C_scram` concentrating `100%` of `R_{C_scram}(·, X_0)` on maximal Pauli
     weight `|P| = N` while driving its fourth moment to `(11 / 27)^N`.
3. **Exact `(1, 1)`-sesquilinear adjoint-Pauli spanning at `s = 3 N`
   (`unitary_pauliTransfer_mem_circuitSpan`):**
   Combining sitewise Pauli bicharacter orthogonality with `≤ N`-gate exact `+Z_0` Clifford
   normalization shows that for `N ≥ 2` and `3 * N ≤ s`, `{R_{C.eval} : C.gateCount ≤ s}` spans the
   entire `1 + (4^N - 1)^2`-dimensional unitary Pauli-transfer space on `U(2^N)`.
4. **Dimension-free `(1/10)`-ball Clifford/Matchgate barriers and `t_⋆ = π / 3` constant-horizon
   escape without replica-gap denominators (`constant_horizon_clifford_and_matchgate_tenth_escape`):**
   - Every unitary within operator distance `e ∈ [0, 1 / 2]` of a phase-scaled Clifford unitary
     satisfies `∑_P ‖R_U(P, Q)‖^4 ≥ (1 - 2 e)^4` (`256 / 625` at `e = 1 / 10`);
   - Every finite product `∏_r exp(-i t_r H_r)` with `H_r ∈ cliffordQuadraticSpan Γ` (arbitrary
     gate count `s`) preserves `cliffordLinearSpan Γ`, forcing `∑_{P ∈ S_out} ‖R_U(P, Q)‖^2 ≥ (1 - 2 e)^2`
     (`16 / 25` at `e = 1 / 10`) on its `e`-neighborhood;
   - At constant time `t_⋆ = π / 3` (zero collective energy gap), `exp(-i (π / 3)(A_{01} + H_rest + V))`
     with `‖V‖ ≤ 1 / 30` has operator distance `> 21 / 200 > 1 / 10` simultaneously from every
     unbounded-depth Clifford unitary and every unbounded-depth Jordan–Wigner Matchgate unitary. -/

open Set Filter MeasureTheory ProbabilityTheory Real Topology Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ENNReal NNReal ComplexConjugate BigOperators Kronecker
namespace GaloisForLFunctions.HTGeometry.AccuracyScales.TenthPlateau
open SharpOccupation SharpOccupation.FiniteRecords MaximumIntervals
open WeakBonds PrescribedTimes SpanningDensity.FixedHorizon
open OrdinaryTwoLocalGaussianHarmonicChoiGrowthLaw GaloisForLFunctions.RHTower
noncomputable section

private abbrev Config (N : ℕ) := Fin N → Bool

private theorem star_finitePauliMatrix {N : ℕ} (P : Fin N → Option (Fin 3)) :
    star (finitePauliMatrix P) = finitePauliMatrix P :=
  finitePauliMatrix_isHermitian P

/-! ## Section 1: Causal Pauli-weight lightcone conservation on `TwoQubitCircuit N` -/

/-- Normalized adjoint Pauli transfer matrix entry `2^(-N) tr(P U Q U*)`. -/
def pauliTransferEntry {N : ℕ} (U : Register N) (P Q : Fin N → Option (Fin 3)) : ℂ :=
  ((2 : ℂ) ^ N)⁻¹ * Matrix.trace (finitePauliMatrix P * U * finitePauliMatrix Q * star U)

/-- Exact identification of `pauliTransferEntry U P Q` with the Pauli-basis coordinate
`pauliCoeff (U * finitePauliMatrix Q * star U) P`. -/
theorem pauliTransferEntry_eq_pauliCoeff {N : ℕ} (U : Register N)
    (P Q : Fin N → Option (Fin 3)) :
    pauliTransferEntry U P Q = pauliCoeff (U * finitePauliMatrix Q * star U) P := by
  unfold pauliTransferEntry
  have hstar : finitePauliMatrix P = star (finitePauliMatrix P) :=
    (finitePauliMatrix_isHermitian P).symm
  have hassoc : finitePauliMatrix P * U * finitePauliMatrix Q * star U =
      star (finitePauliMatrix P) * (U * finitePauliMatrix Q * star U) := by
    rw [← hstar]; simp only [mul_assoc]
  rw [hassoc, trace_star_pauli_mul, Fintype.card_fin, inv_mul_cancel_left₀ (pow_ne_zero N two_ne_zero)]

/-- Complex subspace of `Register N` spanned by Pauli strings supported inside `S`. -/
def pauliSupportSubspace {N : ℕ} (S : Finset (Fin N)) : Submodule ℂ (Register N) :=
  Submodule.span ℂ {M : Register N | ∃ P : Fin N → Option (Fin 3),
    (∀ i : Fin N, P i ≠ none → i ∈ S) ∧ M = finitePauliMatrix P}

private theorem updateTwoQubitPauliLabel_apply {Q : Type*} [DecidableEq Q]
    (P : Q → Option (Fin 3)) {a b : Q} (hab : a ≠ b) (pa pb : Option (Fin 3)) :
    updateTwoQubitPauliLabel P a b pa pb a = pa ∧
    updateTwoQubitPauliLabel P a b pa pb b = pb ∧
    ∀ i : Q, i ≠ a → i ≠ b → updateTwoQubitPauliLabel P a b pa pb i = P i := by
  unfold updateTwoQubitPauliLabel
  refine ⟨by rw [Function.update_of_ne hab, Function.update_self],
    Function.update_self b pb (Function.update P a pa), fun i hia hib => ?_⟩
  rw [Function.update_of_ne hib, Function.update_of_ne hia]

private theorem boolTwoQubitMatrix_eq_sum_pauli (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    ∃ c : Option (Fin 3) × Option (Fin 3) → ℂ,
      M = ∑ pq : Option (Fin 3) × Option (Fin 3), c pq • boolTwoQubitPauli pq.1 pq.2 := by
  classical
  let eqvPair : (Fin 2 → Bool) ≃ (Bool × Bool) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by cases p; rfl }
  let M' : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
    Matrix.reindex eqvPair.symm eqvPair.symm M
  have hsum := sum_pauliCoeff_smul M'
  refine ⟨fun pq => pauliCoeff M' (fun i : Fin 2 => if i = 0 then pq.1 else pq.2), ?_⟩
  ext ⟨x₀, x₁⟩ ⟨y₀, y₁⟩
  have hent := congrFun (congrFun hsum (eqvPair.symm (x₀, x₁))) (eqvPair.symm (y₀, y₁))
  have hM' : M' (eqvPair.symm (x₀, x₁)) (eqvPair.symm (y₀, y₁)) = M (x₀, x₁) (y₀, y₁) := rfl
  rw [← hM', ← hent]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  let f_lbl : (Fin 2 → Option (Fin 3)) ≃ (Option (Fin 3) × Option (Fin 3)) :=
    { toFun := fun P => (P 0, P 1)
      invFun := fun pq i => if i = 0 then pq.1 else pq.2
      left_inv := fun P => by ext i; fin_cases i <;> rfl
      right_inv := fun pq => by cases pq; rfl }
  rw [← Equiv.sum_comp f_lbl.symm]
  refine Finset.sum_congr rfl fun pq _ => ?_
  congr 1
  unfold finitePauliMatrix boolTwoQubitPauli Matrix.kronecker
  rw [Fin.prod_univ_two]
  rfl

private theorem twoQubitLift_conj_pauliSupportSubspace {N : ℕ}
    (a b : Fin N) (hab : a ≠ b) (G : Matrix.specialUnitaryGroup (Bool × Bool) ℂ)
    (S : Finset (Fin N)) {M : Register N} (hM : M ∈ pauliSupportSubspace S) :
    if a ∉ S ∧ b ∉ S then
      (twoQubitLift a b hab G : Register N) * M * star (twoQubitLift a b hab G : Register N) = M
    else
      (twoQubitLift a b hab G : Register N) * M * star (twoQubitLift a b hab G : Register N) ∈
        pauliSupportSubspace (insert a (insert b S)) ∧
      (insert a (insert b S)).card ≤ S.card + 1 := by
  classical
  by_cases hdisj : a ∉ S ∧ b ∉ S
  · rw [if_pos hdisj]
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [mul_add, add_mul, hx, hy])
      (fun r x _ hx => by rw [Matrix.mul_smul, Matrix.smul_mul, hx]) hM
    rintro _ ⟨P, hP, rfl⟩
    have hPa : P a = none := by by_contra h; exact hdisj.1 (hP a h)
    have hPb : P b = none := by by_contra h; exact hdisj.2 (hP b h)
    have hloc : (G : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        boolTwoQubitPauli (P a) (P b) *
        Matrix.conjTranspose (G : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
        (1 : ℂ) • boolTwoQubitPauli none none := by
      have h1 : boolTwoQubitPauli none none = 1 := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
          simp [boolTwoQubitPauli, boolPauliOption, Matrix.kronecker]
      have hG_u : (G : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
          Matrix.conjTranspose (G : Matrix (Bool × Bool) (Bool × Bool) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp G.2.1
      rw [hPa, hPb, h1, mul_one, one_smul, hG_u]
    have hconj := twoQubitLift_conjugation_of_local a b hab G P none none 1 hloc
    have hupd_props := updateTwoQubitPauliLabel_apply P hab none none
    have hupd : updateTwoQubitPauliLabel P a b none none = P := by
      funext i
      by_cases hia : i = a
      · subst hia; rw [hupd_props.1, hPa]
      · by_cases hib : i = b
        · subst hib; rw [hupd_props.2.1, hPb]
        · exact hupd_props.2.2 i hia hib
    rw [hupd, one_smul] at hconj
    exact hconj
  · rw [if_neg hdisj]
    have hcard : (insert a (insert b S)).card ≤ S.card + 1 := by
      rw [not_and_or, not_not, not_not] at hdisj
      rcases hdisj with ha | hb
      · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha]
        exact Finset.card_insert_le b S
      · rw [Finset.insert_eq_of_mem hb]
        exact Finset.card_insert_le a S
    refine ⟨?_, hcard⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [mul_add, add_mul]; exact Submodule.add_mem _ hx hy)
      (fun r x _ hx => by rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ r hx) hM
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨c, hc⟩ := boolTwoQubitMatrix_eq_sum_pauli
      ((G : Matrix (Bool × Bool) (Bool × Bool) ℂ) * boolTwoQubitPauli (P a) (P b) *
        Matrix.conjTranspose (G : Matrix (Bool × Bool) (Bool × Bool) ℂ))
    have hlift : (twoQubitLift a b hab G : Register N) * finitePauliMatrix P *
        star (twoQubitLift a b hab G : Register N) =
        ∑ pq : Option (Fin 3) × Option (Fin 3),
          c pq • finitePauliMatrix (updateTwoQubitPauliLabel P a b pq.1 pq.2) := by
      apply (Matrix.reindexAlgEquiv ℂ ℂ (splitTwoQubitConfig a b hab)).injective
      rw [map_sum]
      simp_rw [map_smul]
      change Matrix.reindex (splitTwoQubitConfig a b hab) (splitTwoQubitConfig a b hab)
        ((twoQubitLift a b hab G : Register N) * finitePauliMatrix P *
          Matrix.conjTranspose (twoQubitLift a b hab G : Register N)) =
        ∑ pq : Option (Fin 3) × Option (Fin 3),
          c pq • Matrix.reindex (splitTwoQubitConfig a b hab) (splitTwoQubitConfig a b hab)
            (finitePauliMatrix (updateTwoQubitPauliLabel P a b pq.1 pq.2))
      rw [reindex_conjugation, twoQubitLift, unitaryGroupReindex_apply_symm,
        reindex_splitTwoQubitConfig_finitePauliMatrix, finiteTensorGate_conjugation]
      have hrest_conj : (1 : Matrix ({q : Fin N // q ≠ a ∧ q ≠ b} → Bool) _ ℂ) *
          finitePauliMatrix (twoQubitRestPauliLabel P a b) *
          Matrix.conjTranspose (1 : Matrix ({q : Fin N // q ≠ a ∧ q ≠ b} → Bool) _ ℂ) =
          finitePauliMatrix (twoQubitRestPauliLabel P a b) := by simp
      change Matrix.kronecker
        ((G : Matrix (Bool × Bool) (Bool × Bool) ℂ) * boolTwoQubitPauli (P a) (P b) *
          Matrix.conjTranspose (G : Matrix (Bool × Bool) (Bool × Bool) ℂ))
        ((1 : Matrix _ _ ℂ) * finitePauliMatrix (twoQubitRestPauliLabel P a b) *
          Matrix.conjTranspose (1 : Matrix _ _ ℂ)) = _
      rw [hrest_conj, hc]
      simp_rw [reindex_splitTwoQubitConfig_finitePauliMatrix, twoQubitRestPauliLabel_update]
      ext ⟨xl, xr⟩ ⟨yl, yr⟩
      dsimp only [Matrix.kronecker]
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, mul_assoc]
      refine Finset.sum_congr rfl fun pq _ => ?_
      have hupd := updateTwoQubitPauliLabel_apply P hab pq.1 pq.2
      rw [hupd.1, hupd.2.1]
    rw [hlift]
    refine Submodule.sum_mem _ fun pq _ => Submodule.smul_mem _ (c pq) ?_
    have hupd_props := updateTwoQubitPauliLabel_apply P hab pq.1 pq.2
    refine Submodule.subset_span ⟨updateTwoQubitPauliLabel P a b pq.1 pq.2, fun i hi => ?_, rfl⟩
    by_cases hia : i = a
    · subst hia; exact Finset.mem_insert_self i _
    · by_cases hib : i = b
      · subst hib; exact Finset.mem_insert_of_mem (Finset.mem_insert_self i S)
      · rw [hupd_props.2.2 i hia hib] at hi
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hP i hi))

private theorem list_gates_conj_pauliSupportSubspace {N : ℕ} :
    ∀ (L : List (Register N)),
      (∀ g ∈ L, ∃ (a b : Fin N) (hab : a ≠ b) (G : Matrix.specialUnitaryGroup (Bool × Bool) ℂ),
        g = (twoQubitLift a b hab G : Register N)) →
      ∀ (S₀ : Finset (Fin N)) {M : Register N}, M ∈ pauliSupportSubspace S₀ →
        ∃ S_f : Finset (Fin N), S_f.card ≤ S₀.card + L.length ∧
          L.prod * M * star L.prod ∈ pauliSupportSubspace S_f := by
  intro L
  induction L with
  | nil =>
      intro _ S₀ M hM
      exact ⟨S₀, by simp, by simpa using hM⟩
  | cons g tail ih =>
      intro hL S₀ M hM
      obtain ⟨S₁, hcard₁, hmem₁⟩ :=
        ih (fun g' hg' => hL g' (List.mem_cons_of_mem g hg')) S₀ hM
      obtain ⟨a, b, hab, G, hg_eq⟩ := hL g List.mem_cons_self
      subst hg_eq
      have hstep := twoQubitLift_conj_pauliSupportSubspace a b hab G S₁ hmem₁
      have hprod_conj :
          ((twoQubitLift a b hab G : Register N) :: tail).prod * M *
            star ((twoQubitLift a b hab G : Register N) :: tail).prod =
          (twoQubitLift a b hab G : Register N) * (tail.prod * M * star tail.prod) *
            star (twoQubitLift a b hab G : Register N) := by
        rw [List.prod_cons, star_mul]
        simp only [mul_assoc]
      rw [hprod_conj]
      by_cases hdisj : a ∉ S₁ ∧ b ∉ S₁
      · rw [if_pos hdisj] at hstep
        exact ⟨S₁, by simp [List.length_cons]; omega, hstep.symm ▸ hmem₁⟩
      · rw [if_neg hdisj] at hstep
        exact ⟨insert a (insert b S₁), by simp [List.length_cons]; omega, hstep.1⟩

/-- Universal causal Pauli-weight conservation on `TwoQubitCircuit N`:
1. If `Q = fun _ => none`, `pauliTransferEntry C.eval P Q = if P = (fun _ => none) then 1 else 0`.
2. For any `Q` with `pauliWeight Q ≤ w₀`, every `P` with `w₀ + C.gateCount < pauliWeight P` has
   `pauliTransferEntry C.eval P Q = 0`, and all `2 q`-th tail moments (`1 ≤ q`) vanish identically. -/
theorem twoQubitCircuit_pauliWeight_tail_eq_zero {N : ℕ} (C : TwoQubitCircuit N) :
    (∀ P : Fin N → Option (Fin 3),
      pauliTransferEntry (C.eval : Register N) P (fun _ => none) =
        if P = (fun _ => none) then 1 else 0) ∧
    ∀ {w₀ : ℕ} (Q : Fin N → Option (Fin 3)),
      pauliWeight Q ≤ w₀ →
      (∀ P : Fin N → Option (Fin 3), w₀ + C.gateCount < pauliWeight P →
        pauliTransferEntry (C.eval : Register N) P Q = 0) ∧
      ∀ {q : ℕ}, 1 ≤ q →
        (∑ P ∈ Finset.univ.filter (fun P => w₀ + C.gateCount < pauliWeight P),
          ‖pauliTransferEntry (C.eval : Register N) P Q‖ ^ (2 * q)) = 0 := by
  classical
  have hId : finitePauliMatrix (fun _ : Fin N => (none : Option (Fin 3))) = (1 : Register N) := by
    ext x y
    rw [Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp [finitePauliMatrix, boolPauliOptionEntry, boolPauliOption]
    · rw [if_neg hxy]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [boolPauliOptionEntry, boolPauliOption, hi])
  have hC_unit : (C.eval : Register N) * star (C.eval : Register N) = 1 :=
    (Unitary.mem_iff.mp C.eval.2).2
  have hId_case (P : Fin N → Option (Fin 3)) :
      pauliTransferEntry (C.eval : Register N) P (fun _ => none) =
        if P = (fun _ => none) then 1 else 0 := by
    unfold pauliTransferEntry
    rw [hId, mul_one, mul_assoc, hC_unit, ← hId, trace_pauli_mul, Fintype.card_fin]
    split_ifs with hP
    · exact inv_mul_cancel₀ (pow_ne_zero N two_ne_zero)
    · exact mul_zero _
  refine ⟨hId_case, fun {w₀} Q hQ => ?_⟩
  have hP_zero : ∀ P : Fin N → Option (Fin 3), w₀ + C.gateCount < pauliWeight P →
      pauliTransferEntry (C.eval : Register N) P Q = 0 := by
    intro P hP_gt
    by_cases hQ_id : Q = fun _ => none
    · subst hQ_id
      rw [hId_case P, if_neg]
      intro hP_id
      subst hP_id
      have hw0 : pauliWeight (fun _ : Fin N => (none : Option (Fin 3))) = 0 := by simp [pauliWeight]
      omega
    · let S₀ : Finset (Fin N) := Finset.univ.filter fun i => Q i ≠ none
      have hS₀_card : S₀.card ≤ w₀ := hQ
      have hQ_mem : finitePauliMatrix Q ∈ pauliSupportSubspace S₀ :=
        Submodule.subset_span ⟨Q, fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
      let L_u : List (Matrix.unitaryGroup (Config N) ℂ) :=
        (List.ofFn fun r : Fin C.gateCount => C.architecture.gateLift r (C.gates r)).reverse
      let L : List (Register N) := L_u.map Subtype.val
      have hL_eval : L.prod = (C.eval : Register N) := by
        dsimp [L, L_u, TwoQubitCircuit.eval, TwoQubitArchitecture.contraction]
        exact (Submonoid.coe_list_prod (unitary (Register N)) L_u).symm
      have hL_len : L.length = C.gateCount := by simp [L, L_u]
      obtain ⟨S_f, hSf_card, hmem_f⟩ := list_gates_conj_pauliSupportSubspace L
        (fun g hg => by
          simp only [L, L_u, List.mem_map, List.mem_reverse, List.mem_ofFn] at hg
          obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := hg
          exact ⟨_, _, _, _, rfl⟩) S₀ hQ_mem
      rw [hL_eval] at hmem_f
      rw [hL_len] at hSf_card
      unfold pauliTransferEntry
      have htr0 : ∀ X ∈ pauliSupportSubspace S_f,
          Matrix.trace (finitePauliMatrix P * X) = 0 := by
        intro X hX
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy => by rw [mul_add, Matrix.trace_add, hx, hy, add_zero])
          (fun r x _ hx => by rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]) hX
        rintro _ ⟨P', hP', rfl⟩
        rw [trace_pauli_mul, if_neg]
        intro hPP'
        subst hPP'
        have hsub : (Finset.univ.filter fun i => P i ≠ none) ⊆ S_f := fun i hi =>
          hP' i (Finset.mem_filter.mp hi).2
        have hle := Finset.card_le_card hsub
        change pauliWeight P ≤ S_f.card at hle
        omega
      have hassoc : finitePauliMatrix P * (C.eval : Register N) * finitePauliMatrix Q *
          star (C.eval : Register N) =
          finitePauliMatrix P * ((C.eval : Register N) * finitePauliMatrix Q *
            star (C.eval : Register N)) := by
        simp only [mul_assoc]
      rw [hassoc, htr0 _ hmem_f, mul_zero]
  refine ⟨hP_zero, fun {q} hq => ?_⟩
  refine Finset.sum_eq_zero fun P hP => ?_
  rw [hP_zero P (Finset.mem_filter.mp hP).2, norm_zero, zero_pow (by omega)]

/-! ## Section 2: Simultaneous linear-gate (`s ≤ N - 1`) stabilizer-Rényi-`2` & maximal-weight saturation -/

private theorem finiteQubitPauli_zero :
    finiteQubitPauli 0 = fun x y => if x = y then 0 else 1 := rfl

private theorem finiteQubitPauli_one :
    finiteQubitPauli 1 =
      fun x y => if x = y then 0 else if x = false then -Complex.I else Complex.I := rfl

private theorem finiteQubitPauli_two :
    finiteQubitPauli 2 =
      fun x y => if x = y then (if x = false then 1 else -1) else 0 := rfl

private def octRawMat : Matrix Bool Bool ℂ :=
  (3 : ℂ) • (1 : Matrix Bool Bool ℂ) -
    Complex.I • (finiteQubitPauli 0 + finiteQubitPauli 1 + finiteQubitPauli 2)

/-- Explicit single-qubit octahedral non-Clifford gate `(3 · 1 - i(X + Y + Z)) / (2 √3) ∈ SU(2)`. -/
def octSingleQubitMat : Matrix Bool Bool ℂ :=
  (((2 * Real.sqrt 3 : ℝ) : ℂ)⁻¹) • octRawMat

/-- Rational `3 × 3` Bloch-sphere rotation matrix `O_oct = (1/3)[[2, -1, 2], [2, 2, -1], [-1, 2, 2]]`
induced by `octSingleQubitMat`. -/
def octBlochEntry : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 2 / 3 | 0, 1 => -1 / 3 | 0, 2 => 2 / 3
  | 1, 0 => 2 / 3 | 1, 1 => 2 / 3  | 1, 2 => -1 / 3
  | 2, 0 => -1 / 3 | 2, 1 => 2 / 3 | 2, 2 => 2 / 3

private theorem octSingleQubitMat_unitary_and_det :
    star octSingleQubitMat * octSingleQubitMat = 1 ∧
    octSingleQubitMat * star octSingleQubitMat = 1 ∧
    octSingleQubitMat.det = 1 := by
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hinv_sq : (((2 * Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (((2 * Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (12 : ℂ)⁻¹ := by
    have h12 : ((2 * Real.sqrt 3 : ℝ) : ℂ) * ((2 * Real.sqrt 3 : ℝ) : ℂ) = 12 := by
      push_cast; linear_combination 4 * hsq3
    rw [← _root_.mul_inv_rev, h12]
  have hstar_inv : star (((2 * Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (((2 * Real.sqrt 3 : ℝ) : ℂ)⁻¹) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hstarA_A : star octRawMat * octRawMat = (12 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp only [octRawMat, finiteQubitPauli_zero, finiteQubitPauli_one, finiteQubitPauli_two,
        Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_bool, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Complex.star_def,
        map_sub, map_add, map_mul, map_one, map_zero, map_neg, Complex.conj_I,
        Complex.conj_ofNat] <;>
      ring_nf <;> (try rw [Complex.I_sq]) <;> norm_num
  have hA_starA : octRawMat * star octRawMat = (12 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp only [octRawMat, finiteQubitPauli_zero, finiteQubitPauli_one, finiteQubitPauli_two,
        Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_bool, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Complex.star_def,
        map_sub, map_add, map_mul, map_one, map_zero, map_neg, Complex.conj_I,
        Complex.conj_ofNat] <;>
      ring_nf <;> (try rw [Complex.I_sq]) <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold octSingleQubitMat
    rw [star_smul, hstar_inv, smul_mul_smul_comm, hstarA_A, smul_smul, hinv_sq,
      inv_mul_cancel₀ (by norm_num), one_smul]
  · unfold octSingleQubitMat
    rw [star_smul, hstar_inv, smul_mul_smul_comm, hA_starA, smul_smul, hinv_sq,
      inv_mul_cancel₀ (by norm_num), one_smul]
  · unfold octSingleQubitMat
    have hpow2 : (((2 * Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2 = (12 : ℂ)⁻¹ := by
      rw [pow_two, hinv_sq]
    rw [Matrix.det_smul, Fintype.card_bool, hpow2]
    let eB : Fin 2 ≃ Bool :=
      { toFun := fun i => decide (i.val = 1)
        invFun := fun b => if b then 1 else 0
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun b => by cases b <;> rfl }
    have hdetA : octRawMat.det = 12 := by
      rw [← Matrix.det_reindex_self eB.symm octRawMat, Matrix.det_fin_two]
      simp only [octRawMat, eB, finiteQubitPauli_zero, finiteQubitPauli_one, finiteQubitPauli_two,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.coe_fn_mk,
        Fin.isValue, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte]
      ring_nf; rw [Complex.I_sq]; norm_num
    rw [hdetA, inv_mul_cancel₀ (by norm_num)]

private theorem octSingleQubitMat_conj_pauli (q : Fin 3) :
    octSingleQubitMat * finiteQubitPauli q * star octSingleQubitMat =
      ∑ p : Fin 3, (octBlochEntry p q : ℂ) • finiteQubitPauli p := by
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hinv_sq : (((2 * Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (((2 * Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (12 : ℂ)⁻¹ := by
    have h12 : ((2 * Real.sqrt 3 : ℝ) : ℂ) * ((2 * Real.sqrt 3 : ℝ) : ℂ) = 12 := by
      push_cast; linear_combination 4 * hsq3
    rw [← _root_.mul_inv_rev, h12]
  have hstar_inv : star (((2 * Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (((2 * Real.sqrt 3 : ℝ) : ℂ)⁻¹) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  unfold octSingleQubitMat
  simp only [star_smul, hstar_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv_sq]
  ext x y
  fin_cases q <;> fin_cases x <;> fin_cases y <;>
    simp [octRawMat, finiteQubitPauli_zero, finiteQubitPauli_one, finiteQubitPauli_two,
      octBlochEntry, Fin.sum_univ_three, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply] <;>
    ring_nf <;>
    (try rw [show Complex.I ^ 3 = -Complex.I by linear_combination Complex.I * Complex.I_sq]) <;>
    (try rw [Complex.I_sq]) <;> ring

private def pairSU4Gate (u v : Matrix Bool Bool ℂ)
    (hu : star u * u = 1 ∧ u.det = 1) (hv : star v * v = 1 ∧ v.det = 1) :
    Matrix.specialUnitaryGroup (Bool × Bool) ℂ := by
  refine ⟨u ⊗ₖ v, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    change Matrix.conjTranspose (u ⊗ₖ v) * (u ⊗ₖ v) = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    change (star u * u) ⊗ₖ (star v * v) = 1
    rw [hu.1, hv.1, Matrix.one_kronecker_one]
  · rw [Matrix.det_kronecker, Fintype.card_bool, hu.2, hv.2]
    norm_num

private theorem reindex_splitTwoQubitConfig_twoQubitLift {N : ℕ}
    (a b : Fin N) (hab : a ≠ b) (G : Matrix.specialUnitaryGroup (Bool × Bool) ℂ) :
    Matrix.reindex (splitTwoQubitConfig a b hab) (splitTwoQubitConfig a b hab)
        (twoQubitLift a b hab G : Register N) =
      (G : Matrix (Bool × Bool) (Bool × Bool) ℂ) ⊗ₖ
        (1 : Matrix ({q : Fin N // q ≠ a ∧ q ≠ b} → Bool)
          ({q : Fin N // q ≠ a ∧ q ≠ b} → Bool) ℂ) := by
  ext p q
  let e := splitTwoQubitConfig a b hab
  change ((Quantum.tensorGate (specialUnitaryAsUnitary G) 1 :
    Matrix.unitaryGroup ((Bool × Bool) × ({q : Fin N // q ≠ a ∧ q ≠ b} → Bool)) ℂ) :
      Matrix _ _ ℂ) (e (e.symm p)) (e (e.symm q)) = _
  simp [e, Quantum.tensorGate_val, specialUnitaryAsUnitary]

private theorem twoQubitLift_pairSU4Gate_eq_finiteLocalMatrix {N : ℕ}
    (a b : Fin N) (hab : a ≠ b) (u v : Matrix Bool Bool ℂ)
    (hu : star u * u = 1 ∧ u.det = 1) (hv : star v * v = 1 ∧ v.det = 1) :
    (twoQubitLift a b hab (pairSU4Gate u v hu hv) : Register N) =
      finiteLocalMatrix (fun i : Fin N => if i = a then u else if i = b then v else 1) := by
  apply (Matrix.reindexAlgEquiv ℂ ℂ (splitTwoQubitConfig a b hab)).injective
  change Matrix.reindex (splitTwoQubitConfig a b hab) (splitTwoQubitConfig a b hab) _ =
    Matrix.reindex (splitTwoQubitConfig a b hab) (splitTwoQubitConfig a b hab) _
  rw [reindex_splitTwoQubitConfig_twoQubitLift]
  ext ⟨xl, xr⟩ ⟨yl, yr⟩
  simp only [pairSU4Gate, Matrix.kronecker_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, finiteLocalMatrix]
  let pair : Finset (Fin N) := {a, b}
  rw [← Finset.prod_mul_prod_compl pair, Finset.prod_pair hab]
  have hxa : (splitTwoQubitConfig a b hab).symm (xl, xr) a = xl.1 := by simp [splitTwoQubitConfig]
  have hya : (splitTwoQubitConfig a b hab).symm (yl, yr) a = yl.1 := by simp [splitTwoQubitConfig]
  have hxb : (splitTwoQubitConfig a b hab).symm (xl, xr) b = xl.2 := by
    simp [splitTwoQubitConfig, hab.symm]
  have hyb : (splitTwoQubitConfig a b hab).symm (yl, yr) b = yl.2 := by
    simp [splitTwoQubitConfig, hab.symm]
  simp only [↓reduceIte, if_neg hab.symm, hxa, hya, hxb, hyb]
  congr 1
  by_cases hxr : xr = yr
  · cases hxr
    rw [Matrix.one_apply_eq]
    refine (Finset.prod_eq_one fun i hi => ?_).symm
    simp only [pair, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [if_neg hi.1, if_neg hi.2]
    have heq : (splitTwoQubitConfig a b hab).symm (xl, xr) i =
        (splitTwoQubitConfig a b hab).symm (yl, xr) i := by
      simp [splitTwoQubitConfig, hi.1, hi.2]
    rw [heq, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hxr]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxr
    have hj_mem : j.1 ∈ pairᶜ := by simp [pair, j.2.1, j.2.2]
    refine (Finset.prod_eq_zero hj_mem ?_).symm
    rw [if_neg j.2.1, if_neg j.2.2]
    have h1 : (splitTwoQubitConfig a b hab).symm (xl, xr) j.1 = xr j := by
      simp [splitTwoQubitConfig, j.2.1, j.2.2]
    have h2 : (splitTwoQubitConfig a b hab).symm (yl, yr) j.1 = yr j := by
      simp [splitTwoQubitConfig, j.2.1, j.2.2]
    rw [h1, h2, Matrix.one_apply_ne hj]

private theorem exists_prefixLocalCircuit {N : ℕ} (hN : 2 ≤ N)
    (u : Fin N → Matrix Bool Bool ℂ)
    (hu : ∀ i : Fin N, star (u i) * u i = 1 ∧ (u i).det = 1) :
    ∀ m : ℕ, m ≤ N →
      ∃ C : TwoQubitCircuit N,
        C.gateCount ≤ (m + 1) / 2 ∧
        (C.eval : Register N) =
          finiteLocalMatrix (fun i : Fin N => if i.val < m then u i else 1) := by
  have h1 : star (1 : Matrix Bool Bool ℂ) * 1 = 1 ∧ (1 : Matrix Bool Bool ℂ).det = 1 :=
    ⟨by simp, by simp⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hmN
    rcases m with _ | _ | m'
    · refine ⟨TwoQubitCircuit.one N, Nat.zero_le _, ?_⟩
      ext x y
      simp only [Nat.not_lt_zero, ↓reduceIte, TwoQubitCircuit.one_eval, Submonoid.coe_one,
        Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp [finiteLocalMatrix]
      · rw [if_neg hxy]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    · let a : Fin N := ⟨0, by omega⟩
      let b : Fin N := ⟨1, by omega⟩
      have hab : a ≠ b := by intro h; exact absurd (congrArg Fin.val h) (by simp [a, b])
      let C₁ := TwoQubitCircuit.singleOn a b hab (pairSU4Gate (u a) 1 (hu a) h1)
      refine ⟨C₁, by simp [C₁, TwoQubitCircuit.singleOn], ?_⟩
      rw [TwoQubitCircuit.singleOn_eval, twoQubitLift_pairSU4Gate_eq_finiteLocalMatrix]
      congr 1; funext i
      by_cases hi0 : i.val = 0
      · have hia : i = a := Fin.ext hi0
        subst hia; simp [a]
      · have hia : i ≠ a := fun h => hi0 (congrArg Fin.val h)
        have hnlt : ¬ (i.val < 1) := by omega
        rw [if_neg hia, if_neg hnlt]
        split_ifs <;> rfl
    · obtain ⟨C_prev, hC_prev_cnt, hC_prev_ev⟩ := ih m' (by omega) (by omega)
      let a : Fin N := ⟨m', by omega⟩
      let b : Fin N := ⟨m' + 1, by omega⟩
      have hab : a ≠ b := by intro h; exact absurd (congrArg Fin.val h) (by simp [a, b])
      let C_step := TwoQubitCircuit.singleOn a b hab (pairSU4Gate (u a) (u b) (hu a) (hu b))
      refine ⟨C_prev.mul C_step, ?_, ?_⟩
      · rw [TwoQubitCircuit.mul_gateCount]
        have hs : C_step.gateCount = 1 := rfl
        omega
      · rw [TwoQubitCircuit.mul_eval, Submonoid.coe_mul, hC_prev_ev,
          TwoQubitCircuit.singleOn_eval, twoQubitLift_pairSU4Gate_eq_finiteLocalMatrix,
          finiteLocalMatrix_mul]
        congr 1; funext i
        by_cases hlt : i.val < m'
        · have hia : i ≠ a := fun h => by subst h; simp [a] at hlt
          have hib : i ≠ b := fun h => by subst h; dsimp [b] at hlt; omega
          simp [hlt, show i.val < m' + 2 by omega, hia, hib]
        · by_cases hia : i = a
          · subst hia; simp [a]
          · by_cases hib : i = b
            · subst hib
              have hnlt : ¬ (m' + 1 < m') := by omega
              simp [b, hnlt, hia]
            · have hnlt2 : ¬ (i.val < m' + 2) := by
                intro hlt2
                have : i.val = m' ∨ i.val = m' + 1 := by omega
                rcases this with h0 | h1
                · exact hia (Fin.ext h0)
                · exact hib (Fin.ext h1)
              simp [hlt, hia, hib, hnlt2]

private theorem singleQubit_trace_pauli_mul (p r : Option (Fin 3)) :
    Matrix.trace (boolPauliOption p * boolPauliOption r) = if p = r then 2 else 0 := by
  have heq : Matrix.trace (boolPauliOption p * boolPauliOption r) =
      boolPauliHilbertSchmidt p r := by
    unfold boolPauliHilbertSchmidt
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [star_boolPauliOptionEntry_swap]
    rfl
  rw [heq, boolPauliHilbertSchmidt_eq]

private theorem pauliTransferEntry_finiteLocalMatrix {N : ℕ}
    (u : Fin N → Matrix Bool Bool ℂ)
    (P Q : Fin N → Option (Fin 3)) :
    pauliTransferEntry (finiteLocalMatrix u) P Q =
      ∏ i : Fin N, ((2 : ℂ)⁻¹ *
        Matrix.trace (boolPauliOption (P i) * u i * boolPauliOption (Q i) * star (u i))) := by
  unfold pauliTransferEntry
  have hconj : star (finiteLocalMatrix u) = finiteLocalMatrix (fun i => star (u i)) :=
    finiteLocalMatrix_conjTranspose u
  rw [finitePauliMatrix_eq_finiteLocalMatrix P, finitePauliMatrix_eq_finiteLocalMatrix Q, hconj,
    finiteLocalMatrix_mul, finiteLocalMatrix_mul, finiteLocalMatrix_mul]
  have htr_prod : ∀ M : Fin N → Matrix Bool Bool ℂ,
      Matrix.trace (finiteLocalMatrix M) = ∏ i : Fin N, Matrix.trace (M i) := by
    intro M
    simp only [Matrix.trace, Matrix.diag_apply, finiteLocalMatrix]
    exact (Fintype.prod_sum fun (i : Fin N) (b : Bool) => M i b b).symm
  rw [htr_prod]
  have hpow : ((2 : ℂ) ^ N)⁻¹ = ∏ _i : Fin N, (2 : ℂ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [hpow, ← Finset.prod_mul_distrib]

private theorem octSingleQubit_local_transfer (p q : Option (Fin 3)) :
    (2 : ℂ)⁻¹ * Matrix.trace
      (boolPauliOption p * octSingleQubitMat * boolPauliOption q * star octSingleQubitMat) =
    match p, q with
    | none, none => 1
    | none, some _ => 0
    | some _, none => 0
    | some p', some q' => (octBlochEntry p' q' : ℂ) := by
  have hu := octSingleQubitMat_unitary_and_det
  have hassoc : boolPauliOption p * octSingleQubitMat * boolPauliOption q * star octSingleQubitMat =
      boolPauliOption p * (octSingleQubitMat * boolPauliOption q * star octSingleQubitMat) := by
    simp only [mul_assoc]
  rw [hassoc]
  cases q with
  | none =>
      have h1 : octSingleQubitMat * boolPauliOption none * star octSingleQubitMat =
          boolPauliOption none := by
        simp [boolPauliOption, hu.2.1]
      rw [h1, singleQubit_trace_pauli_mul]
      cases p <;> simp
  | some q' =>
      change (2 : ℂ)⁻¹ * Matrix.trace
        (boolPauliOption p * (octSingleQubitMat * finiteQubitPauli q' * star octSingleQubitMat)) = _
      rw [octSingleQubitMat_conj_pauli q', Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
      cases p with
      | none =>
          refine Finset.sum_eq_zero fun r _ => ?_
          change (2 : ℂ)⁻¹ * Matrix.trace
            (boolPauliOption none * ((octBlochEntry r q' : ℂ) • boolPauliOption (some r))) = 0
          rw [Matrix.mul_smul, Matrix.trace_smul, singleQubit_trace_pauli_mul, if_neg (by simp)]
          simp
      | some p' =>
          rw [Finset.sum_eq_single p']
          · change (2 : ℂ)⁻¹ * Matrix.trace
              (boolPauliOption (some p') * ((octBlochEntry p' q' : ℂ) • boolPauliOption (some p'))) = _
            rw [Matrix.mul_smul, Matrix.trace_smul, singleQubit_trace_pauli_mul, if_pos rfl,
              smul_eq_mul]
            ring
          · intro r _ hr
            change (2 : ℂ)⁻¹ * Matrix.trace
              (boolPauliOption (some p') * ((octBlochEntry r q' : ℂ) • boolPauliOption (some r))) = 0
            have hne : (some p' : Option (Fin 3)) ≠ some r := fun h => hr (Option.some.inj h).symm
            rw [Matrix.mul_smul, Matrix.trace_smul, singleQubit_trace_pauli_mul, if_neg hne]
            simp
          · simp

private def cnotSU4Gate : Matrix.specialUnitaryGroup (Bool × Bool) ℂ :=
  boolTwoQubitCNOTSpecial

private theorem boolTwoQubitCNOTSpecial_conj_sourceX :
    (cnotSU4Gate : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        boolTwoQubitPauli (some 0) none *
        Matrix.conjTranspose (cnotSU4Gate : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
      boolTwoQubitPauli (some 0) (some 0) := by
  have hraw : (boolTwoQubitCNOT : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
      boolTwoQubitPauli (some 0) none *
      Matrix.conjTranspose (boolTwoQubitCNOT : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
      boolTwoQubitPauli (some 0) (some 0) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.conjTranspose_apply, boolTwoQubitCNOT, boolTwoQubitCNOTMatrix,
        boolTwoQubitPauli, boolPauliOption, finiteQubitPauli_zero, Matrix.kronecker, Bool.xor]
  dsimp only [cnotSU4Gate]
  rw [show (boolTwoQubitCNOTSpecial : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
      scalarSpecialUnitaryPhase boolTwoQubitCNOT •
        (boolTwoQubitCNOT : Matrix (Bool × Bool) (Bool × Bool) ℂ) from rfl]
  exact (scalar_smul_conjugation_eq _ _ _
    (scalarSpecialUnitaryPhase_unitary boolTwoQubitCNOT)).trans hraw

private theorem finiteLocalMatrix_comm_twoQubitLift {N : ℕ}
    (a b : Fin N) (hab : a ≠ b) (G : Matrix.specialUnitaryGroup (Bool × Bool) ℂ)
    (u : Fin N → Matrix Bool Bool ℂ) (hua : u a = 1) (hub : u b = 1) :
    finiteLocalMatrix u * (twoQubitLift a b hab G : Register N) =
      (twoQubitLift a b hab G : Register N) * finiteLocalMatrix u := by
  apply (Matrix.reindexAlgEquiv ℂ ℂ (splitTwoQubitConfig a b hab)).injective
  rw [map_mul, map_mul]
  change Matrix.reindex (splitTwoQubitConfig a b hab) (splitTwoQubitConfig a b hab)
      (finiteLocalMatrix u) *
    Matrix.reindex (splitTwoQubitConfig a b hab) (splitTwoQubitConfig a b hab)
      (twoQubitLift a b hab G : Register N) =
    Matrix.reindex (splitTwoQubitConfig a b hab) (splitTwoQubitConfig a b hab)
      (twoQubitLift a b hab G : Register N) *
    Matrix.reindex (splitTwoQubitConfig a b hab) (splitTwoQubitConfig a b hab)
      (finiteLocalMatrix u)
  rw [reindex_splitTwoQubitConfig_twoQubitLift]
  let I := {i : Fin N // i ≠ a ∧ i ≠ b}
  have hre_u : Matrix.reindex (splitTwoQubitConfig a b hab) (splitTwoQubitConfig a b hab)
      (finiteLocalMatrix u) =
      (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) ⊗ₖ
        finiteLocalMatrix (fun j : I => u j.1) := by
    ext ⟨xl, xr⟩ ⟨yl, yr⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
      finiteLocalMatrix, Matrix.kronecker_apply]
    let pair : Finset (Fin N) := {a, b}
    rw [← Finset.prod_mul_prod_compl pair, Finset.prod_pair hab]
    have hxa : (splitTwoQubitConfig a b hab).symm (xl, xr) a = xl.1 := by simp [splitTwoQubitConfig]
    have hya : (splitTwoQubitConfig a b hab).symm (yl, yr) a = yl.1 := by simp [splitTwoQubitConfig]
    have hxb : (splitTwoQubitConfig a b hab).symm (xl, xr) b = xl.2 := by
      simp [splitTwoQubitConfig, hab.symm]
    have hyb : (splitTwoQubitConfig a b hab).symm (yl, yr) b = yl.2 := by
      simp [splitTwoQubitConfig, hab.symm]
    rw [hua, hub, hxa, hya, hxb, hyb]
    have h1 : (1 : Matrix Bool Bool ℂ) xl.1 yl.1 * (1 : Matrix Bool Bool ℂ) xl.2 yl.2 =
        (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) xl yl := by
      rcases xl with ⟨x₁, x₂⟩; rcases yl with ⟨y₁, y₂⟩
      by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂ <;> simp [Matrix.one_apply, Prod.ext_iff, h1, h2]
    rw [h1]
    congr 1
    let emb : I ≃ ↥pairᶜ :=
      { toFun := fun j => ⟨j.1, by simp [pair, j.2.1, j.2.2]⟩
        invFun := fun k => ⟨k.1, by
          have hk := k.2
          simp only [pair, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact hk⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Finset.prod_coe_sort pairᶜ, ← Equiv.prod_comp emb]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hxr : (splitTwoQubitConfig a b hab).symm (xl, xr) j.1 = xr j := by
      simp [splitTwoQubitConfig, j.2.1, j.2.2]
    have hyr : (splitTwoQubitConfig a b hab).symm (yl, yr) j.1 = yr j := by
      simp [splitTwoQubitConfig, j.2.1, j.2.2]
    dsimp [emb]
    rw [hxr, hyr]
  rw [hre_u, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one, mul_one, one_mul]

private def octStepSU4Gate (v : Matrix Bool Bool ℂ)
    (hv : star v * v = 1 ∧ v.det = 1) : Matrix.specialUnitaryGroup (Bool × Bool) ℂ :=
  pairSU4Gate octSingleQubitMat v
    ⟨octSingleQubitMat_unitary_and_det.1, octSingleQubitMat_unitary_and_det.2.2⟩ hv * cnotSU4Gate

private theorem octStepSU4Gate_conj_sourceX {N : ℕ} (a b : Fin N) (hab : a ≠ b)
    (v : Matrix Bool Bool ℂ) (hv : star v * v = 1 ∧ v.det = 1) :
    let X_a : Fin N → Option (Fin 3) := fun i => if i = a then some 0 else none
    (twoQubitLift a b hab (octStepSU4Gate v hv) : Register N) * finitePauliMatrix X_a *
      star (twoQubitLift a b hab (octStepSU4Gate v hv) : Register N) =
    finiteLocalMatrix (fun i : Fin N =>
      if i = a then octSingleQubitMat * finiteQubitPauli 0 * star octSingleQubitMat
      else if i = b then v * finiteQubitPauli 0 * star v
      else 1) := by
  intro X_a
  have hoct : star octSingleQubitMat * octSingleQubitMat = 1 ∧ octSingleQubitMat.det = 1 :=
    ⟨octSingleQubitMat_unitary_and_det.1, octSingleQubitMat_unitary_and_det.2.2⟩
  have hgate_eq : octStepSU4Gate v hv = pairSU4Gate octSingleQubitMat v hoct hv * cnotSU4Gate := rfl
  have hmul_lift : (twoQubitLift a b hab (octStepSU4Gate v hv) : Register N) =
      (twoQubitLift a b hab (pairSU4Gate octSingleQubitMat v hoct hv) : Register N) *
        (twoQubitLift a b hab cnotSU4Gate : Register N) := by
    apply (Matrix.reindexAlgEquiv ℂ ℂ (splitTwoQubitConfig a b hab)).injective
    rw [map_mul]
    change Matrix.reindex (splitTwoQubitConfig a b hab) (splitTwoQubitConfig a b hab) _ =
      Matrix.reindex (splitTwoQubitConfig a b hab) (splitTwoQubitConfig a b hab) _ *
      Matrix.reindex (splitTwoQubitConfig a b hab) (splitTwoQubitConfig a b hab) _
    rw [reindex_splitTwoQubitConfig_twoQubitLift, reindex_splitTwoQubitConfig_twoQubitLift,
      reindex_splitTwoQubitConfig_twoQubitLift, hgate_eq, Submonoid.coe_mul,
      ← Matrix.mul_kronecker_mul, mul_one]
  rw [hmul_lift, star_mul]
  have hassoc :
      (twoQubitLift a b hab (pairSU4Gate octSingleQubitMat v hoct hv) : Register N) *
        (twoQubitLift a b hab cnotSU4Gate : Register N) * finitePauliMatrix X_a *
        (star (twoQubitLift a b hab cnotSU4Gate : Register N) *
          star (twoQubitLift a b hab (pairSU4Gate octSingleQubitMat v hoct hv) : Register N)) =
      (twoQubitLift a b hab (pairSU4Gate octSingleQubitMat v hoct hv) : Register N) *
        ((twoQubitLift a b hab cnotSU4Gate : Register N) * finitePauliMatrix X_a *
          star (twoQubitLift a b hab cnotSU4Gate : Register N)) *
        star (twoQubitLift a b hab (pairSU4Gate octSingleQubitMat v hoct hv) : Register N) := by
    simp only [mul_assoc]
  rw [hassoc]
  have hcnot_step := twoQubitLift_conjugation_of_local a b hab cnotSU4Gate X_a (some 0) (some 0) 1
    (by
      have hXa : X_a a = some 0 := if_pos rfl
      have hXb : X_a b = none := if_neg hab.symm
      rw [hXa, hXb, one_smul]
      exact boolTwoQubitCNOTSpecial_conj_sourceX)
  rw [one_smul] at hcnot_step
  change _ * ((twoQubitLift a b hab cnotSU4Gate : Register N) * finitePauliMatrix X_a *
    Matrix.conjTranspose (twoQubitLift a b hab cnotSU4Gate : Register N)) * _ = _
  rw [hcnot_step, twoQubitLift_pairSU4Gate_eq_finiteLocalMatrix,
    finitePauliMatrix_eq_finiteLocalMatrix, Matrix.star_eq_conjTranspose,
    finiteLocalMatrix_conjTranspose, finiteLocalMatrix_mul, finiteLocalMatrix_mul]
  have hupd := updateTwoQubitPauliLabel_apply X_a hab (some 0) (some 0)
  congr 1; funext i
  by_cases hia : i = a
  · subst hia
    rw [hupd.1]
    simp [Matrix.star_eq_conjTranspose, boolPauliOption]
  · by_cases hib : i = b
    · subst hib
      rw [hupd.2.1]
      simp [Matrix.star_eq_conjTranspose, boolPauliOption, hab.symm]
    · rw [hupd.2.2 i hia hib]
      simp [X_a, hia, hib, boolPauliOption]

private theorem exists_octDressed_cnotFanChain {N : ℕ} (hN : 2 ≤ N) :
    let X₀ : Fin N → Option (Fin 3) := fun i => if i.val = 0 then some 0 else none
    ∃ C_scram : TwoQubitCircuit N,
      C_scram.gateCount = N - 1 ∧
      (C_scram.eval : Register N) * finitePauliMatrix X₀ * star (C_scram.eval : Register N) =
        finiteLocalMatrix (fun _ : Fin N =>
          octSingleQubitMat * finiteQubitPauli 0 * star octSingleQubitMat) := by
  intro X₀
  have hoct : star octSingleQubitMat * octSingleQubitMat = 1 ∧ octSingleQubitMat.det = 1 :=
    ⟨octSingleQubitMat_unitary_and_det.1, octSingleQubitMat_unitary_and_det.2.2⟩
  have h1 : star (1 : Matrix Bool Bool ℂ) * 1 = 1 ∧ (1 : Matrix Bool Bool ℂ).det = 1 :=
    ⟨by simp, by simp⟩
  have hfan_chain : ∀ m : ℕ, 1 ≤ m → m < N →
      ∃ C_m : TwoQubitCircuit N,
        C_m.gateCount = m ∧
        (C_m.eval : Register N) * finitePauliMatrix X₀ * star (C_m.eval : Register N) =
          finiteLocalMatrix (fun i : Fin N =>
            if i.val < m then octSingleQubitMat * finiteQubitPauli 0 * star octSingleQubitMat
            else if i.val = m then finiteQubitPauli 0
            else 1) := by
    intro m hm1 hmN
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · let a : Fin N := ⟨0, by omega⟩
        let b : Fin N := ⟨1, by omega⟩
        have hab : a ≠ b := by intro h; exact absurd (congrArg Fin.val h) (by simp [a, b])
        let C₁ := TwoQubitCircuit.singleOn a b hab (octStepSU4Gate 1 h1)
        refine ⟨C₁, rfl, ?_⟩
        rw [TwoQubitCircuit.singleOn_eval]
        have hX0_eq : X₀ = (fun i : Fin N => if i = a then some 0 else none) := by
          funext i
          by_cases hi0 : i.val = 0
          · have hia : i = a := Fin.ext hi0; subst hia; simp [X₀, a]
          · have hia : i ≠ a := fun h => hi0 (congrArg Fin.val h); simp [X₀, hi0, hia]
        rw [hX0_eq, octStepSU4Gate_conj_sourceX a b hab 1 h1]
        congr 1; funext i
        by_cases hi0 : i.val = 0
        · have hia : i = a := Fin.ext hi0; subst hia; simp [a]
        · by_cases hi1 : i.val = 1
          · have hib : i = b := Fin.ext hi1; subst hib; simp [a, b, hab.symm]
          · have hia : i ≠ a := fun h => hi0 (congrArg Fin.val h)
            have hib : i ≠ b := fun h => hi1 (congrArg Fin.val h)
            have hnlt : ¬ (i.val < 1) := by omega
            simp [hia, hib, hnlt, hi1]
      · obtain ⟨C_k, hCk_cnt, hCk_ev⟩ := ih hk_pos (by omega)
        let a : Fin N := ⟨k, by omega⟩
        let b : Fin N := ⟨k + 1, by omega⟩
        have hab : a ≠ b := by intro h; exact absurd (congrArg Fin.val h) (by simp [a, b])
        let C_top := TwoQubitCircuit.singleOn a b hab (octStepSU4Gate 1 h1)
        refine ⟨C_top.mul C_k, ?_, ?_⟩
        · rw [TwoQubitCircuit.mul_gateCount, hCk_cnt]; rfl
        · rw [TwoQubitCircuit.mul_eval, Submonoid.coe_mul, star_mul]
          have hassoc :
              (C_top.eval : Register N) * (C_k.eval : Register N) * finitePauliMatrix X₀ *
                (star (C_k.eval : Register N) * star (C_top.eval : Register N)) =
              (C_top.eval : Register N) *
                ((C_k.eval : Register N) * finitePauliMatrix X₀ * star (C_k.eval : Register N)) *
                star (C_top.eval : Register N) := by
            simp only [mul_assoc]
          rw [hassoc, hCk_ev, TwoQubitCircuit.singleOn_eval]
          let M_pre : Fin N → Matrix Bool Bool ℂ := fun i =>
            if i.val < k then octSingleQubitMat * finiteQubitPauli 0 * star octSingleQubitMat else 1
          let X_a : Fin N → Option (Fin 3) := fun i => if i = a then some 0 else none
          have hsplit_mid :
              finiteLocalMatrix (fun i : Fin N =>
                if i.val < k then octSingleQubitMat * finiteQubitPauli 0 * star octSingleQubitMat
                else if i.val = k then finiteQubitPauli 0 else 1) =
              finiteLocalMatrix M_pre * finitePauliMatrix X_a := by
            rw [finitePauliMatrix_eq_finiteLocalMatrix, finiteLocalMatrix_mul]
            congr 1; funext i
            by_cases hlt : i.val < k
            · have hia : i ≠ a := fun h => by subst h; simp [a] at hlt
              simp [M_pre, X_a, hlt, hia, boolPauliOption]
            · by_cases hik : i.val = k
              · have hia : i = a := Fin.ext hik; subst hia; simp [M_pre, X_a, a, boolPauliOption]
              · have hia : i ≠ a := fun h => hik (congrArg Fin.val h)
                simp [M_pre, X_a, hlt, hik, hia, boolPauliOption]
          have hcomm_pre := (finiteLocalMatrix_comm_twoQubitLift a b hab (octStepSU4Gate 1 h1) M_pre
            (by simp [M_pre, a]) (by simp [M_pre, b])).symm
          rw [hsplit_mid, ← mul_assoc (twoQubitLift a b hab (octStepSU4Gate 1 h1) : Register N),
            hcomm_pre]
          have hassoc2 :
              finiteLocalMatrix M_pre * (twoQubitLift a b hab (octStepSU4Gate 1 h1) : Register N) *
                finitePauliMatrix X_a * star (twoQubitLift a b hab (octStepSU4Gate 1 h1) : Register N) =
              finiteLocalMatrix M_pre *
                ((twoQubitLift a b hab (octStepSU4Gate 1 h1) : Register N) * finitePauliMatrix X_a *
                  star (twoQubitLift a b hab (octStepSU4Gate 1 h1) : Register N)) := by
            simp only [mul_assoc]
          rw [hassoc2, octStepSU4Gate_conj_sourceX a b hab 1 h1, finiteLocalMatrix_mul]
          congr 1; funext i
          by_cases hlt : i.val < k
          · have hia : i ≠ a := fun h => by subst h; simp [a] at hlt
            have hib : i ≠ b := fun h => by subst h; dsimp [b] at hlt; omega
            simp [M_pre, hlt, show i.val < k + 1 by omega, hia, hib]
          · by_cases hik : i.val = k
            · have hia : i = a := Fin.ext hik; subst hia; simp [M_pre, a]
            · by_cases hik1 : i.val = k + 1
              · have hib : i = b := Fin.ext hik1; subst hib
                have hnlt : ¬ (k + 1 < k) := by omega
                simp [M_pre, a, b, hab.symm, hnlt]
              · have hia : i ≠ a := fun h => hik (congrArg Fin.val h)
                have hib : i ≠ b := fun h => hik1 (congrArg Fin.val h)
                have hnlt1 : ¬ (i.val < k + 1) := by omega
                simp [M_pre, hlt, hnlt1, hik1, hia, hib]
  by_cases hN2 : N = 2
  · subst hN2
    let a : Fin 2 := 0
    let b : Fin 2 := 1
    have hab : a ≠ b := by decide
    let C_f := TwoQubitCircuit.singleOn a b hab (octStepSU4Gate octSingleQubitMat hoct)
    refine ⟨C_f, rfl, ?_⟩
    rw [TwoQubitCircuit.singleOn_eval]
    have hX0_eq : X₀ = (fun i : Fin 2 => if i = a then some 0 else none) := by
      funext i; fin_cases i <;> rfl
    rw [hX0_eq, octStepSU4Gate_conj_sourceX a b hab octSingleQubitMat hoct]
    congr 1; funext i; fin_cases i <;> rfl
  · obtain ⟨C_mid, hCmid_cnt, hCmid_ev⟩ := hfan_chain (N - 2) (by omega) (by omega)
    let a : Fin N := ⟨N - 2, by omega⟩
    let b : Fin N := ⟨N - 1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have hv : a.val = b.val := congrArg Fin.val h
      dsimp [a, b] at hv; omega
    let C_top := TwoQubitCircuit.singleOn a b hab (octStepSU4Gate octSingleQubitMat hoct)
    refine ⟨C_top.mul C_mid, ?_, ?_⟩
    · rw [TwoQubitCircuit.mul_gateCount, hCmid_cnt]
      change (N - 2) + 1 = N - 1; omega
    · rw [TwoQubitCircuit.mul_eval, Submonoid.coe_mul, star_mul]
      have hassoc :
          (C_top.eval : Register N) * (C_mid.eval : Register N) * finitePauliMatrix X₀ *
            (star (C_mid.eval : Register N) * star (C_top.eval : Register N)) =
          (C_top.eval : Register N) *
            ((C_mid.eval : Register N) * finitePauliMatrix X₀ * star (C_mid.eval : Register N)) *
            star (C_top.eval : Register N) := by
        simp only [mul_assoc]
      rw [hassoc, hCmid_ev, TwoQubitCircuit.singleOn_eval]
      let M_pre : Fin N → Matrix Bool Bool ℂ := fun i =>
        if i.val < N - 2 then octSingleQubitMat * finiteQubitPauli 0 * star octSingleQubitMat else 1
      let X_a : Fin N → Option (Fin 3) := fun i => if i = a then some 0 else none
      have hsplit_mid :
          finiteLocalMatrix (fun i : Fin N =>
            if i.val < N - 2 then octSingleQubitMat * finiteQubitPauli 0 * star octSingleQubitMat
            else if i.val = N - 2 then finiteQubitPauli 0 else 1) =
          finiteLocalMatrix M_pre * finitePauliMatrix X_a := by
        rw [finitePauliMatrix_eq_finiteLocalMatrix, finiteLocalMatrix_mul]
        congr 1; funext i
        by_cases hlt : i.val < N - 2
        · have hia : i ≠ a := fun h => by subst h; simp [a] at hlt
          simp [M_pre, X_a, hlt, hia, boolPauliOption]
        · by_cases hik : i.val = N - 2
          · have hia : i = a := Fin.ext hik; subst hia; simp [M_pre, X_a, a, boolPauliOption]
          · have hia : i ≠ a := fun h => hik (congrArg Fin.val h)
            simp [M_pre, X_a, hlt, hik, hia, boolPauliOption]
      have hcomm_pre := (finiteLocalMatrix_comm_twoQubitLift a b hab
        (octStepSU4Gate octSingleQubitMat hoct) M_pre
        (by simp [M_pre, a]) (by simp [M_pre, b, show ¬ (N - 1 < N - 2) by omega])).symm
      rw [hsplit_mid, ← mul_assoc
        (twoQubitLift a b hab (octStepSU4Gate octSingleQubitMat hoct) : Register N), hcomm_pre]
      have hassoc2 :
          finiteLocalMatrix M_pre *
            (twoQubitLift a b hab (octStepSU4Gate octSingleQubitMat hoct) : Register N) *
            finitePauliMatrix X_a *
            star (twoQubitLift a b hab (octStepSU4Gate octSingleQubitMat hoct) : Register N) =
          finiteLocalMatrix M_pre *
            ((twoQubitLift a b hab (octStepSU4Gate octSingleQubitMat hoct) : Register N) *
              finitePauliMatrix X_a *
              star (twoQubitLift a b hab (octStepSU4Gate octSingleQubitMat hoct) : Register N)) := by
        simp only [mul_assoc]
      rw [hassoc2, octStepSU4Gate_conj_sourceX a b hab octSingleQubitMat hoct, finiteLocalMatrix_mul]
      congr 1; funext i
      by_cases hlt : i.val < N - 2
      · have hia : i ≠ a := fun h => by subst h; simp [a] at hlt
        have hib : i ≠ b := fun h => by subst h; dsimp [b] at hlt; omega
        simp [M_pre, hlt, hia, hib]
      · by_cases hik : i.val = N - 2
        · have hia : i = a := Fin.ext hik; subst hia; simp [M_pre, a]
        · have hi_eq : i.val = N - 1 := by have := i.isLt; omega
          have hib : i = b := Fin.ext hi_eq
          subst hib
          have hnlt : ¬ (N - 1 < N - 2) := by omega
          simp [M_pre, a, b, hab.symm, hnlt]

/-- Simultaneous linear-gate (`s ≤ N - 1`) operator stabilizer-Rényi-`2` decay and maximal-weight
fourth-moment saturation on `TwoQubitCircuit N` (`N ≥ 2`):
1. `C_magic` uses `≤ (N + 1) / 2 ≤ N - 1` gates and achieves global operator fourth moment
   `4^(-N) ∑_{P, Q} ‖R_{C_magic}(P, Q)‖^4 = (5 / 9)^N`.
2. `C_scram` uses **exact** gate count `N - 1` and maps `X_0` (`fun i => if i = 0 then some 0 else none`)
   to a `100%` weight-`N` operator (`∑_{|P| = N} ‖R(P, X_0)‖^2 = 1`, `R(P, X_0) = 0` for `|P| ≠ N`)
   with fourth moment `∑_P ‖R(P, X_0)‖^4 = (11 / 27)^N`. -/
theorem exists_linearGate_pauliMagic_and_weight_saturation {N : ℕ} (hN : 2 ≤ N) :
    let X₀ : Fin N → Option (Fin 3) := fun i => if i.val = 0 then some 0 else none
    (∃ C_magic : TwoQubitCircuit N,
      C_magic.gateCount ≤ (N + 1) / 2 ∧
      C_magic.gateCount ≤ N - 1 ∧
      ((4 : ℝ) ^ N)⁻¹ *
        (∑ P : Fin N → Option (Fin 3), ∑ Q : Fin N → Option (Fin 3),
          ‖pauliTransferEntry (C_magic.eval : Register N) P Q‖ ^ 4) = (5 / 9 : ℝ) ^ N) ∧
    (∃ C_scram : TwoQubitCircuit N,
      C_scram.gateCount = N - 1 ∧
      (∑ P ∈ Finset.univ.filter (fun P : Fin N → Option (Fin 3) => pauliWeight P = N),
        ‖pauliTransferEntry (C_scram.eval : Register N) P X₀‖ ^ 2) = 1 ∧
      (∀ P : Fin N → Option (Fin 3), pauliWeight P ≠ N →
        pauliTransferEntry (C_scram.eval : Register N) P X₀ = 0) ∧
      (∑ P : Fin N → Option (Fin 3),
        ‖pauliTransferEntry (C_scram.eval : Register N) P X₀‖ ^ 4) = (11 / 27 : ℝ) ^ N) := by
  classical
  intro X₀
  have hoct : star octSingleQubitMat * octSingleQubitMat = 1 ∧ octSingleQubitMat.det = 1 :=
    ⟨octSingleQubitMat_unitary_and_det.1, octSingleQubitMat_unitary_and_det.2.2⟩
  obtain ⟨C_magic, hCm_cnt, hCm_ev⟩ :=
    exists_prefixLocalCircuit hN (fun _ => octSingleQubitMat) (fun _ => hoct) N le_rfl
  have hfn_oct : (fun i : Fin N => if i.val < N then octSingleQubitMat else 1) =
      fun _ => octSingleQubitMat := funext fun i => if_pos i.isLt
  rw [hfn_oct] at hCm_ev
  have hcol_fourth (q : Fin 3) :
      (∑ p : Fin 3, ‖(octBlochEntry p q : ℂ)‖ ^ 4) = 11 / 27 := by
    fin_cases q <;>
      simp [Fin.sum_univ_three, octBlochEntry, Complex.norm_real, Real.norm_eq_abs] <;>
      norm_num
  have hcol_sq (q : Fin 3) :
      (∑ p : Fin 3, ‖(octBlochEntry p q : ℂ)‖ ^ 2) = 1 := by
    fin_cases q <;>
      simp [Fin.sum_univ_three, octBlochEntry, Complex.norm_real, Real.norm_eq_abs] <;>
      norm_num
  have hloc_sum4 :
      (∑ p : Option (Fin 3), ∑ q : Option (Fin 3),
        ‖(2 : ℂ)⁻¹ * Matrix.trace
          (boolPauliOption p * octSingleQubitMat * boolPauliOption q * star octSingleQubitMat)‖ ^ 4) =
      20 / 9 := by
    rw [Finset.sum_comm]
    simp only [Fintype.sum_option, octSingleQubit_local_transfer, norm_one, norm_zero,
      zero_pow (by decide : 4 ≠ 0), zero_add, hcol_fourth]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hmagic_part :
      ((4 : ℝ) ^ N)⁻¹ *
        (∑ P : Fin N → Option (Fin 3), ∑ Q : Fin N → Option (Fin 3),
          ‖pauliTransferEntry (C_magic.eval : Register N) P Q‖ ^ 4) = (5 / 9 : ℝ) ^ N := by
    rw [hCm_ev]
    have hterm (P Q : Fin N → Option (Fin 3)) :
        ‖pauliTransferEntry (finiteLocalMatrix fun _ => octSingleQubitMat) P Q‖ ^ 4 =
          ∏ i : Fin N,
            ‖(2 : ℂ)⁻¹ * Matrix.trace
              (boolPauliOption (P i) * octSingleQubitMat * boolPauliOption (Q i) *
                star octSingleQubitMat)‖ ^ 4 := by
      rw [pauliTransferEntry_finiteLocalMatrix, norm_prod, Finset.prod_pow]
    simp_rw [hterm]
    have hfact :
        (∑ P : Fin N → Option (Fin 3), ∑ Q : Fin N → Option (Fin 3),
          ∏ i : Fin N,
            ‖(2 : ℂ)⁻¹ * Matrix.trace
              (boolPauliOption (P i) * octSingleQubitMat * boolPauliOption (Q i) *
                star octSingleQubitMat)‖ ^ 4) =
        (20 / 9 : ℝ) ^ N := by
      let f_loc (pq : Option (Fin 3) × Option (Fin 3)) : ℝ :=
        ‖(2 : ℂ)⁻¹ * Matrix.trace
          (boolPauliOption pq.1 * octSingleQubitMat * boolPauliOption pq.2 *
            star octSingleQubitMat)‖ ^ 4
      let e_pi : ((Fin N → Option (Fin 3)) × (Fin N → Option (Fin 3))) ≃
          (Fin N → Option (Fin 3) × Option (Fin 3)) :=
        { toFun := fun PQ i => (PQ.1 i, PQ.2 i)
          invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e_pi.symm]
      change (∑ f : Fin N → Option (Fin 3) × Option (Fin 3), ∏ i : Fin N, f_loc (f i)) = _
      rw [(Fintype.prod_sum fun (_i : Fin N) pq => f_loc pq).symm]
      have h1 : (∑ pq : Option (Fin 3) × Option (Fin 3), f_loc pq) = 20 / 9 := by
        rw [Fintype.sum_prod_type]; exact hloc_sum4
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
    rw [hfact, ← inv_pow, ← mul_pow]
    congr 1; norm_num
  obtain ⟨C_scram, hCsc_cnt, hCsc_ev⟩ := exists_octDressed_cnotFanChain hN
  have hscram_entry (P : Fin N → Option (Fin 3)) :
      pauliTransferEntry (C_scram.eval : Register N) P X₀ =
        ∏ i : Fin N,
          match P i with
          | none => 0
          | some p' => (octBlochEntry p' 0 : ℂ) := by
    unfold pauliTransferEntry
    have hassoc : finitePauliMatrix P * (C_scram.eval : Register N) * finitePauliMatrix X₀ *
        star (C_scram.eval : Register N) =
        finitePauliMatrix P *
          ((C_scram.eval : Register N) * finitePauliMatrix X₀ * star (C_scram.eval : Register N)) := by
      simp only [mul_assoc]
    rw [hassoc, hCsc_ev, finitePauliMatrix_eq_finiteLocalMatrix P, finiteLocalMatrix_mul]
    have htr_prod (M : Fin N → Matrix Bool Bool ℂ) :
        Matrix.trace (finiteLocalMatrix M) = ∏ i : Fin N, Matrix.trace (M i) := by
      simp only [Matrix.trace, Matrix.diag_apply, finiteLocalMatrix]
      exact (Fintype.prod_sum fun (i : Fin N) (b : Bool) => M i b b).symm
    have hpow : ((2 : ℂ) ^ N)⁻¹ = ∏ _i : Fin N, (2 : ℂ)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    rw [htr_prod, hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hloc := octSingleQubit_local_transfer (P i) (some 0)
    have hassoc_l :
        boolPauliOption (P i) * octSingleQubitMat * boolPauliOption (some 0) * star octSingleQubitMat =
        boolPauliOption (P i) * (octSingleQubitMat * finiteQubitPauli 0 * star octSingleQubitMat) := by
      simp only [boolPauliOption, mul_assoc]
    rw [← hassoc_l, hloc]
    cases P i <;> rfl
  have hzero_nonfull (P : Fin N → Option (Fin 3)) (hP : pauliWeight P ≠ N) :
      pauliTransferEntry (C_scram.eval : Register N) P X₀ = 0 := by
    have hex_none : ∃ i : Fin N, P i = none := by
      by_contra hall_some
      push Not at hall_some
      apply hP
      unfold pauliWeight
      have huniv : (Finset.univ.filter fun i : Fin N => P i ≠ none) = Finset.univ := by
        ext i; simp [hall_some i]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    obtain ⟨i₀, hi₀⟩ := hex_none
    rw [hscram_entry P]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀])
  have hsum_power (d : ℕ) (hd0 : d ≠ 0) (val1 : ℝ)
      (h1d : (∑ p : Fin 3, ‖(octBlochEntry p 0 : ℂ)‖ ^ d) = val1) :
      (∑ P : Fin N → Option (Fin 3), ‖pauliTransferEntry (C_scram.eval : Register N) P X₀‖ ^ d) =
        val1 ^ N := by
    let g_loc (p : Option (Fin 3)) : ℝ :=
      ‖(match p with | none => (0 : ℂ) | some p' => (octBlochEntry p' 0 : ℂ))‖ ^ d
    have hg_sum : (∑ p : Option (Fin 3), g_loc p) = val1 := by
      dsimp [g_loc]
      simp only [Fintype.sum_option, norm_zero, zero_pow hd0, zero_add]
      exact h1d
    have hterm (P : Fin N → Option (Fin 3)) :
        ‖pauliTransferEntry (C_scram.eval : Register N) P X₀‖ ^ d =
          ∏ i : Fin N, g_loc (P i) := by
      rw [hscram_entry P, norm_prod, Finset.prod_pow]
    simp_rw [hterm]
    rw [(Fintype.prod_sum fun (_i : Fin N) (p : Option (Fin 3)) => g_loc p).symm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hg_sum]
  have hfull_sq :
      (∑ P ∈ Finset.univ.filter (fun P : Fin N → Option (Fin 3) => pauliWeight P = N),
        ‖pauliTransferEntry (C_scram.eval : Register N) P X₀‖ ^ 2) = 1 := by
    have hall_sq := hsum_power 2 (by decide) 1 (hcol_sq 0)
    rw [one_pow] at hall_sq
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun P : Fin N → Option (Fin 3) => pauliWeight P = N)] at hall_sq
    have hrest0 :
        (∑ P ∈ Finset.univ.filter (fun P : Fin N → Option (Fin 3) => ¬ pauliWeight P = N),
          ‖pauliTransferEntry (C_scram.eval : Register N) P X₀‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun P hP => by
        rw [hzero_nonfull P (Finset.mem_filter.mp hP).2, norm_zero, sq, mul_zero]
    linarith only [hall_sq, hrest0]
  refine ⟨⟨C_magic, hCm_cnt, hCm_cnt.trans (by omega), hmagic_part⟩,
    ⟨C_scram, hCsc_cnt, hfull_sq, hzero_nonfull, hsum_power 4 (by decide) (11 / 27) (hcol_fourth 0)⟩⟩

/-! ## Section 3: Exact `(1, 1)`-sesquilinear adjoint-Pauli spanning at `s = 3 * N` -/

/-- Complex subspace of adjoint Pauli transfer matrices generated by `TwoQubitCircuit N` of gate
count at most `s`. -/
def circuitPauliTransferSubspace (N s : ℕ) :
    Submodule ℂ ((Fin N → Option (Fin 3)) → (Fin N → Option (Fin 3)) → ℂ) :=
  Submodule.span ℂ {R | ∃ C : TwoQubitCircuit N, C.gateCount ≤ s ∧
    R = pauliTransferEntry (C.eval : Register N)}

private theorem circuitPauliTransferSubspace_mono {N s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    circuitPauliTransferSubspace N s₁ ≤ circuitPauliTransferSubspace N s₂ :=
  Submodule.span_mono fun _ ⟨C, hC, hR⟩ => ⟨C, hC.trans hs, hR⟩

private def su2PauliOption : Option (Fin 3) → Matrix Bool Bool ℂ
  | none => 1
  | some q => Complex.I • finiteQubitPauli q

private theorem su2PauliOption_unitary_and_det (p : Option (Fin 3)) :
    star (su2PauliOption p) * su2PauliOption p = 1 ∧ (su2PauliOption p).det = 1 := by
  let eB : Fin 2 ≃ Bool :=
    { toFun := fun i => decide (i.val = 1)
      invFun := fun b => if b then 1 else 0
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun b => by cases b <;> rfl }
  cases p with
  | none => exact ⟨by simp [su2PauliOption], by simp [su2PauliOption]⟩
  | some q =>
      refine ⟨?_, ?_⟩
      · ext x y
        fin_cases q <;> fin_cases x <;> fin_cases y <;>
          simp [su2PauliOption, finiteQubitPauli_zero, finiteQubitPauli_one, finiteQubitPauli_two,
            Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply]
      · rw [← Matrix.det_reindex_self eB.symm (su2PauliOption (some q)), Matrix.det_fin_two]
        fin_cases q <;>
          simp [su2PauliOption, eB, finiteQubitPauli_zero, finiteQubitPauli_one,
            finiteQubitPauli_two]

private theorem exists_pauliString_circuit {N : ℕ} (hN : 2 ≤ N)
    (R : Fin N → Option (Fin 3)) :
    ∃ (z : ℂ) (C : TwoQubitCircuit N),
      ‖z‖ = 1 ∧ C.gateCount ≤ N ∧
      (C.eval : Register N) = z • finitePauliMatrix R := by
  obtain ⟨C, hC_cnt, hC_ev⟩ := exists_prefixLocalCircuit hN
    (fun i => su2PauliOption (R i)) (fun i => su2PauliOption_unitary_and_det (R i)) N le_rfl
  have hfn : (fun i : Fin N => if i.val < N then su2PauliOption (R i) else 1) =
      fun i => su2PauliOption (R i) := funext fun i => if_pos i.isLt
  rw [hfn] at hC_ev
  let ph (i : Fin N) : ℂ := match R i with | none => 1 | some _ => Complex.I
  have hph_norm : ‖∏ i : Fin N, ph i‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    dsimp [ph]; cases R i <;> simp
  have hloc_eq : (fun i : Fin N => su2PauliOption (R i)) =
      fun i : Fin N => ph i • boolPauliOption (R i) := by
    funext i; dsimp [ph, su2PauliOption, boolPauliOption]; cases R i <;> simp
  rw [hloc_eq, finiteLocalMatrix_pointwise_smul, ← finitePauliMatrix_eq_finiteLocalMatrix] at hC_ev
  exact ⟨∏ i : Fin N, ph i, C, hph_norm, hC_cnt.trans (by omega), hC_ev⟩

private theorem boolPauliConjugationSign_orthog (q s : Option (Fin 3)) :
    (∑ r : Option (Fin 3), boolPauliConjugationSign r q * boolPauliConjugationSign r s) =
      if q = s then 4 else 0 := by
  cases q with
  | none =>
      cases s with
      | none => simp [boolPauliConjugationSign]
      | some b => fin_cases b <;> simp [Fin.sum_univ_three, boolPauliConjugationSign]
  | some a =>
      cases s with
      | none => fin_cases a <;> simp [Fin.sum_univ_three, boolPauliConjugationSign]
      | some b =>
          fin_cases a <;> fin_cases b <;>
            simp [Fin.sum_univ_three, boolPauliConjugationSign] <;> norm_num

private theorem finitePauliConjugationSign_orthog {N : ℕ}
    (Q S : Fin N → Option (Fin 3)) :
    (∑ R : Fin N → Option (Fin 3),
      finitePauliConjugationSign R Q * finitePauliConjugationSign R S) =
      if Q = S then (4 : ℂ) ^ N else 0 := by
  have hterm (R : Fin N → Option (Fin 3)) :
      finitePauliConjugationSign R Q * finitePauliConjugationSign R S =
        ∏ i : Fin N, (boolPauliConjugationSign (R i) (Q i) * boolPauliConjugationSign (R i) (S i)) := by
    unfold finitePauliConjugationSign
    rw [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [(Fintype.prod_sum fun (i : Fin N) (r : Option (Fin 3)) =>
    boolPauliConjugationSign r (Q i) * boolPauliConjugationSign r (S i)).symm]
  simp_rw [boolPauliConjugationSign_orthog]
  by_cases hQS : Q = S
  · subst hQS
    simp [Finset.prod_const, Fintype.card_fin]
  · rw [if_neg hQS]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hQS
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

private theorem boolPauliOption_mul_self_eq_one (p : Option (Fin 3)) :
    boolPauliOption p * boolPauliOption p = 1 := by
  cases p with
  | none => simp [boolPauliOption]
  | some α =>
      ext x y
      fin_cases α <;> fin_cases x <;> fin_cases y <;>
        simp [boolPauliOption, finiteQubitPauli_zero, finiteQubitPauli_one, finiteQubitPauli_two,
          Matrix.mul_apply]

private theorem boolTwoQubitPauli_sq_eq_one (p q : Option (Fin 3)) :
    boolTwoQubitPauli p q * boolTwoQubitPauli p q = 1 := by
  change (boolPauliOption p ⊗ₖ boolPauliOption q) * (boolPauliOption p ⊗ₖ boolPauliOption q) = 1
  rw [← Matrix.mul_kronecker_mul, boolPauliOption_mul_self_eq_one, boolPauliOption_mul_self_eq_one,
    Matrix.one_kronecker_one]

private theorem exists_su4Gate_neg_targetZ :
    ∃ G_fl : Matrix.specialUnitaryGroup (Bool × Bool) ℂ,
      (G_fl : Matrix (Bool × Bool) (Bool × Bool) ℂ) * boolTwoQubitPauli none (some 2) *
        Matrix.conjTranspose (G_fl : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
      (-1 : ℂ) • boolTwoQubitPauli none (some 2) := by
  have h1_u : star (1 : Matrix Bool Bool ℂ) * 1 = 1 ∧ (1 : Matrix Bool Bool ℂ).det = 1 :=
    ⟨by simp, by simp⟩
  let G_fl := pairSU4Gate 1 (su2PauliOption (some 0)) h1_u (su2PauliOption_unitary_and_det (some 0))
  refine ⟨G_fl, ?_⟩
  change ((1 : Matrix Bool Bool ℂ) ⊗ₖ su2PauliOption (some 0)) *
      (boolPauliOption none ⊗ₖ boolPauliOption (some 2)) *
      Matrix.conjTranspose ((1 : Matrix Bool Bool ℂ) ⊗ₖ su2PauliOption (some 0)) = _
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hleft : (1 : Matrix Bool Bool ℂ) * boolPauliOption none *
      Matrix.conjTranspose (1 : Matrix Bool Bool ℂ) = boolPauliOption none := by
    simp [boolPauliOption]
  have hright : su2PauliOption (some 0) * boolPauliOption (some 2) *
      Matrix.conjTranspose (su2PauliOption (some 0)) = -boolPauliOption (some 2) := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [su2PauliOption, boolPauliOption, finiteQubitPauli_zero, finiteQubitPauli_two,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hleft, hright]
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp [boolTwoQubitPauli]

/-- Exact `≤ N`-gate Clifford normalization of any non-identity `N`-qubit Pauli string (`N ≥ 2`) to
`+Z_0` (`fun i => if i.val = 0 then some 2 else none`). -/
private theorem exists_cliffordNormalize_to_plus_Z0 {N : ℕ} (hN : 2 ≤ N)
    (Q : Fin N → Option (Fin 3)) (hQ : Q ≠ fun _ => none) :
    let Z₀ : Fin N → Option (Fin 3) := fun i => if i.val = 0 then some 2 else none
    ∃ C : TwoQubitCircuit N,
      C.gateCount ≤ N ∧
      (C.eval : Register N) * finitePauliMatrix Q * star (C.eval : Register N) =
        finitePauliMatrix Z₀ := by
  classical
  intro Z₀
  have hreduce : ∀ w : ℕ, 1 ≤ w →
      ∀ P : Fin N → Option (Fin 3), pauliWeight P = w →
        ∃ (C_r : TwoQubitCircuit N) (c : ℂ) (i₀ : Fin N) (α : Fin 3),
          C_r.gateCount = w - 1 ∧ (c = 1 ∨ c = -1) ∧
          (C_r.eval : Register N) * finitePauliMatrix P * star (C_r.eval : Register N) =
            c • finitePauliMatrix (fun i => if i = i₀ then some α else none) := by
    intro w
    induction w with
    | zero => intro h; omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · intro _ P hP1
        have hne : (Finset.univ.filter fun i : Fin N => P i ≠ none).Nonempty :=
          Finset.card_pos.mp (by unfold pauliWeight at hP1; omega)
        obtain ⟨i₀, hi₀⟩ := hne
        have hi₀_ne : P i₀ ≠ none := (Finset.mem_filter.mp hi₀).2
        obtain ⟨α, hα⟩ := Option.ne_none_iff_exists'.mp hi₀_ne
        have hP_eq : P = fun i => if i = i₀ then some α else none := by
          funext i
          by_cases hi : i = i₀
          · subst hi; simp [hα]
          · rw [if_neg hi]
            by_contra hne_i
            have hsub : ({i₀, i} : Finset (Fin N)) ⊆ Finset.univ.filter (fun j => P j ≠ none) := by
              intro j hj
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl
              · exact hi₀
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_i⟩
            have hcard2 : ({i₀, i} : Finset (Fin N)).card = 2 := Finset.card_pair (Ne.symm hi)
            have hle := Finset.card_le_card hsub
            change ({i₀, i} : Finset (Fin N)).card ≤ pauliWeight P at hle
            rw [hcard2] at hle; omega
        refine ⟨TwoQubitCircuit.one N, 1, i₀, α, rfl, Or.inl rfl, ?_⟩
        rw [TwoQubitCircuit.one_eval, Submonoid.coe_one, one_mul, star_one, mul_one, one_smul, hP_eq]
      · intro _ P hPw
        let supp := Finset.univ.filter fun i : Fin N => P i ≠ none
        have hcard_gt1 : 1 < supp.card := by change 1 < pauliWeight P; omega
        obtain ⟨a, ha_mem, b, hb_mem, hab⟩ := Finset.one_lt_card.mp hcard_gt1
        have hPa : P a ≠ none := (Finset.mem_filter.mp ha_mem).2
        have hPb : P b ≠ none := (Finset.mem_filter.mp hb_mem).2
        obtain ⟨G_step, c_step, _, hstep⟩ :=
          finitePauliMatrix_exists_twoQubitLift_transport P a b hab (Or.inl hPa)
        let P' := updateTwoQubitPauliLabel P a b none (some 2)
        have hc_sign : c_step = 1 ∨ c_step = -1 := by
          let U_s : Register N := (twoQubitLift a b hab G_step : Register N)
          have hU_u : star U_s * U_s = 1 ∧ U_s * star U_s = 1 :=
            Unitary.mem_iff.mp (twoQubitLift a b hab G_step).2
          have hsq_lhs : (U_s * finitePauliMatrix P * star U_s) *
              (U_s * finitePauliMatrix P * star U_s) = 1 := by
            calc _ = U_s * finitePauliMatrix P * (star U_s * U_s) * finitePauliMatrix P * star U_s := by
                  simp only [mul_assoc]
              _ = U_s * (finitePauliMatrix P * finitePauliMatrix P) * star U_s := by
                  rw [hU_u.1, mul_one]; simp only [mul_assoc]
              _ = 1 := by rw [finitePauliMatrix_mul_self, mul_one, hU_u.2]
          change U_s * finitePauliMatrix P * star U_s = c_step • finitePauliMatrix P' at hstep
          rw [hstep, smul_mul_smul_comm, finitePauliMatrix_mul_self] at hsq_lhs
          have hent := congrFun (congrFun hsq_lhs (fun _ => false)) (fun _ => false)
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hent
          rcases mul_eq_zero.mp (show (c_step - 1) * (c_step + 1) = 0 by linear_combination hent) with h1 | h2
          · exact Or.inl (by linear_combination h1)
          · exact Or.inr (by linear_combination h2)
        have hupd := updateTwoQubitPauliLabel_apply P hab none (some 2)
        have hsupp_P' : (Finset.univ.filter fun i : Fin N => P' i ≠ none) = supp.erase a := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, supp, P']
          by_cases hia : i = a
          · subst hia; simp [hupd.1]
          · by_cases hib : i = b
            · subst hib; simp [hupd.2.1, hab.symm, hPb]
            · simp [hupd.2.2 i hia hib, hia]
        have hw' : pauliWeight P' = m := by
          unfold pauliWeight
          rw [hsupp_P', Finset.card_erase_of_mem ha_mem]
          change pauliWeight P - 1 = m; omega
        obtain ⟨C_r, c_r, i₀, α, hCr_cnt, hcr_sign, hCr_ev⟩ := ih hm_pos P' hw'
        let C_one := TwoQubitCircuit.singleOn a b hab G_step
        refine ⟨C_r.mul C_one, c_step * c_r, i₀, α, ?_, ?_, ?_⟩
        · rw [TwoQubitCircuit.mul_gateCount, hCr_cnt]
          change 1 + (m - 1) = m + 1 - 1; omega
        · rcases hc_sign with rfl | rfl <;> rcases hcr_sign with rfl | rfl <;> simp
        · rw [TwoQubitCircuit.mul_eval, Submonoid.coe_mul, star_mul]
          have hassoc :
              (C_r.eval : Register N) * (C_one.eval : Register N) * finitePauliMatrix P *
                (star (C_one.eval : Register N) * star (C_r.eval : Register N)) =
              (C_r.eval : Register N) *
                ((C_one.eval : Register N) * finitePauliMatrix P * star (C_one.eval : Register N)) *
                star (C_r.eval : Register N) := by
            simp only [mul_assoc]
          rw [hassoc, TwoQubitCircuit.singleOn_eval]
          change (C_r.eval : Register N) *
            ((twoQubitLift a b hab G_step : Register N) * finitePauliMatrix P *
              Matrix.conjTranspose (twoQubitLift a b hab G_step : Register N)) *
            star (C_r.eval : Register N) = _
          rw [hstep, Matrix.mul_smul, Matrix.smul_mul, hCr_ev, smul_smul]
  have hw_pos : 1 ≤ pauliWeight Q := by
    by_contra h0
    apply hQ; funext i
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun j : Fin N => Q j ≠ none) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
    change 0 < pauliWeight Q at hpos; omega
  have hw_le : pauliWeight Q ≤ N :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  obtain ⟨C_r, c_r, i₀, α, hCr_cnt, hcr_sign, hCr_ev⟩ := hreduce (pauliWeight Q) hw_pos Q rfl
  obtain ⟨G_fl, hG_fl⟩ := exists_su4Gate_neg_targetZ
  let P_mid : Fin N → Option (Fin 3) := fun i => if i = i₀ then some α else none
  let a : Fin N := if i₀.val = 0 then ⟨1, by omega⟩ else i₀
  let b : Fin N := ⟨0, by omega⟩
  have hab : a ≠ b := by
    dsimp [a, b]
    split_ifs with h0
    · intro h; exact absurd (congrArg Fin.val h) (by simp)
    · exact fun h => h0 (congrArg Fin.val h)
  have hPmid_ab : P_mid a ≠ none ∨ P_mid b ≠ none := by
    by_cases hi₀0 : i₀.val = 0
    · right; have hib : b = i₀ := Fin.ext hi₀0.symm; simp [P_mid, hib]
    · left; have hia : a = i₀ := if_neg hi₀0; simp [P_mid, hia]
  obtain ⟨U_t, c_t, _, hUt⟩ :=
    boolNonidentityTwoQubitPauli_exists_specialUnitaryTransport ⟨(P_mid a, P_mid b), hPmid_ab⟩
  have hct_sign : c_t = 1 ∨ c_t = -1 := by
    have hsq1 : ((U_t : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        boolTwoQubitPauli (P_mid a) (P_mid b) *
        Matrix.conjTranspose (U_t : Matrix (Bool × Bool) (Bool × Bool) ℂ)) ^ 2 = 1 := by
      rw [sq]
      have hu1 : Matrix.conjTranspose (U_t : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
          (U_t : Matrix (Bool × Bool) (Bool × Bool) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U_t.2.1
      have hu2 : (U_t : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
          Matrix.conjTranspose (U_t : Matrix (Bool × Bool) (Bool × Bool) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp U_t.2.1
      calc _ = (U_t : Matrix _ _ ℂ) * boolTwoQubitPauli (P_mid a) (P_mid b) *
              (Matrix.conjTranspose (U_t : Matrix _ _ ℂ) * (U_t : Matrix _ _ ℂ)) *
              boolTwoQubitPauli (P_mid a) (P_mid b) * Matrix.conjTranspose (U_t : Matrix _ _ ℂ) := by
            simp only [mul_assoc]
        _ = 1 := by
            rw [hu1, mul_one, mul_assoc (U_t : Matrix _ _ ℂ) (boolTwoQubitPauli _ _),
              boolTwoQubitPauli_sq_eq_one, mul_one, hu2]
    rw [hUt, sq, smul_mul_smul_comm, boolTwoQubitPauli_sq_eq_one] at hsq1
    have hent := congrFun (congrFun hsq1 (false, false)) (false, false)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hent
    rcases mul_eq_zero.mp (show (c_t - 1) * (c_t + 1) = 0 by linear_combination hent) with h1 | h2
    · exact Or.inl (by linear_combination h1)
    · exact Or.inr (by linear_combination h2)
  let U_fin : Matrix.specialUnitaryGroup (Bool × Bool) ℂ :=
    if c_r * c_t = 1 then U_t else G_fl * U_t
  have hU_fin_loc :
      (U_fin : Matrix (Bool × Bool) (Bool × Bool) ℂ) * boolTwoQubitPauli (P_mid a) (P_mid b) *
        Matrix.conjTranspose (U_fin : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
      c_r • boolTwoQubitPauli none (some 2) := by
    by_cases hprod1 : c_r * c_t = 1
    · have hceq : c_t = c_r := by
        rcases hcr_sign with rfl | rfl <;> rcases hct_sign with rfl | rfl <;>
          (try norm_num at hprod1) <;> norm_num
      dsimp [U_fin]; rw [if_pos hprod1, hUt, hceq]
    · have hceq : c_t = -c_r := by
        rcases hcr_sign with rfl | rfl <;> rcases hct_sign with rfl | rfl <;>
          (try norm_num at hprod1) <;> norm_num
      dsimp [U_fin]; rw [if_neg hprod1, Submonoid.coe_mul, Matrix.conjTranspose_mul]
      have hassoc :
          (G_fl : Matrix _ _ ℂ) * (U_t : Matrix _ _ ℂ) * boolTwoQubitPauli (P_mid a) (P_mid b) *
            (Matrix.conjTranspose (U_t : Matrix _ _ ℂ) * Matrix.conjTranspose (G_fl : Matrix _ _ ℂ)) =
          (G_fl : Matrix _ _ ℂ) *
            ((U_t : Matrix _ _ ℂ) * boolTwoQubitPauli (P_mid a) (P_mid b) *
              Matrix.conjTranspose (U_t : Matrix _ _ ℂ)) *
            Matrix.conjTranspose (G_fl : Matrix _ _ ℂ) := by
        simp only [mul_assoc]
      rw [hassoc, hUt, Matrix.mul_smul, Matrix.smul_mul, hG_fl, smul_smul, hceq]
      simp
  let C_top := TwoQubitCircuit.singleOn a b hab U_fin
  refine ⟨C_top.mul C_r, ?_, ?_⟩
  · rw [TwoQubitCircuit.mul_gateCount, hCr_cnt]
    change (pauliWeight Q - 1) + 1 ≤ N; omega
  · rw [TwoQubitCircuit.mul_eval, Submonoid.coe_mul, star_mul]
    have hassoc :
        (C_top.eval : Register N) * (C_r.eval : Register N) * finitePauliMatrix Q *
          (star (C_r.eval : Register N) * star (C_top.eval : Register N)) =
        (C_top.eval : Register N) *
          ((C_r.eval : Register N) * finitePauliMatrix Q * star (C_r.eval : Register N)) *
          star (C_top.eval : Register N) := by
      simp only [mul_assoc]
    rw [hassoc, hCr_ev, Matrix.mul_smul, Matrix.smul_mul, TwoQubitCircuit.singleOn_eval]
    have hconj := twoQubitLift_conjugation_of_local a b hab U_fin P_mid none (some 2) c_r hU_fin_loc
    change c_r • ((twoQubitLift a b hab U_fin : Register N) * finitePauliMatrix P_mid *
      Matrix.conjTranspose (twoQubitLift a b hab U_fin : Register N)) = _
    rw [hconj, smul_smul]
    have hcsq : c_r * c_r = 1 := by rcases hcr_sign with rfl | rfl <;> norm_num
    rw [hcsq, one_smul]
    have hupd := updateTwoQubitPauliLabel_apply P_mid hab none (some 2)
    congr 1; funext i
    by_cases hi0 : i.val = 0
    · have hib : i = b := Fin.ext hi0
      subst hib; rw [hupd.2.1]; simp [Z₀, b]
    · have hib : i ≠ b := fun h => hi0 (congrArg Fin.val h)
      by_cases hia : i = a
      · subst hia; rw [hupd.1]; simp [Z₀, hi0]
      · rw [hupd.2.2 i hia hib]
        have hii₀ : i ≠ i₀ := by
          intro h; subst h
          by_cases hz : i.val = 0
          · exact hi0 hz
          · exact hia (if_neg hz).symm
        simp [P_mid, Z₀, hii₀, hi0]

/-- Exact `(1, 1)`-sesquilinear adjoint-Pauli spanning theorem (`N ≥ 2`): once `3 * N ≤ s`
(in particular for all `s ≥ N * (2 * N - 1)`), **every** unitary `U ∈ unitary (Register N)` has its
adjoint Pauli transfer matrix `pauliTransferEntry U` inside `circuitPauliTransferSubspace N s`, and
every `(1, 1)`-sesquilinear linear functional vanishing on `s`-gate circuits vanishes on all of
`unitary (Register N)`. -/
theorem unitary_pauliTransfer_mem_circuitSpan {N s : ℕ} (hN : 2 ≤ N) (hs : 3 * N ≤ s)
    {U : Register N} (hU : U ∈ unitary (Register N)) :
    pauliTransferEntry U ∈ circuitPauliTransferSubspace N s ∧
    ∀ W : (Fin N → Option (Fin 3)) → (Fin N → Option (Fin 3)) → ℂ,
      (∀ C : TwoQubitCircuit N, C.gateCount ≤ s →
        (∑ P, ∑ Q, W P Q * pauliTransferEntry (C.eval : Register N) P Q) = 0) →
      (∑ P, ∑ Q, W P Q * pauliTransferEntry U P Q) = 0 := by
  classical
  let Lbl := Fin N → Option (Fin 3)
  let I_lbl : Lbl := fun _ => none
  let elemMat (P₀ Q₀ : Lbl) : Lbl → Lbl → ℂ :=
    fun P Q => if P = P₀ ∧ Q = Q₀ then 1 else 0
  have hId_mat : finitePauliMatrix I_lbl = (1 : Register N) := by
    ext x y
    rw [Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp [finitePauliMatrix, I_lbl, boolPauliOptionEntry, boolPauliOption]
    · rw [if_neg hxy]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [I_lbl, boolPauliOptionEntry, boolPauliOption, hi])
  choose z_R C_R hz_R hCR_cnt hCR_ev using fun R : Lbl => exists_pauliString_circuit hN R
  have hCR_conj (R Q : Lbl) :
      ((C_R R).eval : Register N) * finitePauliMatrix Q * star ((C_R R).eval : Register N) =
        finitePauliConjugationSign R Q • finitePauliMatrix Q := by
    rw [hCR_ev R]
    simp only [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hzz : z_R R * star (z_R R) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_R R, one_pow,
        Complex.ofReal_one]
    have hcomm_z : star (z_R R) * z_R R = 1 := by rw [mul_comm, hzz]
    rw [hcomm_z, one_smul, star_finitePauliMatrix R, finitePauliMatrix_conj]
  have hCR_transfer (R P Q : Lbl) :
      pauliTransferEntry ((C_R R).eval : Register N) P Q =
        if P = Q then finitePauliConjugationSign R Q else 0 := by
    unfold pauliTransferEntry
    have hassoc :
        finitePauliMatrix P * ((C_R R).eval : Register N) * finitePauliMatrix Q *
          star ((C_R R).eval : Register N) =
        finitePauliMatrix P *
          (((C_R R).eval : Register N) * finitePauliMatrix Q * star ((C_R R).eval : Register N)) := by
      simp only [mul_assoc]
    rw [hassoc, hCR_conj, Matrix.mul_smul, Matrix.trace_smul, trace_pauli_mul, Fintype.card_fin,
      smul_eq_mul]
    by_cases hPQ : P = Q
    · subst hPQ
      rw [if_pos rfl, if_pos rfl, mul_comm (finitePauliConjugationSign R P),
        inv_mul_cancel_left₀ (pow_ne_zero N two_ne_zero)]
    · rw [if_neg hPQ, if_neg hPQ, mul_zero, mul_zero]
  have helem_II : elemMat I_lbl I_lbl ∈ circuitPauliTransferSubspace N (3 * N) := by
    have htwirl :
        (((4 : ℂ) ^ N)⁻¹ • ∑ R : Lbl, pauliTransferEntry ((C_R R).eval : Register N)) =
          elemMat I_lbl I_lbl := by
      ext P Q
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hCR_transfer, elemMat]
      by_cases hPQ : P = Q
      · subst hPQ
        simp only [↓reduceIte]
        have horth := finitePauliConjugationSign_orthog I_lbl P
        have hsignI (R : Lbl) : finitePauliConjugationSign R I_lbl = 1 := by
          unfold finitePauliConjugationSign
          exact Finset.prod_eq_one fun i _ => by simp [I_lbl, boolPauliConjugationSign]
        simp_rw [hsignI, one_mul] at horth
        rw [horth]
        by_cases hPI : P = I_lbl
        · subst hPI
          rw [if_pos rfl, if_pos ⟨rfl, rfl⟩,
            inv_mul_cancel₀ (pow_ne_zero N (by norm_num : (4 : ℂ) ≠ 0))]
        · rw [if_neg (Ne.symm hPI), if_neg (by tauto), mul_zero]
      · rw [if_neg (by intro h; exact hPQ (h.1.trans h.2.symm))]
        simp [hPQ]
    rw [← htwirl]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun R _ => ?_)
    exact Submodule.subset_span ⟨C_R R, (hCR_cnt R).trans (by omega), rfl⟩
  have helem_PQ {P₀ Q₀ : Lbl} (hP₀ : P₀ ≠ I_lbl) (hQ₀ : Q₀ ≠ I_lbl) :
      elemMat P₀ Q₀ ∈ circuitPauliTransferSubspace N (3 * N) := by
    obtain ⟨C_Q, hCQ_cnt, hCQ_ev⟩ := exists_cliffordNormalize_to_plus_Z0 hN Q₀ hQ₀
    obtain ⟨C_P, hCP_cnt, hCP_ev⟩ := exists_cliffordNormalize_to_plus_Z0 hN P₀ hP₀
    let C_Pinv := C_P.adjoint
    have hCPinv_cnt : C_Pinv.gateCount = C_P.gateCount := rfl
    have hCPinv_ev : (C_Pinv.eval : Register N) = star (C_P.eval : Register N) := by
      dsimp [C_Pinv]; rw [TwoQubitCircuit.adjoint_eval]; rfl
    let C_PQ := C_Pinv.mul C_Q
    have hCPQ_cnt : C_PQ.gateCount ≤ 2 * N := by
      dsimp [C_PQ]; rw [TwoQubitCircuit.mul_gateCount, hCPinv_cnt]; omega
    have hCPQ_conj :
        (C_PQ.eval : Register N) * finitePauliMatrix Q₀ * star (C_PQ.eval : Register N) =
          finitePauliMatrix P₀ := by
      dsimp [C_PQ]
      rw [TwoQubitCircuit.mul_eval, Submonoid.coe_mul, star_mul]
      have hassoc :
          (C_Pinv.eval : Register N) * (C_Q.eval : Register N) * finitePauliMatrix Q₀ *
            (star (C_Q.eval : Register N) * star (C_Pinv.eval : Register N)) =
          (C_Pinv.eval : Register N) *
            ((C_Q.eval : Register N) * finitePauliMatrix Q₀ * star (C_Q.eval : Register N)) *
            star (C_Pinv.eval : Register N) := by
        simp only [mul_assoc]
      rw [hassoc, hCQ_ev, hCPinv_ev, star_star, ← hCP_ev]
      have hCP_u := Unitary.mem_iff.mp C_P.eval.2
      calc star (C_P.eval : Register N) *
            ((C_P.eval : Register N) * finitePauliMatrix P₀ * star (C_P.eval : Register N)) *
            (C_P.eval : Register N)
          = (star (C_P.eval : Register N) * (C_P.eval : Register N)) * finitePauliMatrix P₀ *
              (star (C_P.eval : Register N) * (C_P.eval : Register N)) := by
            simp only [mul_assoc]
        _ = finitePauliMatrix P₀ := by rw [hCP_u.1, one_mul, mul_one]
    have htwirl_PQ :
        (((4 : ℂ) ^ N)⁻¹ • ∑ R : Lbl,
          finitePauliConjugationSign R Q₀ •
            pauliTransferEntry ((C_PQ.mul (C_R R)).eval : Register N)) =
        elemMat P₀ Q₀ := by
      ext P Q
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, elemMat]
      have hterm (R : Lbl) :
          pauliTransferEntry ((C_PQ.mul (C_R R)).eval : Register N) P Q =
            finitePauliConjugationSign R Q * pauliTransferEntry (C_PQ.eval : Register N) P Q := by
        unfold pauliTransferEntry
        rw [TwoQubitCircuit.mul_eval, Submonoid.coe_mul, star_mul]
        have hassoc :
            finitePauliMatrix P * ((C_PQ.eval : Register N) * ((C_R R).eval : Register N)) *
              finitePauliMatrix Q *
              (star ((C_R R).eval : Register N) * star (C_PQ.eval : Register N)) =
            finitePauliMatrix P * (C_PQ.eval : Register N) *
              (((C_R R).eval : Register N) * finitePauliMatrix Q * star ((C_R R).eval : Register N)) *
              star (C_PQ.eval : Register N) := by
          simp only [mul_assoc]
        rw [hassoc, hCR_conj, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        ring
      simp_rw [hterm]
      have hfactor :
          (∑ R : Lbl, finitePauliConjugationSign R Q₀ *
            (finitePauliConjugationSign R Q * pauliTransferEntry (C_PQ.eval : Register N) P Q)) =
          (∑ R : Lbl, finitePauliConjugationSign R Q₀ * finitePauliConjugationSign R Q) *
            pauliTransferEntry (C_PQ.eval : Register N) P Q := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun R _ => by ring
      rw [hfactor, finitePauliConjugationSign_orthog]
      by_cases hQQ₀ : Q₀ = Q
      · subst hQQ₀
        rw [if_pos rfl, inv_mul_cancel_left₀ (pow_ne_zero N (by norm_num : (4 : ℂ) ≠ 0))]
        unfold pauliTransferEntry
        have hassoc : finitePauliMatrix P * (C_PQ.eval : Register N) * finitePauliMatrix Q₀ *
            star (C_PQ.eval : Register N) =
            finitePauliMatrix P *
              ((C_PQ.eval : Register N) * finitePauliMatrix Q₀ * star (C_PQ.eval : Register N)) := by
          simp only [mul_assoc]
        rw [hassoc, hCPQ_conj, trace_pauli_mul, Fintype.card_fin]
        by_cases hPP₀ : P = P₀
        · subst hPP₀
          rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, inv_mul_cancel₀ (pow_ne_zero N two_ne_zero)]
        · rw [if_neg hPP₀, if_neg (by tauto), mul_zero]
      · rw [if_neg hQQ₀, if_neg (by tauto), zero_mul, mul_zero]
    rw [← htwirl_PQ]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun R _ => Submodule.smul_mem _ _ ?_)
    refine Submodule.subset_span ⟨C_PQ.mul (C_R R), ?_, rfl⟩
    rw [TwoQubitCircuit.mul_gateCount]
    have h1 := hCR_cnt R
    omega
  have hU_u := Unitary.mem_iff.mp hU
  have hU_QI (P : Lbl) : pauliTransferEntry U P I_lbl = if P = I_lbl then 1 else 0 := by
    unfold pauliTransferEntry
    rw [hId_mat, mul_one, mul_assoc, hU_u.2, ← hId_mat, trace_pauli_mul, Fintype.card_fin]
    split_ifs with hP
    · exact inv_mul_cancel₀ (pow_ne_zero N two_ne_zero)
    · exact mul_zero _
  have hU_IP (Q : Lbl) (hQ : Q ≠ I_lbl) : pauliTransferEntry U I_lbl Q = 0 := by
    unfold pauliTransferEntry
    rw [hId_mat, one_mul, Matrix.trace_mul_cycle (U : Register N) (finitePauliMatrix Q) (star U),
      hU_u.1, one_mul, ← mul_one (finitePauliMatrix Q), ← hId_mat, trace_pauli_mul,
      if_neg hQ, mul_zero]
  have hU_decomp :
      pauliTransferEntry U =
        elemMat I_lbl I_lbl +
          ∑ P ∈ Finset.univ.filter (· ≠ I_lbl),
            ∑ Q ∈ Finset.univ.filter (· ≠ I_lbl),
              pauliTransferEntry U P Q • elemMat P Q := by
    ext P Q
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, elemMat]
    by_cases hQ : Q = I_lbl
    · subst hQ
      rw [hU_QI P]
      have hsum0 :
          (∑ P' ∈ Finset.univ.filter (· ≠ I_lbl),
            ∑ Q' ∈ Finset.univ.filter (· ≠ I_lbl),
              pauliTransferEntry U P' Q' * (if P = P' ∧ I_lbl = Q' then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun P' _ => Finset.sum_eq_zero fun Q' hQ' => by
          have hne : I_lbl ≠ Q' := Ne.symm (Finset.mem_filter.mp hQ').2
          simp [hne]
      rw [hsum0, add_zero]
      by_cases hP : P = I_lbl <;> simp [hP]
    · by_cases hP : P = I_lbl
      · subst hP
        rw [hU_IP Q hQ, if_neg (by simp [hQ]), zero_add]
        refine (Finset.sum_eq_zero fun P' hP' => ?_).symm
        have hne : I_lbl ≠ P' := Ne.symm (Finset.mem_filter.mp hP').2
        exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · rw [if_neg (by simp [hP]), zero_add]
        have hP_mem : P ∈ Finset.univ.filter (· ≠ I_lbl) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩
        have hQ_mem : Q ∈ Finset.univ.filter (· ≠ I_lbl) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQ⟩
        rw [Finset.sum_eq_single P, Finset.sum_eq_single Q]
        · simp
        · intro Q' _ hne; simp [Ne.symm hne]
        · intro hc; exact absurd hQ_mem hc
        · intro P' _ hne
          exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro hc; exact absurd hP_mem hc
  have hmem_3N : pauliTransferEntry U ∈ circuitPauliTransferSubspace N (3 * N) := by
    rw [hU_decomp]
    refine Submodule.add_mem _ helem_II
      (Submodule.sum_mem _ fun P hP => Submodule.sum_mem _ fun Q hQ =>
        Submodule.smul_mem _ _ (helem_PQ (Finset.mem_filter.mp hP).2 (Finset.mem_filter.mp hQ).2))
  have hmem_s : pauliTransferEntry U ∈ circuitPauliTransferSubspace N s :=
    circuitPauliTransferSubspace_mono hs hmem_3N
  refine ⟨hmem_s, fun W hW => ?_⟩
  let φ : ((Lbl → Lbl → ℂ)) →ₗ[ℂ] ℂ :=
    { toFun := fun R => ∑ P, ∑ Q, W P Q * R P Q
      map_add' := fun R₁ R₂ => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c R => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by ring }
  change φ (pauliTransferEntry U) = 0
  refine Submodule.span_induction ?_ (map_zero φ)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hmem_s
  rintro _ ⟨C, hC, rfl⟩
  exact hW C hC

/-! ## Section 4: Dimension-free `(1/10)`-ball Clifford/Matchgate barriers & `t_⋆ = π / 3` escape -/

/-- Normalized Frobenius-to-operator-norm Parseval Lipschitz bound for `pauliTransferEntry`: for any
`U, W ∈ unitary (Register N)`, `‖c‖ = 1`, and Pauli label `Q`,
`∑_P ‖pauliTransferEntry U P Q - pauliTransferEntry W P Q‖^2 ≤ 4 * ‖U - c • W‖^2`. -/
theorem sum_norm_sub_pauliTransferEntry_sq_le {N : ℕ}
    {U W : Register N} (hU : U ∈ unitary (Register N)) (hW : W ∈ unitary (Register N))
    {c : ℂ} (hc : ‖c‖ = 1) (Q : Fin N → Option (Fin 3)) :
    (∑ P : Fin N → Option (Fin 3),
      ‖pauliTransferEntry U P Q - pauliTransferEntry W P Q‖ ^ 2) ≤
      4 * ‖U - c • W‖ ^ 2 := by
  let Δ : Register N := U * finitePauliMatrix Q * star U - W * finitePauliMatrix Q * star W
  have hdiff (P : Fin N → Option (Fin 3)) :
      pauliTransferEntry U P Q - pauliTransferEntry W P Q = pauliCoeff Δ P := by
    rw [pauliTransferEntry_eq_pauliCoeff, pauliTransferEntry_eq_pauliCoeff]
    unfold pauliCoeff
    exact (map_sub ((finitePauliMatrixBasis (Fin N)).repr) _ _).symm ▸ rfl
  simp_rw [hdiff]
  have hfrob : frobSq Δ = (2 : ℝ) ^ N * ∑ P, ‖pauliCoeff Δ P‖ ^ 2 := by
    have h := frobSq_pauliCombination (pauliCoeff Δ)
    rw [sum_pauliCoeff_smul Δ, Fintype.card_fin] at h
    exact h
  have hfrob_le_op : frobSq Δ ≤ (2 : ℝ) ^ N * ‖Δ‖ ^ 2 := by
    have hfrob_def : frobSq Δ = ∑ y : Config N, ∑ x : Config N, ‖Δ x y‖ ^ 2 := by
      unfold frobSq
      exact Finset.sum_comm
    rw [hfrob_def]
    have hcol (y : Config N) : (∑ x : Config N, ‖Δ x y‖ ^ 2) ≤ ‖Δ‖ ^ 2 := by
      let e_y : EuclideanSpace ℂ (Config N) := EuclideanSpace.single y 1
      have he_n : ‖e_y‖ = 1 := by simp [e_y]
      have hle := pow_le_pow_left₀ (norm_nonneg _)
        ((Matrix.toEuclideanCLM (n := Config N) (𝕜 := ℂ) Δ).le_opNorm e_y) 2
      rw [Matrix.l2_opNorm_toEuclideanCLM, he_n, mul_one, EuclideanSpace.norm_sq_eq] at hle
      refine (le_of_eq ?_).trans hle
      refine Finset.sum_congr rfl fun x _ => ?_
      have happ : (Matrix.toEuclideanCLM (n := Config N) (𝕜 := ℂ) Δ e_y).ofLp x = Δ x y := by
        rw [Matrix.ofLp_toEuclideanCLM]; simp [e_y]
      rw [happ]
    calc (∑ y : Config N, ∑ x : Config N, ‖Δ x y‖ ^ 2)
        ≤ ∑ _y : Config N, ‖Δ‖ ^ 2 := Finset.sum_le_sum fun y _ => hcol y
      _ = (2 : ℝ) ^ N * ‖Δ‖ ^ 2 := by simp [Config, Finset.sum_const, nsmul_eq_mul]
  have hU_op : ‖U‖ ≤ 1 := (CStarRing.norm_of_mem_unitary hU).le
  have hW_op : ‖W‖ ≤ 1 := (CStarRing.norm_of_mem_unitary hW).le
  have hQ_u : finitePauliMatrix Q ∈ unitary (Register N) := finitePauliMatrix_mem_unitary Q
  have hQ_op : ‖finitePauliMatrix Q‖ ≤ 1 := (CStarRing.norm_of_mem_unitary hQ_u).le
  have hΔ_eq : Δ =
      (U - c • W) * finitePauliMatrix Q * star U +
        (c • W) * finitePauliMatrix Q * star (U - c • W) := by
    dsimp [Δ]
    have hcc : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow,
        Complex.ofReal_one]
    have hsc : star c * c = 1 := by rw [mul_comm, hcc]
    rw [star_sub, star_smul]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc, one_smul]
    abel
  have hΔ_norm : ‖Δ‖ ≤ 2 * ‖U - c • W‖ := by
    rw [hΔ_eq]
    have h1 : ‖(U - c • W) * finitePauliMatrix Q * star U‖ ≤ ‖U - c • W‖ := by
      calc ‖(U - c • W) * finitePauliMatrix Q * star U‖
          ≤ ‖U - c • W‖ * ‖finitePauliMatrix Q‖ * ‖star U‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ‖U - c • W‖ * 1 * 1 := by
            rw [norm_star]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hQ_op (norm_nonneg _)) hU_op
              (norm_nonneg _) (by positivity)
        _ = ‖U - c • W‖ := by ring
    have h2 : ‖(c • W) * finitePauliMatrix Q * star (U - c • W)‖ ≤ ‖U - c • W‖ := by
      calc ‖(c • W) * finitePauliMatrix Q * star (U - c • W)‖
          ≤ ‖c • W‖ * ‖finitePauliMatrix Q‖ * ‖star (U - c • W)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖W‖ * ‖finitePauliMatrix Q‖ * ‖U - c • W‖ := by
            rw [norm_smul, hc, one_mul, norm_star]
        _ ≤ 1 * 1 * ‖U - c • W‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hW_op hQ_op (norm_nonneg _) zero_le_one)
              (norm_nonneg _)
        _ = ‖U - c • W‖ := by ring
    exact (norm_add_le _ _).trans (by linarith only [h1, h2])
  have hΔ_sq : ‖Δ‖ ^ 2 ≤ 4 * ‖U - c • W‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg Δ) hΔ_norm 2
    linarith only [h, show (2 * ‖U - c • W‖) ^ 2 = 4 * ‖U - c • W‖ ^ 2 by ring]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos two_pos N
  have hcomb : (2 : ℝ) ^ N * (∑ P, ‖pauliCoeff Δ P‖ ^ 2) ≤ (2 : ℝ) ^ N * (4 * ‖U - c • W‖ ^ 2) :=
    (hfrob.symm.trans_le hfrob_le_op).trans (mul_le_mul_of_nonneg_left hΔ_sq h2pos.le)
  exact le_of_mul_le_mul_left hcomb h2pos

/-- Dimension-free `(1/10)`-ball Clifford fourth-moment barrier: if `W ∈ unitary (Register N)` maps
`finitePauliMatrix Q` to `z₀ • finitePauliMatrix P_star` (`‖z₀‖ = 1`), then for every `‖c‖ = 1` and
`U ∈ unitary (Register N)` with `‖U - c • W‖ ≤ e` (`0 ≤ e ≤ 1 / 2`),
`(1 - 2 * e) ^ 4 ≤ ∑_P ‖pauliTransferEntry U P Q‖^4`. -/
theorem clifford_tenthBall_pauliFourthMoment_ge {N : ℕ}
    {U W : Register N} (hU : U ∈ unitary (Register N)) (hW : W ∈ unitary (Register N))
    {Q P_star : Fin N → Option (Fin 3)} {z₀ c : ℂ} (hz₀ : ‖z₀‖ = 1) (hc : ‖c‖ = 1)
    (hconj : W * finitePauliMatrix Q * star W = z₀ • finitePauliMatrix P_star)
    {e : ℝ} (he0 : 0 ≤ e) (he_half : e ≤ 1 / 2) (hdist : ‖U - c • W‖ ≤ e) :
    (1 - 2 * e) ^ 4 ≤ ∑ P : Fin N → Option (Fin 3), ‖pauliTransferEntry U P Q‖ ^ 4 := by
  classical
  have hRW : pauliTransferEntry W P_star Q = z₀ := by
    unfold pauliTransferEntry
    have hassoc : finitePauliMatrix P_star * W * finitePauliMatrix Q * star W =
        finitePauliMatrix P_star * (W * finitePauliMatrix Q * star W) := by
      simp only [mul_assoc]
    rw [hassoc, hconj, Matrix.mul_smul, Matrix.trace_smul, trace_pauli_mul, if_pos rfl,
      Fintype.card_fin, smul_eq_mul, mul_comm z₀, inv_mul_cancel_left₀ (pow_ne_zero N two_ne_zero)]
  have hdiff_sq : ‖pauliTransferEntry U P_star Q - z₀‖ ^ 2 ≤ (2 * e) ^ 2 := by
    rw [← hRW]
    have hsingle :
        ‖pauliTransferEntry U P_star Q - pauliTransferEntry W P_star Q‖ ^ 2 ≤
          ∑ P, ‖pauliTransferEntry U P Q - pauliTransferEntry W P Q‖ ^ 2 :=
      Finset.single_le_sum (f := fun P => ‖pauliTransferEntry U P Q - pauliTransferEntry W P Q‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ P_star)
    have hsum := sum_norm_sub_pauliTransferEntry_sq_le hU hW hc Q
    have he_sq : 4 * ‖U - c • W‖ ^ 2 ≤ (2 * e) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
      linarith only [h1, show (2 * e) ^ 2 = 4 * e ^ 2 by ring]
    exact hsingle.trans (hsum.trans he_sq)
  have hdiff : ‖pauliTransferEntry U P_star Q - z₀‖ ≤ 2 * e := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * e)]
    exact Real.sqrt_le_sqrt hdiff_sq
  have htri : 1 - 2 * e ≤ ‖pauliTransferEntry U P_star Q‖ := by
    have h1 : ‖z₀‖ ≤ ‖pauliTransferEntry U P_star Q‖ + ‖z₀ - pauliTransferEntry U P_star Q‖ :=
      norm_le_insert' z₀ (pauliTransferEntry U P_star Q)
    rw [hz₀, norm_sub_rev] at h1
    linarith only [h1, hdiff]
  have h4 : (1 - 2 * e) ^ 4 ≤ ‖pauliTransferEntry U P_star Q‖ ^ 4 :=
    pow_le_pow_left₀ (by linarith only [he_half]) htri 4
  exact h4.trans (Finset.single_le_sum (f := fun P => ‖pauliTransferEntry U P Q‖ ^ 4)
    (fun _ _ => pow_nonneg (norm_nonneg _) 4) (Finset.mem_univ P_star))

/-- `ℂ`-linear span of a Clifford-Majorana tuple `Γ : Fin m → A`. -/
def cliffordLinearSpan {A : Type*} [CStarAlgebra A] {m : ℕ} (Γ : Fin m → A) : Submodule ℂ A :=
  Submodule.span ℂ (Set.range Γ)

/-- Abstract Matchgate `Spin(2N)` linear-subspace conservation: for any anticommuting Clifford tuple
`Γ : Fin m → Register N` (`Γ_a^2 = 1`, `Γ_a Γ_b = -Γ_b Γ_a` for `a ≠ b`) and any finite list `L` of
self-adjoint generators in `cliffordQuadraticSpan Γ` (`s = L.length` arbitrary), the Matchgate product
`W = ∏_{(t_r, H_r) ∈ L} exp(-i t_r H_r)` belongs to `unitary (Register N)` and satisfies
`W * Y * star W ∈ cliffordLinearSpan Γ` for all `Y ∈ cliffordLinearSpan Γ`. -/
theorem matchgateProduct_unitary_and_preserves_cliffordLinearSpan {N m : ℕ}
    (Γ : Fin m → Register N)
    (hsq : ∀ a, Γ a * Γ a = 1)
    (hanti : ∀ a b, a ≠ b → Γ a * Γ b = -(Γ b * Γ a))
    (L : List (ℝ × Register N))
    (hquad : ∀ p ∈ L, p.2 ∈ cliffordQuadraticSpan Γ ∧ IsSelfAdjoint p.2) :
    let W : Register N := (L.map fun p => NormedSpace.exp ((-Complex.I * (p.1 : ℂ)) • p.2)).prod
    W ∈ unitary (Register N) ∧
    ∀ {Y : Register N}, Y ∈ cliffordLinearSpan Γ → W * Y * star W ∈ cliffordLinearSpan Γ := by
  have hcomm_mem {H : Register N} (hH : H ∈ cliffordQuadraticSpan Γ)
      {Y : Register N} (hY : Y ∈ cliffordLinearSpan Γ) :
      H * Y - Y * H ∈ cliffordLinearSpan Γ := by
    refine Submodule.span_induction ?_ (by simp)
      (fun x₁ x₂ _ _ hx₁ hx₂ => by
        have heq : (x₁ + x₂) * Y - Y * (x₁ + x₂) = (x₁ * Y - Y * x₁) + (x₂ * Y - Y * x₂) := by
          rw [add_mul, mul_add]; abel
        rw [heq]; exact Submodule.add_mem _ hx₁ hx₂)
      (fun r x _ hx => by
        have heq : (r • x) * Y - Y * (r • x) = r • (x * Y - Y * x) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
        rw [heq]; exact Submodule.smul_mem _ r hx) hH
    rintro X (rfl | ⟨a, b, hab, rfl⟩)
    · simp
    · refine Submodule.span_induction ?_ (by simp)
        (fun y₁ y₂ _ _ hy₁ hy₂ => by
          have heq : (Γ a * Γ b) * (y₁ + y₂) - (y₁ + y₂) * (Γ a * Γ b) =
              ((Γ a * Γ b) * y₁ - y₁ * (Γ a * Γ b)) + ((Γ a * Γ b) * y₂ - y₂ * (Γ a * Γ b)) := by
            rw [mul_add, add_mul]; abel
          rw [heq]; exact Submodule.add_mem _ hy₁ hy₂)
        (fun r y _ hy => by
          have heq : (Γ a * Γ b) * (r • y) - (r • y) * (Γ a * Γ b) =
              r • ((Γ a * Γ b) * y - y * (Γ a * Γ b)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
          rw [heq]; exact Submodule.smul_mem _ r hy) hY
      rintro _ ⟨c, rfl⟩
      by_cases hcb : c = b
      · subst hcb
        have h1 : (Γ a * Γ c) * Γ c = Γ a := by rw [mul_assoc, hsq c, mul_one]
        have h2 : Γ c * (Γ a * Γ c) = -Γ a := by
          rw [← mul_assoc, hanti c a hab.symm, neg_mul, mul_assoc, hsq c, mul_one]
        rw [h1, h2, sub_neg_eq_add, ← two_smul ℂ (Γ a)]
        exact Submodule.smul_mem _ (2 : ℂ) (Submodule.subset_span ⟨a, rfl⟩)
      · by_cases hca : c = a
        · subst hca
          have h1 : (Γ c * Γ b) * Γ c = -Γ b := by
            rw [mul_assoc, hanti b c (Ne.symm hcb), mul_neg, ← mul_assoc, hsq c, one_mul]
          have h2 : Γ c * (Γ c * Γ b) = Γ b := by rw [← mul_assoc, hsq c, one_mul]
          have hneg2 : -Γ b - Γ b = (-2 : ℂ) • Γ b := by
            ext x y; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
          rw [h1, h2, hneg2]
          exact Submodule.smul_mem _ (-2 : ℂ) (Submodule.subset_span ⟨b, rfl⟩)
        · have h1 : (Γ a * Γ b) * Γ c = Γ c * (Γ a * Γ b) := by
            calc (Γ a * Γ b) * Γ c
                = Γ a * (-(Γ c * Γ b)) := by rw [mul_assoc, hanti b c (Ne.symm hcb)]
              _ = -(Γ a * Γ c) * Γ b := by rw [mul_neg, ← mul_assoc, neg_mul]
              _ = -(-(Γ c * Γ a)) * Γ b := by rw [hanti a c (Ne.symm hca)]
              _ = Γ c * (Γ a * Γ b) := by rw [neg_neg, mul_assoc]
          rw [h1, sub_self]
          exact Submodule.zero_mem _
  have hclosed : IsClosed (cliffordLinearSpan Γ : Set (Register N)) :=
    (cliffordLinearSpan Γ).closed_of_finiteDimensional
  have hsingle_step (t : ℝ) (H : Register N)
      (hH_q : H ∈ cliffordQuadraticSpan Γ) (hH_sa : IsSelfAdjoint H) :
      let U_t : Register N := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)
      U_t ∈ unitary (Register N) ∧
      ∀ {Y : Register N}, Y ∈ cliffordLinearSpan Γ → U_t * Y * star U_t ∈ cliffordLinearSpan Γ := by
    intro U_t
    have hUt_eq_evol : U_t = GaloisForLFunctions.HTGeometry.unitaryEvolution H t := by
      dsimp [U_t, GaloisForLFunctions.HTGeometry.unitaryEvolution]
      congr 1; ext x y
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    have hUt_u : U_t ∈ unitary (Register N) := by
      rw [hUt_eq_evol]
      exact GaloisForLFunctions.HTGeometry.unitaryEvolution_mem_unitary hH_sa t
    refine ⟨hUt_u, fun {Y} hY => ?_⟩
    have horb_eq : U_t * Y * star U_t = heisenbergOrbit H Y (-t) := by
      rw [hUt_eq_evol]
      unfold heisenbergOrbit GaloisForLFunctions.HTGeometry.unitaryEvolution
      have hst (u_s : ℝ) : star (NormedSpace.exp (u_s • ((-Complex.I) • H))) =
          NormedSpace.exp ((-u_s) • ((-Complex.I) • H)) := by
        rw [NormedSpace.star_exp, star_smul, star_smul, hH_sa.star_eq]
        simp [neg_smul, smul_neg]
      rw [hst t, hst (-t), neg_neg]
    rw [horb_eq]
    have hiter_mem : ∀ (k : ℕ) {Z : Register N}, Z ∈ cliffordLinearSpan Γ →
        iteratedCommutator H k Z ∈ cliffordLinearSpan Γ := by
      intro k
      induction k with
      | zero => intro Z hZ; exact hZ
      | succ k ih => intro Z hZ; exact ih (hcomm_mem hH_q hZ)
    have htay_mem (K : ℕ) : heisenbergCommutatorTaylor H Y K (-t) ∈ cliffordLinearSpan Γ := by
      unfold heisenbergCommutatorTaylor
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hiter_mem k hY)
    let R := 2 * ‖H‖ * |-t|
    have hsum_R : Summable (fun k : ℕ => R ^ k / (k.factorial : ℝ)) := by
      have hs := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) R).summable
      rwa [NormedSpace.expSeries_apply_eq_div' (𝕂 := ℝ) R] at hs
    have htend0 : Tendsto
        (fun K : ℕ => R ^ (K + 1) / ((K + 1).factorial : ℝ) * ‖Y‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (hsum_R.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).mul_const ‖Y‖
    have htend_tay : Tendsto
        (fun K : ℕ => heisenbergCommutatorTaylor H Y K (-t)) atTop
        (𝓝 (heisenbergOrbit H Y (-t))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_) htend0
      rw [norm_sub_rev]
      exact norm_heisenbergOrbit_sub_commutatorTaylor_le hH_sa Y K (-t)
    exact hclosed.mem_of_tendsto htend_tay (Eventually.of_forall htay_mem)
  induction L with
  | nil =>
      refine ⟨by simp, fun {Y} hY => by simpa using hY⟩
  | cons hd tl ih =>
      obtain ⟨h_tl_u, h_tl_mem⟩ := ih (fun p hp => hquad p (List.mem_cons_of_mem hd hp))
      obtain ⟨h_hd_q, h_hd_sa⟩ := hquad hd List.mem_cons_self
      obtain ⟨h_hd_u, h_hd_mem⟩ := hsingle_step hd.1 hd.2 h_hd_q h_hd_sa
      simp only [List.map_cons, List.prod_cons]
      refine ⟨Submonoid.mul_mem _ h_hd_u h_tl_u, fun {Y} hY => ?_⟩
      rw [star_mul]
      have hassoc :
          NormedSpace.exp ((-Complex.I * (hd.1 : ℂ)) • hd.2) *
            (List.map (fun p => NormedSpace.exp ((-Complex.I * (p.1 : ℂ)) • p.2)) tl).prod * Y *
            (star (List.map (fun p => NormedSpace.exp ((-Complex.I * (p.1 : ℂ)) • p.2)) tl).prod *
              star (NormedSpace.exp ((-Complex.I * (hd.1 : ℂ)) • hd.2))) =
          NormedSpace.exp ((-Complex.I * (hd.1 : ℂ)) • hd.2) *
            ((List.map (fun p => NormedSpace.exp ((-Complex.I * (p.1 : ℂ)) • p.2)) tl).prod * Y *
              star (List.map (fun p => NormedSpace.exp ((-Complex.I * (p.1 : ℂ)) • p.2)) tl).prod) *
            star (NormedSpace.exp ((-Complex.I * (hd.1 : ℂ)) • hd.2)) := by
        simp only [mul_assoc]
      rw [hassoc]
      exact h_hd_mem (h_tl_mem hY)

/-- Dimension-free `(1/10)`-ball Pauli-subspace conservation barrier: if `W ∈ unitary (Register N)`
maps `finitePauliMatrix Q` into `Submodule.span ℂ {finitePauliMatrix P | P ∈ S_out}`, then for every
`‖c‖ = 1` and `U ∈ unitary (Register N)` with `‖U - c • W‖ ≤ e` (`0 ≤ e ≤ 1 / 2`),
`(1 - 2 * e) ^ 2 ≤ ∑_{P ∈ S_out} ‖pauliTransferEntry U P Q‖^2`. -/
theorem subspacePreserving_tenthBall_pauliMass_ge {N : ℕ}
    {U W : Register N} (hU : U ∈ unitary (Register N)) (hW : W ∈ unitary (Register N))
    (S_out : Finset (Fin N → Option (Fin 3))) (Q : Fin N → Option (Fin 3))
    {c : ℂ} (hc : ‖c‖ = 1)
    (hsub : W * finitePauliMatrix Q * star W ∈
      Submodule.span ℂ {M : Register N | ∃ P ∈ S_out, M = finitePauliMatrix P})
    {e : ℝ} (he0 : 0 ≤ e) (he_half : e ≤ 1 / 2) (hdist : ‖U - c • W‖ ≤ e) :
    (1 - 2 * e) ^ 2 ≤ ∑ P ∈ S_out, ‖pauliTransferEntry U P Q‖ ^ 2 := by
  classical
  have hout_zero : ∀ P ∉ S_out, pauliTransferEntry W P Q = 0 := by
    intro P hP
    unfold pauliTransferEntry
    have hassoc : finitePauliMatrix P * W * finitePauliMatrix Q * star W =
        finitePauliMatrix P * (W * finitePauliMatrix Q * star W) := by
      simp only [mul_assoc]
    rw [hassoc]
    have htr0 : ∀ X ∈ Submodule.span ℂ {M : Register N | ∃ P' ∈ S_out, M = finitePauliMatrix P'},
        Matrix.trace (finitePauliMatrix P * X) = 0 := by
      intro X hX
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [mul_add, Matrix.trace_add, hx, hy, add_zero])
        (fun r x _ hx => by rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]) hX
      rintro _ ⟨P', hP', rfl⟩
      rw [trace_pauli_mul, if_neg (fun h => hP (by rwa [h]))]
    rw [htr0 _ hsub, mul_zero]
  have hW_tot : (∑ P : Fin N → Option (Fin 3), ‖pauliTransferEntry W P Q‖ ^ 2) = 1 := by
    simp_rw [pauliTransferEntry_eq_pauliCoeff]
    let M_W := W * finitePauliMatrix Q * star W
    have hMW_u : star M_W * M_W = 1 := by
      dsimp [M_W]
      have hw := Unitary.mem_iff.mp hW
      rw [star_mul, star_mul, star_star, star_finitePauliMatrix]
      calc W * (finitePauliMatrix Q * star W) * (W * finitePauliMatrix Q * star W)
          = W * finitePauliMatrix Q * (star W * W) * finitePauliMatrix Q * star W := by
            simp only [mul_assoc]
        _ = W * (finitePauliMatrix Q * finitePauliMatrix Q) * star W := by
            rw [hw.1, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [finitePauliMatrix_mul_self, mul_one, hw.2]
    have hfrob_MW : frobSq M_W = (2 : ℝ) ^ N := by
      apply Complex.ofReal_injective
      rw [ofReal_frobSq_eq_trace, hMW_u, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
      push_cast; rfl
    have hpars := frobSq_pauliCombination (pauliCoeff M_W)
    rw [sum_pauliCoeff_smul M_W, Fintype.card_fin, hfrob_MW] at hpars
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos two_pos N
    nlinarith only [hpars, h2pos]
  have hW_Sout : (∑ P ∈ S_out, ‖pauliTransferEntry W P Q‖ ^ 2) = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ S_out) (fun P _ hP => by
      rw [hout_zero P hP, norm_zero, sq, mul_zero])] at hW_tot
    exact hW_tot
  let u_vec : EuclideanSpace ℂ S_out := WithLp.toLp 2 (fun P : S_out => pauliTransferEntry U P.1 Q)
  let w_vec : EuclideanSpace ℂ S_out := WithLp.toLp 2 (fun P : S_out => pauliTransferEntry W P.1 Q)
  have hw_norm : ‖w_vec‖ = 1 := by
    have hsq : ‖w_vec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      dsimp only [w_vec]
      rw [Finset.sum_coe_sort S_out (fun P => ‖pauliTransferEntry W P Q‖ ^ 2)]
      exact hW_Sout
    nlinarith only [hsq, norm_nonneg w_vec, sq_nonneg (‖w_vec‖ - 1)]
  have hsub_sq : ‖u_vec - w_vec‖ ^ 2 ≤ (2 * e) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (∑ P : S_out, ‖(u_vec - w_vec).ofLp P‖ ^ 2) =
        ∑ P ∈ S_out, ‖pauliTransferEntry U P Q - pauliTransferEntry W P Q‖ ^ 2 := by
      simp only [u_vec, w_vec, WithLp.ofLp_sub, Pi.sub_apply]
      exact Finset.sum_coe_sort S_out
        (fun P => ‖pauliTransferEntry U P Q - pauliTransferEntry W P Q‖ ^ 2)
    have hle_univ :
        (∑ P ∈ S_out, ‖pauliTransferEntry U P Q - pauliTransferEntry W P Q‖ ^ 2) ≤
          ∑ P, ‖pauliTransferEntry U P Q - pauliTransferEntry W P Q‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hsum := sum_norm_sub_pauliTransferEntry_sq_le hU hW hc Q
    have he_sq : 4 * ‖U - c • W‖ ^ 2 ≤ (2 * e) ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hdist 2
      linarith only [hp, show (2 * e) ^ 2 = 4 * e ^ 2 by ring]
    exact h1.trans_le (hle_univ.trans (hsum.trans he_sq))
  have hsub_n : ‖u_vec - w_vec‖ ≤ 2 * e := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * e)]
    exact Real.sqrt_le_sqrt hsub_sq
  have hu_ge : 1 - 2 * e ≤ ‖u_vec‖ := by
    have htri := norm_le_insert' w_vec u_vec
    rw [hw_norm, norm_sub_rev] at htri
    linarith only [htri, hsub_n]
  have hu_sq : (1 - 2 * e) ^ 2 ≤ ‖u_vec‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith only [he_half]) hu_ge 2
  rw [EuclideanSpace.norm_sq_eq] at hu_sq
  dsimp only [u_vec] at hu_sq
  rwa [Finset.sum_coe_sort S_out (fun P => ‖pauliTransferEntry U P Q‖ ^ 2)] at hu_sq

/-- Full `2 * N`-element Jordan–Wigner Majorana Pauli label `Γ_a` (`a : Fin (2 * N)`):
`Γ_{2 k} = Z_0 ⋯ Z_{k - 1} X_k`, `Γ_{2 k + 1} = Z_0 ⋯ Z_{k - 1} Y_k`. -/
def fullJWMajoranaLabel (N : ℕ) (a : Fin (2 * N)) : Fin N → Option (Fin 3) :=
  fun i =>
    if i.val < a.val / 2 then some 2
    else if i.val = a.val / 2 then (if a.val % 2 = 0 then some 0 else some 1)
    else none

/-- Full `2 * N`-element Jordan–Wigner Majorana operator `finitePauliMatrix (fullJWMajoranaLabel N a)`. -/
def fullJWMajorana (N : ℕ) (a : Fin (2 * N)) : Register N :=
  finitePauliMatrix (fullJWMajoranaLabel N a)

theorem fullJWMajorana_sq_and_anticomm (N : ℕ) :
    (∀ a : Fin (2 * N), fullJWMajorana N a * fullJWMajorana N a = 1) ∧
    ∀ a b : Fin (2 * N), a ≠ b →
      fullJWMajorana N a * fullJWMajorana N b = -(fullJWMajorana N b * fullJWMajorana N a) := by
  refine ⟨fun a => finitePauliMatrix_mul_self (fullJWMajoranaLabel N a), ?_⟩
  have hlt_anti : ∀ a b : Fin (2 * N), a < b →
      fullJWMajorana N a * fullJWMajorana N b = -(fullJWMajorana N b * fullJWMajorana N a) := by
    intro a b hab
    unfold fullJWMajorana
    have hmul_comm : (fun s => optMul (fullJWMajoranaLabel N a s) (fullJWMajoranaLabel N b s)) =
        fun s => optMul (fullJWMajoranaLabel N b s) (fullJWMajoranaLabel N a s) :=
      funext fun s => optMul_comm _ _
    rw [finitePauliMatrix_mul, finitePauliMatrix_mul, hmul_comm]
    by_cases hdiv : a.val / 2 = b.val / 2
    · have ha_ev : a.val % 2 = 0 := by omega
      have hb_od : ¬ (b.val % 2 = 0) := by omega
      let i₀ : Fin N := ⟨a.val / 2, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest :
          (∏ i ∈ Finset.univ.erase i₀,
            optPhase (fullJWMajoranaLabel N a i) (fullJWMajoranaLabel N b i)) =
          ∏ i ∈ Finset.univ.erase i₀,
            optPhase (fullJWMajoranaLabel N b i) (fullJWMajoranaLabel N a i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i.val ≠ a.val / 2 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
        by_cases hlt : i.val < a.val / 2
        · simp [fullJWMajoranaLabel, hlt, ← hdiv]
        · simp [fullJWMajoranaLabel, hlt, hne, ← hdiv]
      have hi₀_ab : optPhase (fullJWMajoranaLabel N a i₀) (fullJWMajoranaLabel N b i₀) = Complex.I := by
        simp [fullJWMajoranaLabel, i₀, ← hdiv, ha_ev, hb_od, optPhase]
      have hi₀_ba : optPhase (fullJWMajoranaLabel N b i₀) (fullJWMajoranaLabel N a i₀) = -Complex.I := by
        simp [fullJWMajoranaLabel, i₀, ← hdiv, ha_ev, hb_od, optPhase]
      rw [hi₀_ab, hi₀_ba, hrest, neg_mul, neg_smul, neg_neg]
    · have hdiv_lt : a.val / 2 < b.val / 2 := by omega
      let i₀ : Fin N := ⟨a.val / 2, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest :
          (∏ i ∈ Finset.univ.erase i₀,
            optPhase (fullJWMajoranaLabel N a i) (fullJWMajoranaLabel N b i)) =
          ∏ i ∈ Finset.univ.erase i₀,
            optPhase (fullJWMajoranaLabel N b i) (fullJWMajoranaLabel N a i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i.val ≠ a.val / 2 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
        by_cases hlt : i.val < a.val / 2
        · have hlt_b : i.val < b.val / 2 := hlt.trans hdiv_lt
          simp [fullJWMajoranaLabel, hlt, hlt_b]
        · have hA_none : fullJWMajoranaLabel N a i = none := by simp [fullJWMajoranaLabel, hlt, hne]
          rw [hA_none]
          cases fullJWMajoranaLabel N b i <;> simp [optPhase]
      have hB_i₀ : fullJWMajoranaLabel N b i₀ = some 2 := by simp [fullJWMajoranaLabel, i₀, hdiv_lt]
      have hi₀_anti :
          optPhase (fullJWMajoranaLabel N a i₀) (fullJWMajoranaLabel N b i₀) =
            -optPhase (fullJWMajoranaLabel N b i₀) (fullJWMajoranaLabel N a i₀) := by
        rw [hB_i₀]
        simp only [fullJWMajoranaLabel, i₀, lt_irrefl, ↓reduceIte]
        by_cases hev : a.val % 2 = 0 <;> simp [hev, optPhase]
      rw [hi₀_anti, hrest, neg_mul, neg_smul]
  intro a b hab
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hlt_anti a b hlt
  · have hba := hlt_anti b a hgt
    rw [hba, neg_neg]

private def octBondPauliLbl (N : ℕ) (p : Fin 3) : Fin N → Option (Fin 3) :=
  fun i => if i.val = 0 then some p else if i.val = 1 then some 2 else none

/-- Explicit `2`-local Hermitian involution `A_{01} = (X_0 Z_1 + Y_0 Z_1 + Z_0 Z_1) / √3` on
`Register N` (`N ≥ 2`). -/
def octBondHamiltonian (N : ℕ) (_hN : 2 ≤ N) : Register N :=
  (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) •
    (finitePauliMatrix (octBondPauliLbl N 0) +
      finitePauliMatrix (octBondPauliLbl N 1) +
      finitePauliMatrix (octBondPauliLbl N 2))

private theorem duhamel_unitary_diff_le {N : ℕ}
    {H₀ V : Register N} (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • (H₀ + V)) -
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₀)‖ ≤ t * ‖V‖ := by
  have heq (H : Register N) :
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) =
        NormedSpace.exp (t • ((-Complex.I) • H)) := by
    congr 1; ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  rw [heq (H₀ + V), heq H₀]
  have h := GaloisForLFunctions.HTGeometry.selfAdjoint_unitaryEvolution_norm_sub_le
    (H₀ + V) H₀ (hH₀.add hV) hH₀ t
  rwa [abs_of_nonneg ht, add_sub_cancel_left] at h

/-- Constant-horizon (`t_⋆ = π / 3 < 2`, zero collective energy gap!) simultaneous `(1/10)`-plateau
escape from **all** unbounded-gate `N`-qubit Clifford circuits and **all** unbounded-gate standard
Jordan–Wigner Matchgate circuits (`N ≥ 2`): for any self-adjoint `H_rest` commuting with
`octBondHamiltonian N hN` and `X_0` (e.g. any many-body Hamiltonian on qubits `{2, ..., N - 1}`) and
any self-adjoint interaction `V` with `‖V‖ ≤ 1 / 30`,
`U_⋆ = exp(-i (π / 3) (octBondHamiltonian N hN + H_rest + V))` satisfies `21 / 200 < ‖U_⋆ - c • W‖`
(in particular `1 / 10 < ‖U_⋆ - c • W‖`) simultaneously for:
1. every `W ∈ unitary (Register N)` mapping `X_0` to a signed Pauli string (every `N`-qubit Clifford),
2. every Matchgate product `W = ∏_r exp(-i t_r H_r)` with `H_r ∈ cliffordQuadraticSpan (fullJWMajorana N)`
   (arbitrary gate count `s`). -/
theorem constant_horizon_clifford_and_matchgate_tenth_escape {N : ℕ} (hN : 2 ≤ N)
    {H_rest V : Register N} (hH_rest : IsSelfAdjoint H_rest) (hV : IsSelfAdjoint V)
    (hcomm_A : Commute (octBondHamiltonian N hN) H_rest)
    (hcomm_X : Commute (finitePauliMatrix (fun i : Fin N => if i.val = 0 then some 0 else none)) H_rest)
    (hV_norm : ‖V‖ ≤ 1 / 30) :
    let X₀ : Fin N → Option (Fin 3) := fun i => if i.val = 0 then some 0 else none
    let U_star : Register N :=
      NormedSpace.exp ((-Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) • (octBondHamiltonian N hN + H_rest + V))
    (∀ {W : Register N} (_hW : W ∈ unitary (Register N)) {c z₀ : ℂ} (_hc : ‖c‖ = 1) (_hz₀ : ‖z₀‖ = 1)
       (P_star : Fin N → Option (Fin 3)),
       W * finitePauliMatrix X₀ * star W = z₀ • finitePauliMatrix P_star →
       (21 / 200 : ℝ) < ‖U_star - c • W‖) ∧
    (∀ (L : List (ℝ × Register N)),
       (∀ p ∈ L, p.2 ∈ cliffordQuadraticSpan (fullJWMajorana N) ∧ IsSelfAdjoint p.2) →
       ∀ {c : ℂ}, ‖c‖ = 1 →
       let W : Register N := (L.map fun p => NormedSpace.exp ((-Complex.I * (p.1 : ℂ)) • p.2)).prod
       (21 / 200 : ℝ) < ‖U_star - c • W‖) := by
  classical
  intro X₀ U_star
  let A₀₁ := octBondHamiltonian N hN
  let lbl := octBondPauliLbl N
  let Y₀ : Fin N → Option (Fin 3) := fun i => if i.val = 0 then some 1 else none
  let Z₀ : Fin N → Option (Fin 3) := fun i => if i.val = 0 then some 2 else none
  have hA_sa : IsSelfAdjoint A₀₁ := by
    unfold A₀₁ octBondHamiltonian IsSelfAdjoint
    rw [star_smul, star_add, star_add, star_finitePauliMatrix,
      star_finitePauliMatrix, star_finitePauliMatrix, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
  have hlbl_anti {p q : Fin 3} (hpq : p ≠ q) :
      finitePauliMatrix (lbl p) * finitePauliMatrix (lbl q) +
        finitePauliMatrix (lbl q) * finitePauliMatrix (lbl p) = 0 := by
    have hmul_comm : (fun s => optMul (lbl p s) (lbl q s)) = fun s => optMul (lbl q s) (lbl p s) :=
      funext fun s => optMul_comm _ _
    rw [finitePauliMatrix_mul, finitePauliMatrix_mul, hmul_comm]
    let i₀ : Fin N := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest :
        (∏ i ∈ Finset.univ.erase i₀, optPhase (lbl p i) (lbl q i)) =
          ∏ i ∈ Finset.univ.erase i₀, optPhase (lbl q i) (lbl p i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi0 : i.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
      by_cases hi1 : i.val = 1 <;> simp [lbl, octBondPauliLbl, hi0, hi1]
    have hi₀_anti : optPhase (lbl p i₀) (lbl q i₀) = -optPhase (lbl q i₀) (lbl p i₀) := by
      simp only [lbl, octBondPauliLbl, i₀, ↓reduceIte]
      fin_cases p <;> fin_cases q <;> simp_all [optPhase]
    rw [hi₀_anti, hrest, neg_mul, neg_smul, neg_add_cancel]
  have hA_sq : A₀₁ * A₀₁ = 1 := by
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hinv3 : (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
      rw [← _root_.mul_inv_rev, ← sq, hsq3]
    dsimp [A₀₁, octBondHamiltonian]
    rw [smul_mul_smul_comm, hinv3]
    have hexp :
        (finitePauliMatrix (lbl 0) + finitePauliMatrix (lbl 1) + finitePauliMatrix (lbl 2)) *
          (finitePauliMatrix (lbl 0) + finitePauliMatrix (lbl 1) + finitePauliMatrix (lbl 2)) =
        (finitePauliMatrix (lbl 0) * finitePauliMatrix (lbl 0) +
          finitePauliMatrix (lbl 1) * finitePauliMatrix (lbl 1) +
          finitePauliMatrix (lbl 2) * finitePauliMatrix (lbl 2)) +
        (finitePauliMatrix (lbl 0) * finitePauliMatrix (lbl 1) +
          finitePauliMatrix (lbl 1) * finitePauliMatrix (lbl 0)) +
        (finitePauliMatrix (lbl 0) * finitePauliMatrix (lbl 2) +
          finitePauliMatrix (lbl 2) * finitePauliMatrix (lbl 0)) +
        (finitePauliMatrix (lbl 1) * finitePauliMatrix (lbl 2) +
          finitePauliMatrix (lbl 2) * finitePauliMatrix (lbl 1)) := by
      simp only [add_mul, mul_add]
      abel
    have h111 : (1 : Register N) + 1 + 1 = (3 : ℂ) • (1 : Register N) := by
      ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    change (((3 : ℂ)⁻¹) •
      ((finitePauliMatrix (lbl 0) + finitePauliMatrix (lbl 1) + finitePauliMatrix (lbl 2)) *
        (finitePauliMatrix (lbl 0) + finitePauliMatrix (lbl 1) + finitePauliMatrix (lbl 2)))) = 1
    rw [hexp, finitePauliMatrix_mul_self, finitePauliMatrix_mul_self, finitePauliMatrix_mul_self,
      hlbl_anti (by decide), hlbl_anti (by decide), hlbl_anti (by decide),
      add_zero, add_zero, add_zero, h111, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  haveI : NormedAlgebra ℚ (Register N) := NormedAlgebra.restrictScalars ℚ ℂ (Register N)
  let U_A : Register N := NormedSpace.exp ((-Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) • A₀₁)
  have hUA_eq : U_A = ((2 : ℂ)⁻¹) • (1 : Register N) -
      (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹) • A₀₁ := by
    let M_gen : Register N := (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) • A₀₁
    have hM_sq : M_gen * M_gen = (-(((Real.pi / 3 : ℝ) : ℂ) ^ (2 : ℕ))) • (1 : Register N) := by
      dsimp [M_gen]
      rw [smul_mul_smul_comm, hA_sq]
      congr 1
      linear_combination (((Real.pi / 3 : ℝ) : ℂ) ^ 2) * Complex.I_sq
    dsimp [U_A]
    rw [_root_.HTGeometry.exp_of_mul_self_eq_neg_sq_smul_one M_gen (Real.pi / 3) hM_sq]
    have hpi_ne : (Real.pi / 3 : ℝ) ≠ 0 := by positivity
    have hsinc : Real.sinc (Real.pi / 3) * (Real.pi / 3) = Real.sin (Real.pi / 3) := by
      rw [Real.sinc_of_ne_zero hpi_ne, div_mul_cancel₀ _ hpi_ne]
    dsimp [M_gen]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul, Real.cos_pi_div_three]
    have hsin_c : ((Real.sinc (Real.pi / 3) : ℝ) : ℂ) * (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) =
        -(Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹) := by
      calc ((Real.sinc (Real.pi / 3) : ℝ) : ℂ) * (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ))
          = -Complex.I * (((Real.sinc (Real.pi / 3) * (Real.pi / 3) : ℝ) : ℂ)) := by
            push_cast; ring
        _ = -(Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹) := by
            rw [hsinc, Real.sin_pi_div_three]; push_cast; ring
    push_cast at hsin_c ⊢
    linear_combination A₀₁ x y * hsin_c
  let U₀ : Register N := NormedSpace.exp ((-Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) • (A₀₁ + H_rest))
  have hU₀_u : U₀ ∈ unitary (Register N) := by
    have hev : U₀ = GaloisForLFunctions.HTGeometry.unitaryEvolution (A₀₁ + H_rest) (Real.pi / 3) := by
      dsimp [U₀, GaloisForLFunctions.HTGeometry.unitaryEvolution]
      congr 1; ext x y
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    rw [hev]
    exact GaloisForLFunctions.HTGeometry.unitaryEvolution_mem_unitary (hA_sa.add hH_rest) (Real.pi / 3)
  have hU₀_conj :
      U₀ * finitePauliMatrix X₀ * star U₀ =
        ((2 : ℂ)⁻¹) • (finitePauliMatrix Y₀ + finitePauliMatrix Z₀ +
          finitePauliMatrix (lbl 1) - finitePauliMatrix (lbl 2)) := by
    have hsplit : U₀ = U_A * NormedSpace.exp ((-Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) • H_rest) := by
      dsimp [U₀, U_A]; rw [smul_add]
      exact NormedSpace.exp_add_of_commute (hcomm_A.smul_left _ |>.smul_right _)
    let U_R := NormedSpace.exp ((-Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) • H_rest)
    have hUR_u : U_R * star U_R = 1 := by
      have hev : U_R = GaloisForLFunctions.HTGeometry.unitaryEvolution H_rest (Real.pi / 3) := by
        dsimp [U_R, GaloisForLFunctions.HTGeometry.unitaryEvolution]
        congr 1; ext x y
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        ring
      rw [hev]
      exact (Unitary.mem_iff.mp
        (GaloisForLFunctions.HTGeometry.unitaryEvolution_mem_unitary hH_rest (Real.pi / 3))).2
    have hcomm_UR_X : Commute (finitePauliMatrix X₀) U_R :=
      (hcomm_X.smul_right (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ))).exp_right
    have hred : U₀ * finitePauliMatrix X₀ * star U₀ = U_A * finitePauliMatrix X₀ * star U_A := by
      rw [hsplit, star_mul]
      calc U_A * U_R * finitePauliMatrix X₀ * (star U_R * star U_A)
          = U_A * (U_R * finitePauliMatrix X₀) * star U_R * star U_A := by simp only [mul_assoc]
        _ = U_A * finitePauliMatrix X₀ * (U_R * star U_R) * star U_A := by
            rw [← hcomm_UR_X.eq]; simp only [mul_assoc]
        _ = U_A * finitePauliMatrix X₀ * star U_A := by rw [hUR_u, mul_one]
    rw [hred, hUA_eq]
    let Z₁_only : Fin N → Option (Fin 3) := fun i => if i.val = 1 then some 2 else none
    have hmul_pX (p : Fin 3) :
        finitePauliMatrix (lbl p) * finitePauliMatrix X₀ =
          match p with
          | 0 => finitePauliMatrix Z₁_only
          | 1 => (-Complex.I) • finitePauliMatrix (lbl 2)
          | 2 => Complex.I • finitePauliMatrix (lbl 1) := by
      rw [finitePauliMatrix_mul]
      let i₀ : Fin N := ⟨0, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest : (∏ i ∈ Finset.univ.erase i₀, optPhase (lbl p i) (X₀ i)) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hi0 : i.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
          simp [X₀, hi0]; cases lbl p i <;> rfl
      rw [hrest, mul_one]
      rcases p with ⟨_ | _ | _ | p_val, hp_lt⟩
      · change (optPhase (lbl 0 i₀) (X₀ i₀)) •
            finitePauliMatrix (fun s => optMul (lbl 0 s) (X₀ s)) = finitePauliMatrix Z₁_only
        have hph : optPhase (lbl 0 i₀) (X₀ i₀) = 1 := rfl
        rw [hph, one_smul]; apply congrArg finitePauliMatrix; funext i
        by_cases hi0 : i.val = 0
        · simp [lbl, octBondPauliLbl, Z₁_only, X₀, hi0, optMul]
        · by_cases hi1 : i.val = 1 <;>
            simp [lbl, octBondPauliLbl, Z₁_only, X₀, hi0, hi1, optMul]
      · change (optPhase (lbl 1 i₀) (X₀ i₀)) •
            finitePauliMatrix (fun s => optMul (lbl 1 s) (X₀ s)) =
          (-Complex.I) • finitePauliMatrix (lbl 2)
        have hph : optPhase (lbl 1 i₀) (X₀ i₀) = -Complex.I := rfl
        rw [hph]; congr 1; apply congrArg finitePauliMatrix; funext i
        by_cases hi0 : i.val = 0
        · simp [lbl, octBondPauliLbl, X₀, hi0, optMul]
        · by_cases hi1 : i.val = 1 <;>
            simp [lbl, octBondPauliLbl, X₀, hi0, hi1, optMul]
      · change (optPhase (lbl 2 i₀) (X₀ i₀)) •
            finitePauliMatrix (fun s => optMul (lbl 2 s) (X₀ s)) =
          Complex.I • finitePauliMatrix (lbl 1)
        have hph : optPhase (lbl 2 i₀) (X₀ i₀) = Complex.I := rfl
        rw [hph]; congr 1; apply congrArg finitePauliMatrix; funext i
        by_cases hi0 : i.val = 0
        · simp [lbl, octBondPauliLbl, X₀, hi0, optMul]
        · by_cases hi1 : i.val = 1 <;>
            simp [lbl, octBondPauliLbl, X₀, hi0, hi1, optMul]
      · omega
    have hmul_Xp (p : Fin 3) :
        finitePauliMatrix X₀ * finitePauliMatrix (lbl p) =
          match p with
          | 0 => finitePauliMatrix Z₁_only
          | 1 => Complex.I • finitePauliMatrix (lbl 2)
          | 2 => (-Complex.I) • finitePauliMatrix (lbl 1) := by
      have hst := congrArg star (hmul_pX p)
      rw [star_mul, star_finitePauliMatrix, star_finitePauliMatrix] at hst
      rw [hst]
      rcases p with ⟨_ | _ | _ | p_val, hp_lt⟩
      · exact star_finitePauliMatrix Z₁_only
      · change star ((-Complex.I) • finitePauliMatrix (lbl 2)) =
          Complex.I • finitePauliMatrix (lbl 2)
        rw [star_smul, star_finitePauliMatrix]; simp
      · change star (Complex.I • finitePauliMatrix (lbl 1)) =
          (-Complex.I) • finitePauliMatrix (lbl 1)
        rw [star_smul, star_finitePauliMatrix]; simp
      · omega
    have hmul_Z1_p (p : Fin 3) :
        finitePauliMatrix Z₁_only * finitePauliMatrix (lbl p) =
          match p with
          | 0 => finitePauliMatrix X₀
          | 1 => finitePauliMatrix Y₀
          | 2 => finitePauliMatrix Z₀ := by
      rw [finitePauliMatrix_mul]
      let i₁ : Fin N := ⟨1, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
      have hrest : (∏ i ∈ Finset.univ.erase i₁, optPhase (Z₁_only i) (lbl p i)) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hi1 : i.val ≠ 1 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
          simp [Z₁_only, hi1, optPhase]
      have hph1 : optPhase (Z₁_only i₁) (lbl p i₁) = 1 := by
        simp [Z₁_only, lbl, octBondPauliLbl, i₁, optPhase]
      rw [hrest, hph1, mul_one, one_smul]
      rcases p with ⟨_ | _ | _ | p_val, hp_lt⟩
      · change finitePauliMatrix (fun s => optMul (Z₁_only s) (lbl 0 s)) = finitePauliMatrix X₀
        apply congrArg finitePauliMatrix; funext i
        by_cases hi0 : i.val = 0
        · simp [Z₁_only, lbl, octBondPauliLbl, X₀, hi0, optMul]
        · by_cases hi1 : i.val = 1 <;>
            simp [Z₁_only, lbl, octBondPauliLbl, X₀, hi0, hi1, optMul]
      · change finitePauliMatrix (fun s => optMul (Z₁_only s) (lbl 1 s)) = finitePauliMatrix Y₀
        apply congrArg finitePauliMatrix; funext i
        by_cases hi0 : i.val = 0
        · simp [Z₁_only, lbl, octBondPauliLbl, Y₀, hi0, optMul]
        · by_cases hi1 : i.val = 1 <;>
            simp [Z₁_only, lbl, octBondPauliLbl, Y₀, hi0, hi1, optMul]
      · change finitePauliMatrix (fun s => optMul (Z₁_only s) (lbl 2 s)) = finitePauliMatrix Z₀
        apply congrArg finitePauliMatrix; funext i
        by_cases hi0 : i.val = 0
        · simp [Z₁_only, lbl, octBondPauliLbl, Z₀, hi0, optMul]
        · by_cases hi1 : i.val = 1 <;>
            simp [Z₁_only, lbl, octBondPauliLbl, Z₀, hi0, hi1, optMul]
      · omega
    have hmul_lbl2_p (p : Fin 3) :
        finitePauliMatrix (lbl 2) * finitePauliMatrix (lbl p) =
          match p with
          | 0 => Complex.I • finitePauliMatrix Y₀
          | 1 => (-Complex.I) • finitePauliMatrix X₀
          | 2 => 1 := by
      rcases p with ⟨_ | _ | _ | p_val, hp_lt⟩
      · change finitePauliMatrix (lbl 2) * finitePauliMatrix (lbl 0) =
          Complex.I • finitePauliMatrix Y₀
        rw [finitePauliMatrix_mul]
        let i₀ : Fin N := ⟨0, by omega⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hr : (∏ i ∈ Finset.univ.erase i₀, optPhase (lbl 2 i) (lbl 0 i)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hi0 : i.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
            by_cases hi1 : i.val = 1 <;> simp [lbl, octBondPauliLbl, hi0, hi1, optPhase]
        have hp0 : optPhase (lbl 2 i₀) (lbl 0 i₀) = Complex.I := rfl
        rw [hr, hp0, mul_one]; congr 1; apply congrArg finitePauliMatrix; funext i
        by_cases hi0 : i.val = 0
        · simp [lbl, octBondPauliLbl, Y₀, hi0, optMul]
        · by_cases hi1 : i.val = 1 <;>
            simp [lbl, octBondPauliLbl, Y₀, hi0, hi1, optMul]
      · change finitePauliMatrix (lbl 2) * finitePauliMatrix (lbl 1) =
          (-Complex.I) • finitePauliMatrix X₀
        rw [finitePauliMatrix_mul]
        let i₀ : Fin N := ⟨0, by omega⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hr : (∏ i ∈ Finset.univ.erase i₀, optPhase (lbl 2 i) (lbl 1 i)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hi0 : i.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
            by_cases hi1 : i.val = 1 <;> simp [lbl, octBondPauliLbl, hi0, hi1, optPhase]
        have hp0 : optPhase (lbl 2 i₀) (lbl 1 i₀) = -Complex.I := rfl
        rw [hr, hp0, mul_one]; congr 1; apply congrArg finitePauliMatrix; funext i
        by_cases hi0 : i.val = 0
        · simp [lbl, octBondPauliLbl, X₀, hi0, optMul]
        · by_cases hi1 : i.val = 1 <;>
            simp [lbl, octBondPauliLbl, X₀, hi0, hi1, optMul]
      · exact finitePauliMatrix_mul_self (lbl 2)
      · omega
    have hmul_lbl1_p (p : Fin 3) :
        finitePauliMatrix (lbl 1) * finitePauliMatrix (lbl p) =
          match p with
          | 0 => (-Complex.I) • finitePauliMatrix Z₀
          | 1 => 1
          | 2 => Complex.I • finitePauliMatrix X₀ := by
      rcases p with ⟨_ | _ | _ | p_val, hp_lt⟩
      · change finitePauliMatrix (lbl 1) * finitePauliMatrix (lbl 0) =
          (-Complex.I) • finitePauliMatrix Z₀
        rw [finitePauliMatrix_mul]
        let i₀ : Fin N := ⟨0, by omega⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hr : (∏ i ∈ Finset.univ.erase i₀, optPhase (lbl 1 i) (lbl 0 i)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hi0 : i.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
            by_cases hi1 : i.val = 1 <;> simp [lbl, octBondPauliLbl, hi0, hi1, optPhase]
        have hp0 : optPhase (lbl 1 i₀) (lbl 0 i₀) = -Complex.I := rfl
        rw [hr, hp0, mul_one]; congr 1; apply congrArg finitePauliMatrix; funext i
        by_cases hi0 : i.val = 0
        · simp [lbl, octBondPauliLbl, Z₀, hi0, optMul]
        · by_cases hi1 : i.val = 1 <;>
            simp [lbl, octBondPauliLbl, Z₀, hi0, hi1, optMul]
      · exact finitePauliMatrix_mul_self (lbl 1)
      · change finitePauliMatrix (lbl 1) * finitePauliMatrix (lbl 2) =
          Complex.I • finitePauliMatrix X₀
        rw [finitePauliMatrix_mul]
        let i₀ : Fin N := ⟨0, by omega⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hr : (∏ i ∈ Finset.univ.erase i₀, optPhase (lbl 1 i) (lbl 2 i)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hi0 : i.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
            by_cases hi1 : i.val = 1 <;> simp [lbl, octBondPauliLbl, hi0, hi1, optPhase]
        have hp0 : optPhase (lbl 1 i₀) (lbl 2 i₀) = Complex.I := rfl
        rw [hr, hp0, mul_one]; congr 1; apply congrArg finitePauliMatrix; funext i
        by_cases hi0 : i.val = 0
        · simp [lbl, octBondPauliLbl, X₀, hi0, optMul]
        · by_cases hi1 : i.val = 1 <;>
            simp [lbl, octBondPauliLbl, X₀, hi0, hi1, optMul]
      · omega
    have hsqrt_cancel : ((Real.sqrt 3 : ℝ) : ℂ) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = 1 :=
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
    let S_sum := finitePauliMatrix (lbl 0) + finitePauliMatrix (lbl 1) + finitePauliMatrix (lbl 2)
    have hSXS : S_sum * (finitePauliMatrix X₀ * S_sum) =
        -(finitePauliMatrix X₀) + (2 : ℂ) • finitePauliMatrix Y₀ + (2 : ℂ) • finitePauliMatrix Z₀ := by
      have hSX : S_sum * finitePauliMatrix X₀ =
          finitePauliMatrix Z₁_only + (-Complex.I) • finitePauliMatrix (lbl 2) +
            Complex.I • finitePauliMatrix (lbl 1) := by
        dsimp [S_sum]
        rw [add_mul, add_mul, hmul_pX 0, hmul_pX 1, hmul_pX 2]
      rw [← mul_assoc, hSX]
      dsimp [S_sum]
      simp only [add_mul, mul_add, Matrix.smul_mul, smul_smul,
        hmul_Z1_p 0, hmul_Z1_p 1, hmul_Z1_p 2,
        hmul_lbl2_p 0, hmul_lbl2_p 1, hmul_lbl2_p 2,
        hmul_lbl1_p 0, hmul_lbl1_p 1, hmul_lbl1_p 2]
      have hi1 : (-Complex.I) * Complex.I = (1 : ℂ) := by linear_combination -Complex.I_sq
      have hi2 : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by linear_combination Complex.I_sq
      have hi3 : Complex.I * (-Complex.I) = (1 : ℂ) := by linear_combination -Complex.I_sq
      have hi4 : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
      rw [hi1, hi2, hi3, hi4]
      ext x y
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hcomm_SX : S_sum * finitePauliMatrix X₀ - finitePauliMatrix X₀ * S_sum =
        (2 * Complex.I) • finitePauliMatrix (lbl 1) - (2 * Complex.I) • finitePauliMatrix (lbl 2) := by
      dsimp [S_sum]
      rw [add_mul, add_mul, mul_add, mul_add,
        hmul_pX 0, hmul_pX 1, hmul_pX 2, hmul_Xp 0, hmul_Xp 1, hmul_Xp 2]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hstar_half :
        star (((2 : ℂ)⁻¹) • (1 : Register N) -
          (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹) • A₀₁) =
        ((2 : ℂ)⁻¹) • (1 : Register N) +
          (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹) • A₀₁ := by
      rw [star_sub, star_smul, star_smul, star_one, hA_sa.star_eq]
      have hs1 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
      have hs2 : star (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹) =
          -(Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹) := by
        simp [mul_comm]
      rw [hs1, hs2, neg_smul, sub_neg_eq_add]
    rw [hstar_half]
    have hA_def : (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹) • A₀₁ =
        (Complex.I * (2 : ℂ)⁻¹) • S_sum := by
      dsimp [A₀₁, octBondHamiltonian, S_sum]
      rw [smul_smul]
      congr 1
      linear_combination (Complex.I * (2 : ℂ)⁻¹) * hsqrt_cancel
    rw [hA_def]
    have hexp_conj :
        (((2 : ℂ)⁻¹) • (1 : Register N) - (Complex.I * (2 : ℂ)⁻¹) • S_sum) *
          finitePauliMatrix X₀ *
          (((2 : ℂ)⁻¹) • (1 : Register N) + (Complex.I * (2 : ℂ)⁻¹) • S_sum) =
        ((4 : ℂ)⁻¹) • finitePauliMatrix X₀ -
          (Complex.I * (4 : ℂ)⁻¹) • (S_sum * finitePauliMatrix X₀ - finitePauliMatrix X₀ * S_sum) +
          ((4 : ℂ)⁻¹) • (S_sum * (finitePauliMatrix X₀ * S_sum)) := by
      simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        smul_smul, mul_assoc]
      have hisq : -(Complex.I * (2 : ℂ)⁻¹) * (Complex.I * (2 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by
        linear_combination (-(4 : ℂ)⁻¹) * Complex.I_sq
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (S_sum * (finitePauliMatrix X₀ * S_sum)) x y * hisq
    rw [hexp_conj, hcomm_SX, hSXS]
    have hi_c : (Complex.I * (4 : ℂ)⁻¹) * (2 * Complex.I) = -((2 : ℂ)⁻¹) := by
      linear_combination (2 : ℂ)⁻¹ * Complex.I_sq
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination
      (finitePauliMatrix (lbl 2) x y - finitePauliMatrix (lbl 1) x y) * hi_c
  have h4_distinct :
      Y₀ ≠ Z₀ ∧ Y₀ ≠ lbl 1 ∧ Y₀ ≠ lbl 2 ∧ Z₀ ≠ lbl 1 ∧ Z₀ ≠ lbl 2 ∧ lbl 1 ≠ lbl 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrFun h ⟨0, by omega⟩; simp [Y₀, Z₀] at this
    · intro h; have := congrFun h ⟨1, by omega⟩; simp [Y₀, lbl, octBondPauliLbl] at this
    · intro h; have := congrFun h ⟨1, by omega⟩; simp [Y₀, lbl, octBondPauliLbl] at this
    · intro h; have := congrFun h ⟨1, by omega⟩; simp [Z₀, lbl, octBondPauliLbl] at this
    · intro h; have := congrFun h ⟨1, by omega⟩; simp [Z₀, lbl, octBondPauliLbl] at this
    · intro h; have := congrFun h ⟨0, by omega⟩; simp [lbl, octBondPauliLbl] at this
  have hU₀_entry (P : Fin N → Option (Fin 3)) :
      pauliTransferEntry U₀ P X₀ =
        if P = Y₀ then (2 : ℂ)⁻¹
        else if P = Z₀ then (2 : ℂ)⁻¹
        else if P = lbl 1 then (2 : ℂ)⁻¹
        else if P = lbl 2 then -((2 : ℂ)⁻¹)
        else 0 := by
    unfold pauliTransferEntry
    have hassoc : finitePauliMatrix P * U₀ * finitePauliMatrix X₀ * star U₀ =
        finitePauliMatrix P * (U₀ * finitePauliMatrix X₀ * star U₀) := by
      simp only [mul_assoc]
    rw [hassoc, hU₀_conj, Matrix.mul_smul, Matrix.trace_smul, sub_eq_add_neg,
      mul_add, mul_add, mul_add, mul_neg,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_neg,
      trace_pauli_mul, trace_pauli_mul, trace_pauli_mul, trace_pauli_mul,
      Fintype.card_fin, smul_eq_mul]
    rcases h4_distinct with ⟨h12, h13, h14, h23, h24, h34⟩
    have h2ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    by_cases hP1 : P = Y₀
    · subst hP1
      simp only [↓reduceIte, if_neg h12, if_neg h13, if_neg h14, add_zero, neg_zero]
      rw [mul_comm ((2 : ℂ)⁻¹), inv_mul_cancel_left₀ h2ne]
    · by_cases hP2 : P = Z₀
      · subst hP2
        simp only [if_neg hP1, ↓reduceIte, if_neg h23, if_neg h24, zero_add, add_zero, neg_zero]
        rw [mul_comm ((2 : ℂ)⁻¹), inv_mul_cancel_left₀ h2ne]
      · by_cases hP3 : P = lbl 1
        · subst hP3
          simp only [if_neg hP1, if_neg hP2, ↓reduceIte, if_neg h34, zero_add, add_zero, neg_zero]
          rw [mul_comm ((2 : ℂ)⁻¹), inv_mul_cancel_left₀ h2ne]
        · by_cases hP4 : P = lbl 2
          · subst hP4
            simp only [if_neg hP1, if_neg hP2, if_neg hP3, ↓reduceIte, zero_add]
            calc ((2 : ℂ) ^ N)⁻¹ * ((2 : ℂ)⁻¹ * -(2 : ℂ) ^ N)
                = -((2 : ℂ)⁻¹ * (((2 : ℂ) ^ N)⁻¹ * (2 : ℂ) ^ N)) := by ring
              _ = -((2 : ℂ)⁻¹) := by rw [inv_mul_cancel₀ h2ne, mul_one]
          · simp [hP1, hP2, hP3, hP4]
  have hU₀_fourth :
      (∑ P : Fin N → Option (Fin 3), ‖pauliTransferEntry U₀ P X₀‖ ^ 4) = 1 / 4 := by
    let S₄ : Finset (Fin N → Option (Fin 3)) := {Y₀, Z₀, lbl 1, lbl 2}
    rw [← Finset.sum_subset (Finset.subset_univ S₄)]
    · rcases h4_distinct with ⟨h12, h13, h14, h23, h24, h34⟩
      have hcard_ins1 : Y₀ ∉ ({Z₀, lbl 1, lbl 2} : Finset _) := by simp [h12, h13, h14]
      have hcard_ins2 : Z₀ ∉ ({lbl 1, lbl 2} : Finset _) := by simp [h23, h24]
      have hcard_ins3 : lbl 1 ∉ ({lbl 2} : Finset _) := by simp [h34]
      dsimp [S₄]
      rw [Finset.sum_insert hcard_ins1, Finset.sum_insert hcard_ins2,
        Finset.sum_insert hcard_ins3, Finset.sum_singleton]
      rw [hU₀_entry Y₀, hU₀_entry Z₀, hU₀_entry (lbl 1), hU₀_entry (lbl 2)]
      simp only [↓reduceIte, if_neg h12.symm, if_neg h13.symm, if_neg h23.symm,
        if_neg h14.symm, if_neg h24.symm, if_neg h34.symm]
      norm_num
    · intro P _ hnot
      simp only [S₄, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hU₀_entry P, if_neg hnot.1, if_neg hnot.2.1, if_neg hnot.2.2.1, if_neg hnot.2.2.2,
        norm_zero]
      norm_num
  let S_JW : Finset (Fin N → Option (Fin 3)) := Finset.univ.image (fullJWMajoranaLabel N)
  have hY₀_in_JW : Y₀ ∈ S_JW := by
    refine Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi0 : i.val = 0
    · simp [fullJWMajoranaLabel, Y₀, hi0]
    · have hnlt : ¬ (i.val < 0) := by omega
      simp [fullJWMajoranaLabel, Y₀, hi0, hnlt]
  have hZ₀_not_JW : Z₀ ∉ S_JW := by
    intro hm
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
    by_cases ha0 : a.val / 2 = 0
    · have h0 := congrFun ha ⟨0, by omega⟩
      simp only [fullJWMajoranaLabel, ha0, lt_irrefl, ↓reduceIte, Z₀] at h0
      by_cases hev : a.val % 2 = 0 <;> simp [hev] at h0
    · have hk_lt : a.val / 2 < N := by omega
      have hk := congrFun ha ⟨a.val / 2, hk_lt⟩
      simp only [fullJWMajoranaLabel, lt_irrefl, ↓reduceIte, Z₀, ha0] at hk
      by_cases hev : a.val % 2 = 0 <;> simp [hev] at hk
  have hlbl1_not_JW : lbl 1 ∉ S_JW := by
    intro hm
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
    by_cases ha0 : a.val / 2 = 0
    · have h1 := congrFun ha ⟨1, by omega⟩
      simp [fullJWMajoranaLabel, ha0, lbl, octBondPauliLbl] at h1
    · have h0 := congrFun ha ⟨0, by omega⟩
      have hpos : 0 < a.val / 2 := by omega
      simp [fullJWMajoranaLabel, hpos, lbl, octBondPauliLbl] at h0
  have hlbl2_not_JW : lbl 2 ∉ S_JW := by
    intro hm
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
    by_cases ha0 : a.val / 2 = 0
    · have h0 := congrFun ha ⟨0, by omega⟩
      simp only [fullJWMajoranaLabel, ha0, lt_irrefl, ↓reduceIte, lbl, octBondPauliLbl] at h0
      by_cases hev : a.val % 2 = 0 <;> simp [hev] at h0
    · have h1 := congrFun ha ⟨1, by omega⟩
      by_cases ha1 : a.val / 2 = 1
      · simp only [fullJWMajoranaLabel, ha1, show ¬ (1 < 1) by omega, ↓reduceIte, lbl,
          octBondPauliLbl, show (1 : ℕ) ≠ 0 by decide] at h1
        by_cases hev : a.val % 2 = 0 <;> simp [hev] at h1
      · have hk_lt : a.val / 2 < N := by omega
        have hk := congrFun ha ⟨a.val / 2, hk_lt⟩
        have hne0 : a.val / 2 ≠ 0 := by omega
        have hne1 : a.val / 2 ≠ 1 := by omega
        simp only [fullJWMajoranaLabel, lt_irrefl, ↓reduceIte, lbl, octBondPauliLbl, hne0, hne1] at hk
        by_cases hev : a.val % 2 = 0 <;> simp [hev] at hk
  have hU₀_JW_mass :
      (∑ P ∈ S_JW, ‖pauliTransferEntry U₀ P X₀‖ ^ 2) = 1 / 4 := by
    rw [Finset.sum_eq_single Y₀]
    · rw [hU₀_entry Y₀, if_pos rfl, norm_inv, Complex.norm_ofNat]; norm_num
    · intro P hP_JW hPY₀
      have hPZ₀ : P ≠ Z₀ := fun h => hZ₀_not_JW (h ▸ hP_JW)
      have hPl1 : P ≠ lbl 1 := fun h => hlbl1_not_JW (h ▸ hP_JW)
      have hPl2 : P ≠ lbl 2 := fun h => hlbl2_not_JW (h ▸ hP_JW)
      rw [hU₀_entry P, if_neg hPY₀, if_neg hPZ₀, if_neg hPl1, if_neg hPl2, norm_zero]; norm_num
    · intro hc; exact absurd hY₀_in_JW hc
  have hduh : ‖U_star - U₀‖ < 7 / 200 := by
    have hle := duhamel_unitary_diff_le (hA_sa.add hH_rest) hV
      (show (0 : ℝ) ≤ Real.pi / 3 by positivity)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hmul : (Real.pi / 3) * ‖V‖ ≤ (Real.pi / 3) * (1 / 30) :=
      mul_le_mul_of_nonneg_left hV_norm (by positivity)
    have hstrict : (Real.pi / 3) * (1 / 30) < 7 / 200 := by linarith only [hpi]
    exact (hle.trans hmul).trans_lt hstrict
  refine ⟨fun {W} hW {c z₀} hc hz₀ P_star hW_conj => ?_, fun L hL {c} hc => ?_⟩
  · have hU₀_dist : (7 / 50 : ℝ) < ‖U₀ - c • W‖ := by
      by_contra hle
      push Not at hle
      have hbar := clifford_tenthBall_pauliFourthMoment_ge hU₀_u hW hz₀ hc hW_conj
        (by norm_num : (0 : ℝ) ≤ 7 / 50) (by norm_num : (7 / 50 : ℝ) ≤ 1 / 2) hle
      rw [hU₀_fourth] at hbar
      norm_num at hbar
    have htri : ‖U₀ - c • W‖ ≤ ‖U_star - U₀‖ + ‖U_star - c • W‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub U₀ U_star (c • W)
      rwa [norm_sub_rev U₀ U_star] at h
    linarith only [hU₀_dist, hduh, htri]
  · let W : Register N := (L.map fun p => NormedSpace.exp ((-Complex.I * (p.1 : ℂ)) • p.2)).prod
    obtain ⟨hW_u, hW_pres⟩ := matchgateProduct_unitary_and_preserves_cliffordLinearSpan
      (fullJWMajorana N) (fullJWMajorana_sq_and_anticomm N).1 (fullJWMajorana_sq_and_anticomm N).2 L hL
    have hX₀_mem : finitePauliMatrix X₀ ∈ cliffordLinearSpan (fullJWMajorana N) := by
      have heq0 : X₀ = fullJWMajoranaLabel N ⟨0, by omega⟩ := by
        funext i
        by_cases hi0 : i.val = 0
        · simp [X₀, fullJWMajoranaLabel, hi0]
        · have hnlt : ¬ (i.val < 0) := by omega
          simp [X₀, fullJWMajoranaLabel, hi0, hnlt]
      rw [heq0]
      exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
    have hspan_eq :
        cliffordLinearSpan (fullJWMajorana N) =
          Submodule.span ℂ {M : Register N | ∃ P ∈ S_JW, M = finitePauliMatrix P} := by
      unfold cliffordLinearSpan
      have hset_eq : Set.range (fullJWMajorana N) =
          {M : Register N | ∃ P ∈ S_JW, M = finitePauliMatrix P} := by
        ext M
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨fullJWMajoranaLabel N a,
            Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, rfl⟩
        · rintro ⟨P, hP, rfl⟩
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hP
          exact ⟨a, rfl⟩
      rw [hset_eq]
    have hW_sub : W * finitePauliMatrix X₀ * star W ∈
        Submodule.span ℂ {M : Register N | ∃ P ∈ S_JW, M = finitePauliMatrix P} := by
      rw [← hspan_eq]
      exact hW_pres hX₀_mem
    have hU₀_dist : (7 / 50 : ℝ) < ‖U₀ - c • W‖ := by
      by_contra hle
      push Not at hle
      have hbar := subspacePreserving_tenthBall_pauliMass_ge hU₀_u hW_u S_JW X₀ hc hW_sub
        (by norm_num : (0 : ℝ) ≤ 7 / 50) (by norm_num : (7 / 50 : ℝ) ≤ 1 / 2) hle
      rw [hU₀_JW_mass] at hbar
      norm_num at hbar
    have htri : ‖U₀ - c • W‖ ≤ ‖U_star - U₀‖ + ‖U_star - c • W‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub U₀ U_star (c • W)
      rwa [norm_sub_rev U₀ U_star] at h
    linarith only [hU₀_dist, hduh, htri]

#print axioms pauliTransferEntry_eq_pauliCoeff
#print axioms twoQubitCircuit_pauliWeight_tail_eq_zero
#print axioms exists_linearGate_pauliMagic_and_weight_saturation
#print axioms unitary_pauliTransfer_mem_circuitSpan
#print axioms sum_norm_sub_pauliTransferEntry_sq_le
#print axioms clifford_tenthBall_pauliFourthMoment_ge
#print axioms matchgateProduct_unitary_and_preserves_cliffordLinearSpan
#print axioms subspacePreserving_tenthBall_pauliMass_ge
#print axioms fullJWMajorana_sq_and_anticomm
#print axioms constant_horizon_clifford_and_matchgate_tenth_escape

end
end GaloisForLFunctions.HTGeometry.AccuracyScales.TenthPlateau
