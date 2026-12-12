import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Dimers.Lifts
import GaloisForLFunctions.HTGeometry.SiteFactorQubitPauliWeightLaw
import GaloisForLFunctions.HTGeometry.ChainPauliFinEscape

/-! # Simultaneous basis change on a matching

The transformed Hamiltonian is still physical. Each of its
summands is traceless and supported on one edge. -/
open Finset Matrix
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers
noncomputable section
variable {K n : ℕ}


private theorem local_span (S : Finset (Fin K)) {M : Reg K} (hm : M.IsHermitian)
    (hs : IsSiteSupported S M) (ht : M.trace=0)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i.val ≤ j.val+1) :
    M ∈ pauliChainSpan K := by
  obtain ⟨c,hc⟩ := exists_real_pauli_expansion_of_isSiteSupported S hm hs
  have h (A : Finset (S → Option (Fin 3))) :
      ∃ z : ℝ, (∑ P ∈ A, c P • finitePauliMatrix (extendPacketPauliLabel S P)) -
        z • (1:Reg K) ∈ pauliChainSpan K := by
    induction A using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | insert P A ha ih =>
      obtain ⟨z,hz⟩ := ih
      rw [sum_insert ha]
      by_cases he : extendPacketPauliLabel S P = pauliIdentityLabel K
      · refine ⟨c P+z,?_⟩
        rw [he,finitePauliMatrix_pauliIdentityLabel,add_smul,add_sub_add_left_eq_sub]
        exact hz
      refine ⟨z,?_⟩
      rw [add_sub_assoc]
      apply Submodule.add_mem _ _ hz
      apply Submodule.smul_mem
      apply finitePauliMatrix_mem_pauliLabelSpan _ he
      intro i j hi hj
      exact hp i (by by_contra h;exact hi (extendPacketPauliLabel_notMem S P h))
        j (by by_contra h;exact hj (extendPacketPauliLabel_notMem S P h))
  obtain ⟨z,hz⟩ := h univ
  rw [←hc] at hz
  have h₀ := trace_eq_zero_of_mem_pauliChainSpan hz
  rw [trace_sub,ht,trace_smul,trace_one,Complex.real_smul,zero_sub,neg_eq_zero] at h₀
  have hh : (Fintype.card (Config K):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h' : z=0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right hh)
  rwa [h',zero_smul,sub_zero] at hz

theorem conjugated_onsite {i : Node n} {U : Reg (n+2)} (hu : U ∈ unitary _)
    {e : Edge n} (h : IsSiteSupported (sites e) (U*obs i 2*star U)) :
    U*obs i 2*star U ∈ pauliChainSpan (n+2) := by
  refine local_span (sites e) ?_ h ?_ ?_
  · have he : star (obs i 2) = obs i 2 := finitePauliMatrix_isHermitian _
    change star (U*obs i 2*star U) = _
    rw [star_mul,star_mul,star_star,he,mul_assoc]
  · rw [trace_mul_comm,←mul_assoc,(Unitary.mem_iff.mp hu).1,one_mul]
    exact finitePauliMatrix_trace_eq_zero_of_ne_identity _ (pathWord_ne_identity (.inl (i,2)))
  intro s hs t ht
  simp only [sites,mem_insert,mem_singleton] at hs ht
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    simp only [Fin.val_succ,Fin.val_castSucc] <;> omega

def acts (E : Finset (Edge n)) (U : Reg (n+2)) :=
  U ∈ unitary _ ∧
    (∀ S, (∀ e ∈ E, Disjoint S (sites e)) → ∀ X : Reg (n+2), IsSiteSupported S X →
      Commute U X) ∧
    ∀ e ∈ E, ∀ X : Reg (n+2), IsSiteSupported (sites e) X →
      U*X*star U=lift e gate*X*star (lift e gate) ∧
      star U*X*U=star (lift e gate)*X*lift e gate

private theorem fix {U X : Reg K} (hu : U ∈ unitary _) (hc : Commute U X) :
    U*X*star U=X ∧ star U*X*U=X := by
  constructor
  · rw [hc.eq,mul_assoc,(Unitary.mem_iff.mp hu).2,mul_one]
  rw [mul_assoc,←hc.eq,←mul_assoc,(Unitary.mem_iff.mp hu).1,one_mul]

private theorem order {U V X : Reg K} (hv : V ∈ unitary _) (hc : Commute U V) (hx : Commute V X) :
    U*V*X*star (U*V)=U*X*star U ∧ star (U*V)*X*(U*V)=star U*X*U := by
  constructor
  · rw [star_mul,mul_assoc U V,←mul_assoc _ (star V),mul_assoc U (V*X),
      (fix hv hx).1]
  rw [hc.eq,star_mul,mul_assoc (star U),mul_assoc (star U),←mul_assoc (star V*X),
    (fix hv hx).2]

theorem matching (E : Finset (Edge n))
    (hd : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → Disjoint (sites i) (sites j)) :
    ∃ U, acts E U := by
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨1,one_mem _,fun _ _ _ _ => Commute.one_left _,?_⟩
    simp
  | insert e E he ih =>
    have hd' (i) (hi : i ∈ E) : Disjoint (sites e) (sites i) :=
      hd e (mem_insert_self ..) i (mem_insert_of_mem hi) (fun h => he (h.symm ▸ hi))
    obtain ⟨V,hv,ho,ha⟩ := ih (fun i hi j hj =>
      hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    let U := lift e gate
    have hu : U ∈ unitary _ := unitary_lift _
    have hs : IsSiteSupported (sites e) U := supported_lift ..
    have hc : Commute V U := ho _ hd' U hs
    refine ⟨U*V,mul_mem hu hv,?_,?_⟩
    · intro S hS X hx
      exact (commute_of_isSiteSupported_disjoint (hS e (mem_insert_self ..)).symm hs hx).mul_left
        (ho _ (fun j hj => hS j (mem_insert_of_mem hj)) X hx)
    intro i hi X hx
    rcases mem_insert.mp hi with rfl|hi
    · exact order hv hc.symm (ho _ hd' X hx)
    rw [←hc.eq]
    have h := order hu hc (commute_of_isSiteSupported_disjoint (hd' i hi) hs hx)
    exact ⟨h.1.trans (ha i hi X hx).1,h.2.trans (ha i hi X hx).2⟩

theorem acts.edge {E : Finset (Edge n)} {U : Reg (n+2)} (hu : acts E U)
    {e : Edge n} (he : e ∈ E) {i : Node n} (hi : i ∈ sites e) (q : Fin 3) :
    IsSiteSupported (sites e) (U*obs i q*star U) ∧
    IsSiteSupported (sites e) (star U*obs i q*U) := by
  obtain ⟨hl,hr⟩ := hu.2.2 e he _ (placed hi q)
  have h := supported_lift e gate
  rw [hl,hr,Matrix.star_eq_conjTranspose]
  exact ⟨(h.matrix_mul (placed hi q)).matrix_mul h.conjTranspose,
    (h.conjTranspose.matrix_mul (placed hi q)).matrix_mul h⟩

theorem acts.single {E : Finset (Edge n)} {U : Reg (n+2)} (hu : acts E U)
    {i : Node n} (hi : ∀ e ∈ E, i ∉ sites e) (q : Fin 3) :
    U*obs i q*star U=obs i q ∧ star U*obs i q*U=obs i q :=
  fix hu.1 (hu.2.1 {i} (fun j hj => disjoint_singleton_left.mpr (hi j hj)) _
    (placed (mem_singleton_self i) q))

theorem acts.onsite {E : Finset (Edge n)} {U : Reg (n+2)} (hu : acts E U)
    (i : Node n) : U*obs i 2*star U ∈ pauliChainSpan (n+2) := by
  by_cases h : ∃ e ∈ E, i ∈ sites e
  · obtain ⟨e,he,hi⟩ := h
    exact conjugated_onsite hu.1 (hu.edge he hi 2).1
  push Not at h
  rw [(hu.single h 2).1]
  exact finitePauliMatrix_mem_pauliLabelSpan (onsiteWord_isChainLabel i 2)
    (pathWord_ne_identity (.inl (i,2)))

#print axioms matching
#print axioms acts.onsite
end
end GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers
