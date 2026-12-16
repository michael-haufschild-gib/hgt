import GaloisForLFunctions.HTGeometry.HaferkampTerminalPauliCoordinate
import GaloisForLFunctions.HTGeometry.Quantum.LocalPacketComparison
import GaloisForLFunctions.HTGeometry.PathChainLabelIdentification
import GaloisForLFunctions.HTGeometry.SiteFactorQubitPauliWeightLaw
import GaloisForLFunctions.HTGeometry.ChainPauliFinEscape

/-! # A two-spin basis visible from either end

Vectorize I + aX + bY + abZ for each pair of signs a,b.
Both reduced states retain all three nonconstant characters
of the two input bits. Transposition reverses only Y. -/
open Finset Matrix
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers
noncomputable section

abbrev Pair := Bool × Bool
abbrev Local := Matrix Pair Pair ℂ

def sign (x : Bool) : ℂ := if x then -1 else 1

theorem sign_conj (x : Bool) : star (sign x)=sign x := by
  cases x <;> simp [sign]

theorem sign_corr (x y : Bool) :
    1+sign x*sign y = if x=y then 2 else 0 := by
  cases x <;> cases y <;> simp [sign,one_add_one_eq_two]

def raw : Local := fun x z =>
  let a := sign z.1
  let b := sign z.2
  if x.1 then
    if x.2 then 1-a*b else a+Complex.I*b
  else
    if x.2 then a-Complex.I*b else 1+a*b

def scale : ℂ := (1+Complex.I)/4
def gate : Local := scale • raw

private theorem normal : star scale*scale = 1/8 := by
  simp only [scale,Complex.star_def,map_div₀,map_add,map_one,map_ofNat,Complex.conj_I]
  linear_combination (-1/16) * Complex.I_sq

private theorem gram (x y : Pair) :
    (star raw*raw) x y =
      2*(1+sign x.1*sign y.1)*(1+sign x.2*sign y.2) := by
  simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fintype.sum_prod_type,
    Fintype.sum_bool,Matrix.conjTranspose_apply,raw,Bool.false_eq_true,if_false,if_true,
    star_add,star_sub,star_mul,star_one,sign_conj,
    show star Complex.I= -Complex.I from Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem gate_unitary : gate ∈ unitary Local := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [gate,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,normal]
  ext x y
  rw [Matrix.smul_apply,smul_eq_mul,gram,sign_corr,sign_corr,Matrix.one_apply]
  simp only [Prod.ext_iff]
  by_cases hx : x.1=y.1
  · by_cases hy : x.2=y.2 <;> norm_num [hx,hy]
  simp [hx]

/-- The three Walsh characters, labelled by X,Y,Z. -/
def char (q : Fin 3) (z : Pair) : ℂ :=
  if q=0 then sign z.1 else if q=1 then sign z.2 else sign z.1*sign z.2

def reverse (q : Fin 3) : ℂ := if q=1 then -1 else 1

private theorem left_form (z : Pair) (M : Matrix Bool Bool ℂ) :
    (star raw*(Matrix.kronecker M (1 : Matrix Bool Bool ℂ))*raw) z z =
      (4+2*sign z.1*sign z.2) * M false false +
      (2*sign z.1+2*Complex.I*sign z.2) * M false true +
      (2*sign z.1-2*Complex.I*sign z.2) * M true false +
      (4-2*sign z.1*sign z.2) * M true true := by
  have h (b : Bool) : sign b^2=1 := by cases b <;> simp [sign]
  simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fintype.sum_prod_type,
    Fintype.sum_bool,Matrix.conjTranspose_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,mul_zero,mul_one,
    add_zero,zero_add,raw,star_add,star_sub,star_mul,star_one,sign_conj,
    show star Complex.I= -Complex.I from Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq,h]
  ring

private theorem right_form (z : Pair) (M : Matrix Bool Bool ℂ) :
    (star raw*(Matrix.kronecker (1 : Matrix Bool Bool ℂ) M)*raw) z z =
      (4+2*sign z.1*sign z.2) * M false false +
      (2*sign z.1-2*Complex.I*sign z.2) * M false true +
      (2*sign z.1+2*Complex.I*sign z.2) * M true false +
      (4-2*sign z.1*sign z.2) * M true true := by
  have h (b : Bool) : sign b^2=1 := by cases b <;> simp [sign]
  simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fintype.sum_prod_type,
    Fintype.sum_bool,Matrix.conjTranspose_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,mul_zero,zero_mul,
    add_zero,zero_add,raw,star_add,star_sub,star_mul,star_one,sign_conj,
    show star Complex.I= -Complex.I from Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq,h]
  ring

private theorem scaled (P : Local) :
    star gate*P*gate = (1/8:ℂ) • (star raw*P*raw) := by
  rw [gate,star_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,normal]

theorem left_reading (q : Fin 3) (z : Pair) :
    (star gate*boolTwoQubitPauli (some q) none*gate) z z = 1/2*char q z := by
  rw [scaled,Matrix.smul_apply,smul_eq_mul]
  change 1/8*(star raw*Matrix.kronecker (finiteQubitPauli q) (1 : Matrix Bool Bool ℂ)*raw) z z=_
  rw [left_form]
  fin_cases q <;> norm_num [finiteQubitPauli,char] <;>
    ring_nf
  simp only [Complex.I_sq]
  ring

theorem right_reading (q : Fin 3) (z : Pair) :
    (star gate*boolTwoQubitPauli none (some q)*gate) z z = reverse q/2*char q z := by
  rw [scaled,Matrix.smul_apply,smul_eq_mul]
  change 1/8*(star raw*Matrix.kronecker (1 : Matrix Bool Bool ℂ) (finiteQubitPauli q)*raw) z z=_
  rw [right_form]
  fin_cases q <;> norm_num [finiteQubitPauli,char,reverse] <;>
    ring_nf
  simp only [Complex.I_sq]
  ring

#print axioms gate_unitary
#print axioms left_reading
#print axioms right_reading

end
end GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers

/-! ## Local tomography on disjoint pairs

A matching of edges carries the tetrahedral bases. Each one-site
readout sees only its own edge, with both orientations allowed. -/
open Finset Matrix
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers
noncomputable section
variable {K n : ℕ}


abbrev Config (K : ℕ) := Fin K → Bool
abbrev Reg (K : ℕ) := Matrix (Config K) (Config K) ℂ
abbrev Node (n : ℕ) := Fin (n+2)
abbrev Edge (n : ℕ) := Fin (n+1)

def sites (e : Edge n) : Finset (Node n) := {e.castSucc,e.succ}

def obs (i : Node n) (q : Fin 3) : Reg (n+2) := finitePauliMatrix (onsiteWord i q)

theorem placed {S : Finset (Node n)} {i : Node n} (hi : i ∈ S) (q : Fin 3) :
    IsSiteSupported S (obs i q) :=
  finitePauliMatrix_isSiteSupported_of_eq_none _ _ fun j hj =>
    if_neg (fun he : j = i => hj (he.symm ▸ hi))

/-- The diagonal of a product on disjoint supports factors, even
when neither operator is diagonal in the computational basis. -/
theorem diag_product {S T : Finset (Fin K)} {A B : Reg K}
    (hd : Disjoint S T) (ha : IsSiteSupported S A) (hb : IsSiteSupported T B) (x : Config K) :
    (A*B) x x=A x x*B x x := by
  rw [Matrix.mul_apply]
  refine sum_eq_single_of_mem x (mem_univ _) ?_
  intro y _ hy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  by_cases hs : i ∈ S
  · rw [hb.1 y x ⟨i,disjoint_left.mp hd hs,hi⟩,mul_zero]
  rw [ha.1 x y ⟨i,hs,hi.symm⟩,zero_mul]

private theorem apart (e : Edge n) : e.castSucc ≠ e.succ :=
  fun h => (Nat.ne_of_lt (Nat.lt_succ_self e.val)) (congrArg Fin.val h)

def lift (e : Edge n) (M : Local) : Reg (n+2) :=
  twoQubitLiftMatrix e.castSucc e.succ (apart e) M

private abbrev other (e : Edge n) := {q : Node n // q ≠ e.castSucc ∧ q ≠ e.succ} → Bool

private def split (e : Edge n) := splitTwoQubitConfig e.castSucc e.succ (apart e)
private def isolate (e : Edge n) := Matrix.reindexAlgEquiv ℂ ℂ (split e)
private def expand (e : Edge n) (M : Local) := Matrix.kronecker M (1 : Matrix (other e) (other e) ℂ)

private theorem isolate_lift (e : Edge n) (M : Local) : isolate e (lift e M) = expand e M := by
  change isolate e ((isolate e).symm (expand e M)) = _
  exact (isolate e).apply_symm_apply _

private theorem lift_mul (e : Edge n) (M N : Local) :
    lift e M * lift e N = lift e (M*N) := by
  apply (isolate e).injective
  rw [map_mul,isolate_lift,isolate_lift,isolate_lift]
  unfold expand Matrix.kronecker
  rw [←Matrix.mul_kronecker_mul,mul_one]

private theorem lift_star (e : Edge n) (M : Local) :
    star (lift e M) = lift e (star M) := by
  simp only [lift,twoQubitLiftMatrix,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_reindex,
    Matrix.kronecker,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem unitary_lift (e : Edge n) : lift e gate ∈ unitary _ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [lift_star,lift_mul,(Unitary.mem_iff.mp gate_unitary).1]
  apply (isolate e).injective
  rw [isolate_lift,map_one]
  exact Matrix.one_kronecker_one

theorem supported_lift (e : Edge n) (M : Local) : IsSiteSupported (sites e) (lift e M) := by
  let f (x : Config (n+2)) : other e := fun i => x i.val
  have entry (x y : Config (n+2)) :
      lift e M x y = M (x e.castSucc,x e.succ) (y e.castSucc,y e.succ) *
        (1 : Matrix (other e) (other e) ℂ) (f x) (f y) := rfl
  constructor
  · rintro x y ⟨i,hi,hxy⟩
    have hr : f x ≠ f y := fun h => hxy (congrFun h ⟨i,by simpa [sites] using hi⟩)
    rw [entry,Matrix.one_apply_ne hr,mul_zero]
  intro x y u v hx hy ha hb
  have same (z w) (h : ∀ i ∉ sites e, z i = w i) : f z = f w := by
    funext i
    exact h i.val (by simpa [sites] using i.property)
  rw [entry,entry,same x y ha,same u v hb,Matrix.one_apply_eq,Matrix.one_apply_eq,
    hx _ (show e.castSucc ∈ sites e by simp [sites]),hx _ (show e.succ ∈ sites e by simp [sites]),
    hy _ (show e.castSucc ∈ sites e by simp [sites]),hy _ (show e.succ ∈ sites e by simp [sites])]

private theorem local_obs (e : Edge n) (i : Node n) (hi : i ∈ sites e) (q : Fin 3) :
    obs i q=lift e (boolTwoQubitPauli (onsiteWord i q e.castSucc) (onsiteWord i q e.succ)) := by
  apply (isolate e).injective
  rw [isolate_lift]
  change Matrix.reindex (splitTwoQubitConfig e.castSucc e.succ (apart e))
    (splitTwoQubitConfig e.castSucc e.succ (apart e)) (finitePauliMatrix _) = _
  rw [reindex_splitTwoQubitConfig_finitePauliMatrix]
  have hrest : twoQubitRestPauliLabel (onsiteWord i q) e.castSucc e.succ = fun _ => none := by
    funext j
    exact if_neg (show j.val ≠ i from fun he => (show j.val ∉ sites e by
      simpa [sites] using j.property) (he.symm ▸ hi))
  rw [hrest,haferkamp_finitePauliMatrix_const_none]
  rfl

private theorem diagonal_lift (e : Edge n) (M : Local) (x : Config (n+2)) :
    lift e M x x = M (x e.castSucc,x e.succ) (x e.castSucc,x e.succ) := by
  let f : other e := fun i => x i.val
  change M (x e.castSucc,x e.succ) (x e.castSucc,x e.succ) *
    (1 : Matrix (other e) (other e) ℂ) f f = _
  rw [Matrix.one_apply_eq,mul_one]

theorem read_left (e : Edge n) (q : Fin 3) (x : Config (n+2)) :
    (star (lift e gate)*obs e.castSucc q*lift e gate) x x =
      1/2 * char q (x e.castSucc,x e.succ) := by
  rw [local_obs e _ (by simp [sites]),lift_star,lift_mul,lift_mul,diagonal_lift]
  simpa only [onsiteWord,if_true,if_neg (apart e).symm] using left_reading q (x e.castSucc,x e.succ)

theorem read_right (e : Edge n) (q : Fin 3) (x : Config (n+2)) :
    (star (lift e gate)*obs e.succ q*lift e gate) x x =
      reverse q/2 * char q (x e.castSucc,x e.succ) := by
  rw [local_obs e _ (by simp [sites]),lift_star,lift_mul,lift_mul,diagonal_lift]
  simpa only [onsiteWord,if_true,if_neg (apart e)] using right_reading q (x e.castSucc,x e.succ)

#print axioms read_left
#print axioms read_right
#print axioms unitary_lift
end
end GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers

/-! ## Simultaneous basis change on a matching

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
        rw [he,show finitePauliMatrix (pauliIdentityLabel K)=(1 : Reg K) from
          haferkamp_finitePauliMatrix_const_none,add_smul,add_sub_add_left_eq_sub]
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
    (fix hv hx).2,mul_assoc]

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
