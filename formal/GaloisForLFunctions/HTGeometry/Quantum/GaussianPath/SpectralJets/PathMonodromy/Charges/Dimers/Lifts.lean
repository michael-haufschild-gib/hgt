import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Dimers.Basis
import GaloisForLFunctions.HTGeometry.Quantum.LocalPacketComparison
import GaloisForLFunctions.HTGeometry.PathChainLabelIdentification

/-! # Local tomography on disjoint pairs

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
    if_neg (fun he => hj (he.symm ▸ hi))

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
  unfold expand
  rw [←Matrix.mul_kronecker_mul,mul_one]

private theorem lift_star (e : Edge n) (M : Local) :
    star (lift e M) = lift e (star M) := by
  simp only [lift,twoQubitLiftMatrix,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_reindex,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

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
  change _ * (1 : Matrix (other e) (other e) ℂ) f f = _
  rw [Matrix.one_apply_eq,mul_one]

theorem read_left (e : Edge n) (q : Fin 3) (x : Config (n+2)) :
    (star (lift e gate)*obs e.castSucc q*lift e gate) x x =
      1/2 * char q (x e.castSucc,x e.succ) := by
  rw [local_obs e _ (by simp [sites]),lift_star,lift_mul,lift_mul,diagonal_lift]
  simpa only [onsiteWord,if_pos rfl,if_neg (apart e).symm] using left_reading q (x e.castSucc,x e.succ)

theorem read_right (e : Edge n) (q : Fin 3) (x : Config (n+2)) :
    (star (lift e gate)*obs e.succ q*lift e gate) x x =
      reverse q/2 * char q (x e.castSucc,x e.succ) := by
  rw [local_obs e _ (by simp [sites]),lift_star,lift_mul,lift_mul,diagonal_lift]
  simpa only [onsiteWord,if_pos rfl,if_neg (apart e)] using right_reading q (x e.castSucc,x e.succ)

#print axioms read_left
#print axioms read_right
#print axioms unitary_lift
end
end GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers
