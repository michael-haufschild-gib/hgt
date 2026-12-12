import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Dimers.Cells
import GaloisForLFunctions.HTGeometry.FinitePauliConjugationLaw
import GaloisForLFunctions.HTGeometry.PathDiagonalCarrier
import GaloisForLFunctions.HTGeometry.PauliCommutatorCoefficient

/-! # Physical directions and their diagonal responses -/
open Finset Matrix
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers
noncomputable section
variable {K n : ℕ}


def direction : Pin n → Fin 3
  | .inl (_,q) => q
  | .inr _ => 2

def left : Pin n → Node n
  | .inl (p,_) => (pairEdge p).castSucc
  | .inr t => endSite t

def right : Pin n → Node n
  | .inl (p,_) => (pairEdge p).succ
  | .inr t => endSite t

def gainL : Pin n → ℂ
  | .inl _ => 1/2
  | .inr _ => 1

def gainR : Pin n → ℂ
  | .inl (_,q) => reverse q/2
  | .inr _ => 1

def gain : Sensor n → ℂ
  | .inl a => gainL a
  | .inr s => gainR (first s)*gainL (second s)

theorem gain_nonzero (i : Sensor n) : gain i≠0 := by
  have hl (a : Pin n) : gainL a≠0 := by cases a <;> simp [gainL]
  have hr (a : Pin n) : gainR a≠0 := by
    rcases a with ⟨p,q⟩|t
    · unfold gainR reverse
      split <;> simp
    simp [gainR]
  rcases i with a|s
  · exact hl a
  exact mul_ne_zero (hr _) (hl _)

def contact : Seam n → Edge n
  | .inl (j,_,_) => ⟨2*j.val+1,by omega⟩
  | .inr (t,_) => ⟨n,by omega⟩

theorem adjacent (s : Seam n) :
    (contact s).castSucc=right (first s) ∧ (contact s).succ=left (second s) := by
  rcases s with ⟨j,p,q⟩|⟨t,p⟩
  · constructor <;> apply Fin.ext <;>
      simp only [contact,first,second,left,right,pairEdge,Fin.val_castSucc,Fin.val_succ] <;> omega
  have := t.isLt
  constructor <;> apply Fin.ext <;>
    simp only [contact,first,second,left,right,pairEdge,endSite,Fin.val_last,
      Fin.val_castSucc,Fin.val_succ] <;> omega

def sensor : Sensor n → PathLabel n
  | .inl a => .inl (left a,direction a)
  | .inr s => .inr (contact s,direction (first s),direction (second s))

theorem pair_product (e : Edge n) (p q : Fin 3) :
    finitePauliMatrix (couplingWord e (p,q)) = obs e.castSucc p*obs e.succ q := by
  rw [obs,obs,finitePauliMatrix_eq_finiteLocalMatrix,finitePauliMatrix_eq_finiteLocalMatrix,
    finitePauliMatrix_eq_finiteLocalMatrix,finiteLocalMatrix_mul]
  congr 1
  funext j
  by_cases h : j=e.castSucc
  · have hn : j≠e.succ := by rw [h]; intro hf; have := congrArg Fin.val hf; simp at this
    simp [onsiteWord,couplingWord,h,hn,boolPauliOption]
  simp [onsiteWord,couplingWord,h,boolPauliOption]

def parity (s : Finset (Fin K)) (x : Config K) : ℂ :=
  ∏ i ∈ s, sign (x i)

theorem diagonal_parity (S : Finset (Fin K)) (x y : Config K) :
    finitePauliMatrix (pauliZSetLabel S) x y = if x=y then parity S x else 0 := by
  rw [finitePauliMatrix_pauliZSetLabel]
  congr 1
  simp only [zSetSign,Complex.ofReal_prod,parity,sign,apply_ite Complex.ofReal,
    Complex.ofReal_neg,Complex.ofReal_one]

private theorem char_eq (p : Dimer n) (q : Fin 3) (x : Config (n+2)) :
    let e := pairEdge p
    char q (x e.castSucc,x e.succ)=parity (mask (.inl (p,q))) x := by
  intro e
  have h : e.castSucc≠e.succ := fun he =>
    (Nat.ne_of_lt (Nat.lt_succ_self e.val)) (congrArg Fin.val he)
  change (pairEdge p).castSucc ≠ (pairEdge p).succ at h
  unfold char mask parity
  split_ifs <;> simp [sites,e,h]

abbrev layer (n : ℕ) := (univ : Finset (Dimer n)).image pairEdge

variable {U : Reg (n+2)}

theorem left_value (hu : acts (layer n) U) (a : Pin n) (x : Config (n+2)) :
    let M := star U*obs (left a) (direction a)*U
    IsSiteSupported (carrier a) M ∧ M x x=gainL a*parity (mask a) x := by
  rcases a with ⟨p,q⟩|t
  · have hi : pairEdge p ∈ layer n := mem_image_of_mem _ (mem_univ _)
    have hj : (pairEdge p).castSucc ∈ sites (pairEdge p) := by simp [sites]
    refine ⟨(hu.edge hi hj q).2,?_⟩
    change (star U*obs (pairEdge p).castSucc q*U) x x=1/2*_
    rw [(hu.2.2 _ hi _ (placed hj q)).2,read_left,char_eq]
  have he := (hu.single (i:=endSite t) (by
    intro e he
    obtain ⟨p,_,rfl⟩ := mem_image.mp he
    exact free_end t p) 2).2
  simp only [left,direction,he,gainL,carrier,mask,one_mul]
  exact ⟨placed (mem_singleton_self _) _,by rw [obs,onsiteWord_two,diagonal_parity,if_pos rfl]⟩

theorem right_value (hu : acts (layer n) U) (a : Pin n) (x : Config (n+2)) :
    let M := star U*obs (right a) (direction a)*U
    IsSiteSupported (carrier a) M ∧ M x x=gainR a*parity (mask a) x := by
  rcases a with ⟨p,q⟩|t
  · have hi : pairEdge p ∈ layer n := mem_image_of_mem _ (mem_univ _)
    have hj : (pairEdge p).succ ∈ sites (pairEdge p) := by simp [sites]
    refine ⟨(hu.edge hi hj q).2,?_⟩
    change (star U*obs (pairEdge p).succ q*U) x x=reverse q/2*_
    rw [(hu.2.2 _ hi _ (placed hj q)).2,read_right,char_eq]
  exact left_value hu (.inr t) x

private theorem adj_pair (hu : U ∈ unitary _) (X Y : Reg (n+2)) :
    star U*(X*Y)*U=(star U*X*U)*(star U*Y*U) := by
  rw [mul_assoc _ U,←mul_assoc U,←mul_assoc U,(Unitary.mem_iff.mp hu).2,one_mul]
  simp only [mul_assoc]

/-- Every selected physical one- or two-site Pauli generates a
different nonconstant character in the dimer basis. -/
theorem value (hu : acts (layer n) U) (i : Sensor n) (x : Config (n+2)) :
    (star U*finitePauliMatrix (pathWord (sensor i))*U) x x = gain i*parity (key i) x := by
  rcases i with a|s
  · exact (left_value hu a x).2
  obtain ⟨hl,hr⟩ := adjacent s
  obtain ⟨hA,h₁⟩ := right_value hu (first s) x
  obtain ⟨hB,h₂⟩ := left_value hu (second s) x
  have h := consecutive s
  have hd := disjoint_carriers (a:=first s) (b:=second s) (by omega)
  have hm : Disjoint (mask (first s)) (mask (second s)) :=
    hd.mono (mask_spec _).2 (mask_spec _).2
  rw [sensor,pathWord,pair_product,hl,hr,adj_pair hu.1,diag_product hd hA hB,h₁,h₂,gain,key,
    parity,parity,parity,prod_union hm]
  ring

private theorem nonempty_label {S : Finset (Fin K)} (hs : S.Nonempty) :
    pauliZSetLabel S ≠ pauliIdentityLabel K := by
  obtain ⟨i,hi⟩ := hs
  intro he
  have h := congrFun he i
  rw [pauliZSetLabel,if_pos hi] at h
  exact Option.some_ne_none _ h

theorem independent {I : Type} [Fintype I] (a : I → Sensor n) (ha : Function.Injective a)
    (u : I → ℝ) (z : ℂ) (h : ∀ x : Config (n+2),
      (∑ i, (u i:ℂ)*(gain (a i)*parity (key (a i)) x))=z) : u=0 := by
  classical
  let P := fun i => pauliZSetLabel (key (a i))
  have hi : Function.Injective P := pauliZSetLabel_injective.comp (key_injective.comp ha)
  have hz (i) : (finitePauliMatrix (P i)).trace=0 :=
    finitePauliMatrix_trace_eq_zero_of_ne_identity _ (nonempty_label (key_nonempty _))
  have he : ∑ i, ((u i:ℂ)*gain (a i)) • finitePauliMatrix (P i)=z • (1:Reg (n+2)) := by
    ext x y
    by_cases hxy : x=y
    · subst y
      simpa only [Matrix.sum_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
        P,diagonal_parity,if_pos rfl,mul_assoc] using h x
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.one_apply_ne hxy,P,diagonal_parity,
      if_neg hxy,smul_zero,sum_const_zero]
  funext i
  have ht := congrArg (fun A : Reg (n+2) => trace (A*finitePauliMatrix (P i))) he
  simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sum,trace_smul,
    trace_pauli_mul,hi.eq_iff,hz,smul_eq_mul,mul_zero,mul_ite,sum_ite_eq',mem_univ,if_true] at ht
  have hh := (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ two_ne_zero)
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (gain_nonzero _))

#print axioms value
#print axioms independent
end
end GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers
