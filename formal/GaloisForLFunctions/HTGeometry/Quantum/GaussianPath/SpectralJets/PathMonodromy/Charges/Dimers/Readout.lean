import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Dimers.Matching
import GaloisForLFunctions.HTGeometry.FinitePauliConjugationLaw
import GaloisForLFunctions.HTGeometry.PathDiagonalCarrier
import GaloisForLFunctions.HTGeometry.PauliCommutatorCoefficient

/-! # Independent characters on a chain of dimers

A site probe can read one of three nonempty bit masks in a
dimer. A seam probe reads a product of two such characters.
The possible final singleton has just one mask. -/
open Finset Matrix
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers
noncomputable section
variable {K n : ℕ}


abbrev Dimer (n : ℕ) := Fin ((n+2)/2)
abbrev EndBit (n : ℕ) := Fin (n%2)
abbrev Pin (n : ℕ) := (Dimer n × Fin 3) ⊕ EndBit n
abbrev Seam (n : ℕ) := (Fin (n/2) × Fin 3 × Fin 3) ⊕ (EndBit n × Fin 3)
abbrev Sensor (n : ℕ) := Pin n ⊕ Seam n

/-- The physical register has n+2 sites. -/
theorem count (n : ℕ) :
    Fintype.card (Sensor n) = 6*(n+2)-9-2*(n%2) := by
  simp only [Sensor,Seam,Pin,Dimer,EndBit,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

def pairEdge (p : Dimer n) : Edge n := ⟨2*p.val,by omega⟩
def cell (i : Node n) := i.val/2

theorem member_cell (p : Dimer n) {i : Node n} (hi : i ∈ sites (pairEdge p)) :
    cell i=p.val := by
  simp only [sites,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl <;> simp only [cell,Fin.val_castSucc,Fin.val_succ,pairEdge] <;> omega

theorem frame (n : ℕ) :
    ∃ U, acts ((univ : Finset (Dimer n)).image pairEdge) U := by
  apply matching
  intro e he f hf h
  obtain ⟨p,_,rfl⟩ := mem_image.mp he
  obtain ⟨q,_,rfl⟩ := mem_image.mp hf
  exact disjoint_left.mpr fun i hi hi' =>
    h (congrArg pairEdge (Fin.ext ((member_cell _ hi).symm.trans (member_cell _ hi'))))

def endSite (_ : EndBit n) : Node n := Fin.last (n+1)

theorem free_end (t : EndBit n) (p : Dimer n) : endSite t ∉ sites (pairEdge p) := by
  intro h
  have he := member_cell p h
  simp only [cell,endSite,Fin.val_last] at he
  have := t.isLt
  omega

def block : Pin n → ℕ
  | .inl (p,_) => p.val
  | .inr _ => (n+2)/2

def carrier : Pin n → Finset (Node n)
  | .inl (p,_) => sites (pairEdge p)
  | .inr t => {endSite t}

def mask : Pin n → Finset (Node n)
  | .inl (p,q) =>
    let e := pairEdge p
    if q=0 then {e.castSucc} else if q=1 then {e.succ} else sites e
  | .inr t => {endSite t}

theorem carrier_cell (a : Pin n) {i : Node n} (hi : i ∈ carrier a) :
    cell i=block a := by
  rcases a with ⟨p,q⟩|t
  · exact member_cell p hi
  have h : i=endSite t := mem_singleton.mp hi
  have := t.isLt
  rw [h,cell,endSite,Fin.val_last,block]
  omega

theorem mask_spec (a : Pin n) : (mask a).Nonempty ∧ mask a ⊆ carrier a := by
  rcases a with ⟨p,q⟩|t
  · simp only [mask,carrier,sites]
    split_ifs <;> simp
  exact ⟨singleton_nonempty _,Subset.rfl⟩

theorem mask_cell (a : Pin n) {i : Node n} (hi : i ∈ mask a) :
    cell i=block a := carrier_cell a ((mask_spec a).2 hi)

theorem disjoint_carriers {a b : Pin n} (h : block a≠block b) :
    Disjoint (carrier a) (carrier b) :=
  disjoint_left.mpr fun _ hi hj => h ((carrier_cell _ hi).symm.trans (carrier_cell _ hj))

private theorem read_mask (p : Dimer n) (q : Fin 3) :
    ((pairEdge p).castSucc ∈ mask (.inl (p,q)) ↔ q ≠ 1) ∧
    ((pairEdge p).succ ∈ mask (.inl (p,q)) ↔ q ≠ 0) := by
  have hn : (pairEdge p).castSucc ≠ (pairEdge p).succ :=
    fun h => (Nat.ne_of_lt (Nat.lt_succ_self _)) (congrArg Fin.val h)
  by_cases h : q=0
  · subst q; simp [mask,hn.symm]
  by_cases h' : q=1
  · subst q; simp [mask,hn]
  simp [mask,h,h',sites]

theorem mask_injective : Function.Injective (mask (n:=n)) := by
  intro a b he
  obtain ⟨i,hi⟩ := (mask_spec a).1
  have h : block a=block b := (mask_cell _ hi).symm.trans
    (mask_cell b (by rwa [←he]))
  rcases a with ⟨p,q⟩|t <;> rcases b with ⟨u,v⟩|w <;> simp only [block] at h
  · obtain rfl : p=u := Fin.ext h
    have hq := read_mask p q
    rw [he] at hq
    have h₁ := hq.1.symm.trans (read_mask p v).1
    have h₂ := hq.2.symm.trans (read_mask p v).2
    rw [show q=v by omega]
  · exact (p.isLt.ne h).elim
  · exact (u.isLt.ne h.symm).elim
  rw [show t=w by
    apply Fin.ext
    have ht : t.val < n%2 := t.isLt
    have hw : w.val < n%2 := w.isLt
    omega]

def first : Seam n → Pin n
  | .inl (j,p,_) => .inl (⟨j.val,by omega⟩,p)
  | .inr (_,p) => .inl (⟨n/2,by omega⟩,p)

def second : Seam n → Pin n
  | .inl (j,_,q) => .inl (⟨j.val+1,by omega⟩,q)
  | .inr (t,_) => .inr t

theorem consecutive (s : Seam n) : block (first s)+1=block (second s) := by
  rcases s with ⟨j,p,q⟩|⟨t,p⟩ <;> simp only [first,second,block]
  omega

theorem seam_ext {s t : Seam n} (h₁ : first s=first t) (h₂ : second s=second t) : s=t := by
  rcases s with ⟨i,p,q⟩|⟨i,p⟩ <;> rcases t with ⟨j,a,b⟩|⟨j,a⟩ <;>
    simp only [first,second,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff,
      Nat.add_right_cancel_iff,reduceCtorEq] at h₁ h₂ ⊢ <;> tauto

def key : Sensor n → Finset (Node n)
  | .inl a => mask a
  | .inr s => mask (first s) ∪ mask (second s)

theorem key_nonempty (a : Sensor n) : (key a).Nonempty := by
  rcases a with p|s
  · exact (mask_spec p).1
  obtain ⟨i,hi⟩ := (mask_spec (first s)).1
  exact ⟨i,mem_union_left _ hi⟩

private theorem distinct (p : Pin n) (s : Seam n) : key (.inl p) ≠ key (.inr s) := by
  intro he
  obtain ⟨i,hi⟩ := (mask_spec (first s)).1
  obtain ⟨j,hj⟩ := (mask_spec (second s)).1
  change mask p=mask (first s) ∪ mask (second s) at he
  have h₁ := (mask_cell (first s) hi).symm.trans (mask_cell p (by rw [he];exact mem_union_left _ hi))
  have h₂ := (mask_cell (second s) hj).symm.trans (mask_cell p (by rw [he];exact mem_union_right _ hj))
  have := consecutive s
  omega

private theorem start_le {s t : Seam n} (h : key (.inr s)=key (.inr t)) :
    block (first t) ≤ block (first s) := by
  obtain ⟨i,hi⟩ := (mask_spec (first s)).1
  have he := mask_cell _ hi
  have h' : i ∈ key (.inr t) := by rw [←h];exact mem_union_left _ hi
  have := consecutive t
  rcases mem_union.mp h' with he'|he' <;> have := mask_cell _ he' <;> omega

private theorem same_block {a b c d : Pin n} (h : mask a ∪ mask b=mask c ∪ mask d)
    (hn : block a ≠ block d) : mask a ⊆ mask c := by
  intro i hi
  have h' := mem_union_left (mask b) hi
  rw [h] at h'
  exact (mem_union.mp h').resolve_right fun hd =>
    hn ((mask_cell _ hi).symm.trans (mask_cell _ hd))

theorem key_injective : Function.Injective (key (n:=n)) := by
  rintro (a|s) (b|t) he
  · exact congrArg Sum.inl (mask_injective he)
  · exact (distinct a t he).elim
  · exact (distinct b s he.symm).elim
  have hh := (start_le he).antisymm (start_le he.symm)
  have h₁ := consecutive s
  have h₂ := consecutive t
  change mask (first s) ∪ mask (second s)=mask (first t) ∪ mask (second t) at he
  have hf := mask_injective (Subset.antisymm (same_block he (by omega))
    (same_block he.symm (by omega)))
  rw [union_comm,union_comm (mask (first t))] at he
  have hs := mask_injective (Subset.antisymm (same_block he (by omega))
    (same_block he.symm (by omega)))
  exact congrArg Sum.inr (seam_ext hf hs)

#print axioms count
#print axioms key_injective
end
end GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers

/-! ## Physical directions and their diagonal responses -/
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
    · by_cases hq : q=1 <;> simp [gainR,reverse,hq]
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
      simp only [contact,first,second,left,right,pairEdge,Fin.val_castSucc,Fin.val_succ]
    omega
  have := t.isLt
  constructor <;> apply Fin.ext <;>
    simp only [contact,first,second,left,right,pairEdge,endSite,Fin.val_last,
      Fin.val_castSucc,Fin.val_succ]
  omega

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
  · have hn : e.castSucc≠e.succ := by intro hf; have := congrArg Fin.val hf; simp at this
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
  fin_cases q <;> norm_num [char,mask,parity,sites,e,h]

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
        P,diagonal_parity,if_true,mul_assoc] using h x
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
