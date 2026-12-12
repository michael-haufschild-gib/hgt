import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Dimers.Matching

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
  rw [show t=w by omega]

def first : Seam n → Pin n
  | .inl (j,p,_) => .inl (⟨j.val,by omega⟩,p)
  | .inr (_,p) => .inl (⟨n/2,by omega⟩,p)

def second : Seam n → Pin n
  | .inl (j,_,q) => .inl (⟨j.val+1,by omega⟩,q)
  | .inr (t,_) => .inr t

theorem consecutive (s : Seam n) : block (first s)+1=block (second s) := by
  rcases s with ⟨j,p,q⟩|⟨t,p⟩ <;> simp only [first,second,block] <;> omega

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
