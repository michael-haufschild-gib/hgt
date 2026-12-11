import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.PhysicalPencil
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.SignedLines

/-! # An isolated physical doublet sweeping all spectral ranks -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

abbrev Config (n : ℕ) := Finset (Fin (n+1))×Bool
abbrev Moving (n : ℕ) := {S : Finset (Fin (n+1)) // S.Nonempty}×Bool

private def includeMoving {n : ℕ} : Moving n ↪ Config n where
  toFun x := (x.1.val,x.2)
  inj' := fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun x : Config n => x.2) h)

private theorem moving_card (n : ℕ) : Fintype.card (Moving n)+2=2^(n+2) := by
  classical
  have he : Fintype.card {S : Finset (Fin (n+1)) // S.Nonempty} =
      Fintype.card {S : Finset (Fin (n+1)) // S≠∅} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => nonempty_iff_ne_empty)
  simp only [Moving,Fintype.card_prod,he,Fintype.card_subtype_compl,Fintype.card_subtype_eq,
    Fintype.card_finset,Fintype.card_fin,Fintype.card_bool]
  rw [show n+2=(n+1)+1 by omega,pow_succ]
  have := Nat.two_pow_pos (n+1)
  omega

@[simp] private theorem wall_empty (n : ℕ) : wallCount (∅ : Finset (Fin n))=0 := by
  have he : spins (∅ : Finset (Fin n)) false=(fun _ => false) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [spins]
    | cast j => simp [spins]
  simp [wallCount,he,Doublets.walls]

/-- A single integer choice of onsite fields works for every pair of ranks.
All sampling parameters and all other level separations have explicit bounds. -/
theorem pencil_ranks (n : ℕ) :
    ∃ h : Fin (n+1)→ℕ, (∀ i, 0<h i ∧ h i≤(2^(n+1))^2) ∧ ∀ l : ℕ, l+2≤2^(n+2) →
      ∃ t : ℝ, |t|≤(n+1:ℕ)*(2^((n+1):ℕ):ℝ)^2+1 ∧
        let v (x : Config n) := level (fun i => (h i:ℝ)) t 0 x.1 x.2
        (univ.filter fun x => v x<0).card=l ∧ v (∅,false)=0 ∧ v (∅,true)=0 ∧
          ∀ i j, i≠j → (i=(∅,false) ∧ j=(∅,true)) ∨ (i=(∅,true) ∧ j=(∅,false)) ∨
            1/(2*((n+1:ℕ):ℝ)^2)≤|v i-v j| := by
  classical
  obtain ⟨h,hh,hin⟩ := distinct_crossings n
  refine ⟨h,hh,fun l hl => ?_⟩
  let A (x : Moving n) : ℤ := if x.2 then -(∑ i∈x.1.val,(h i:ℤ)) else ∑ i∈x.1.val,(h i:ℤ)
  let B (x : Moving n) := wallCount x.1.val
  let absA (x : Moving n) := ∑ i∈x.1.val,(h i:ℝ)
  have hcast (x : Moving n) : (A x:ℝ)=(if x.2 then -absA x else absA x) := by
    cases hq : x.2 <;> simp [A,absA,hq]
  have hB (i : Moving n) : 0<B i ∧ B i≤n+1 := ⟨wallCount_pos i.1.property,wallCount_le _⟩
  have hdate : Function.Injective fun x => -(A x:ℝ)/(B x) := by
    intro i j hdate
    apply hin
    dsimp only at hdate
    rw [neg_div,neg_div,neg_inj,hcast,hcast] at hdate
    exact hdate
  letI : Nonempty (Moving n) := ⟨(⟨{0},singleton_nonempty _⟩,false)⟩
  obtain ⟨t,j,hdate,hcount,hgap,hpair⟩ := isolated_ranks A B hB hdate l (by have := moving_card n; omega)
  let E (i : Moving n) := (A i:ℝ)+(B i:ℝ)*t
  have ha (i : Moving n) : |(A i:ℝ)| = absA i := by
    rw [hcast]
    have hz : 0≤absA i := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    cases i.2 <;> simp [abs_of_nonneg hz]
  have ham : absA j ≤ (n+1:ℕ)*(2^((n+1):ℕ):ℝ)^2 := calc
    _ ≤ ∑ i∈j.1.val,(2^(n+1):ℝ)^2 := sum_le_sum (fun i _ => by exact_mod_cast (hh i).2)
    _ ≤ ∑ _i : Fin (n+1),(2^(n+1):ℝ)^2 := sum_le_univ_sum_of_nonneg (fun _ => by positivity)
    _ = _ := by simp
  have hτ : |-(A j:ℝ)/(B j)|≤(n+1:ℕ)*(2^(n+1):ℝ)^2 := by
    rw [abs_div,abs_neg,ha,abs_of_pos (show 0<(B j:ℝ) from Nat.cast_pos.mpr (hB j).1)]
    exact (div_le_self (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by exact_mod_cast (hB j).1)).trans ham
  have hδ : 1/(2*((n+1:ℕ):ℝ)^2)≤1 := by
    apply (div_le_one (by positivity)).mpr
    have hK : 1≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith only [mul_le_mul_of_nonneg_left hK (zero_le_one.trans hK),hK]
  have habs := abs_add_le (t-(-(A j:ℝ)/(B j))) (-(A j:ℝ)/(B j))
  rw [sub_add_cancel,hdate] at habs
  refine ⟨t,by linarith only [habs,hτ,hδ],?_⟩
  intro v
  have he (x : Moving n) : v (includeMoving x)=E x := by
    rw [show E x=(A x:ℝ)+(B x:ℝ)*t from rfl,hcast]
    simp only [v,includeMoving,Function.Embedding.coeFn_mk,level,zero_mul,add_zero,absA,B,mul_comm t]
  have hz (p : Bool) : v (∅,p)=0 := by simp [v,level]
  have hmap : (univ.filter (fun i => E i<0)).map includeMoving=univ.filter (fun i => v i<0) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨mem_univ _,(he i).symm ▸ (mem_filter.mp hi).2⟩
    · intro hx
      have hf := (mem_filter.mp hx).2
      obtain ⟨S,p⟩ := x
      by_cases hS : S.Nonempty
      · let i : Moving n := (⟨S,hS⟩,p)
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(he i) ▸ hf⟩,rfl⟩
      · rw [not_nonempty_iff_eq_empty.mp hS,hz] at hf
        exact hf.false.elim
  refine ⟨(congrArg Finset.card hmap).symm.trans (by simpa only [card_map] using hcount),hz _,hz _,?_⟩
  rintro ⟨S,p⟩ ⟨T,q⟩ hne
  by_cases hS : S.Nonempty <;> by_cases hT : T.Nonempty
  · right; right
    let i : Moving n := (⟨S,hS⟩,p)
    let j : Moving n := (⟨T,hT⟩,q)
    exact (he i).symm ▸ (he j).symm ▸ hpair i j (fun he => hne (congrArg includeMoving he))
  · right; right
    rw [not_nonempty_iff_eq_empty.mp hT,hz,sub_zero]
    exact (he (⟨S,hS⟩,p)).symm ▸ hgap (⟨S,hS⟩,p)
  · right; right
    rw [not_nonempty_iff_eq_empty.mp hS,hz,zero_sub,abs_neg]
    exact (he (⟨T,hT⟩,q)).symm ▸ hgap (⟨T,hT⟩,q)
  · have hs := not_nonempty_iff_eq_empty.mp hS
    have ht := not_nonempty_iff_eq_empty.mp hT
    subst S; subst T
    cases p <;> cases q <;> simp_all

#print axioms pencil_ranks
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
