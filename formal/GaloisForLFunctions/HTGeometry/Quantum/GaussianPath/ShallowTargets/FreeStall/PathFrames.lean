import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.TwoSidedCone.SiteAverage
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.LocalMoves
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.FreeStall.TraceFrames

/-!
# The two frames of a window of seven sites

Let x_0, …, x_6 be distinct sites, f_k = σ²_{x_0} ⋯ σ²_{x_{k-1}} σ⁰_{x_k} the
frontier words, Q = σ²_{x_0} ⋯ σ²_{x_6} the parity of the window and
g_k = i Q f_k. Then

* f_k, Q and g_k are Hermitian reflections, Q anticommutes with every f_k,
  and the f_k and the g_k are orthonormal for ⟨A, B⟩ = tr(AB)/N;
* f_k acts on x_0, …, x_k and g_k on x_k, …, x_6: at a site x_i with i < k the
  letters σ² of Q and of f_k meet a Pauli matrix with the same sign;
* σ²_{x_l} anticommutes with f_l and with g_l.

For a unitary V of spread 4 on a window x_i = s+i this gives the band
structure ⟨f_l, V f_j V*⟩ = 0 for l > j+4 and ⟨g_l, V g_k V*⟩ = 0 for l < k-4:
the flip σ²_{x_l} commutes with the image and anticommutes with the frame vector.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.FreeStall
open UntouchedSites TwoSidedCone
noncomputable section

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance instCStarRegPathFrames (K : ℕ) : CStarAlgebra (Reg K) where
variable {K : ℕ}

/-- The parity σ²_{x_0} ⋯ σ²_{x_6} of a window of seven sites. -/
def parity (x : ℕ → Fin K) : Reg K := prefixWord x 7

/-- The partner frame g_k = i Q f_k. -/
def partner (x : ℕ → Fin K) (k : ℕ) : Reg K := Complex.I • (parity x*frontier x k)

theorem spin_isHermitian (v : Fin K) (a : Fin 3) : (spin v a).IsHermitian :=
  finitePauliMatrix_isHermitian _

theorem prefixWord_isHermitian (x : ℕ → Fin K) : ∀ k, (prefixWord x k).IsHermitian
  | 0 => isHermitian_one
  | k+1 => by
    have ih := prefixWord_isHermitian x k
    have c := prefix_comm_two x k k
    change (prefixWord x k*spin (x k) 2).IsHermitian
    rw [IsHermitian,conjTranspose_mul,(spin_isHermitian _ _).eq,ih.eq]
    exact c.eq.symm

theorem parity_isHermitian (x : ℕ → Fin K) : (parity x).IsHermitian := prefixWord_isHermitian x 7

theorem parity_sq (x : ℕ → Fin K) : parity x*parity x=1 := prefix_sq x 7

theorem parity_mem_unitary (x : ℕ → Fin K) : parity x ∈ unitary (Reg K) :=
  prefixWord_mem_unitary 7

theorem frontier_mem_unitary (x : ℕ → Fin K) (k : ℕ) : frontier x k ∈ unitary (Reg K) :=
  mul_mem (prefixWord_mem_unitary k) (spin_mem_unitary _ _)

section Window
variable {x : ℕ → Fin K} (hx : ∀ i j, i ≤ 5+1 → j ≤ 5+1 → x i=x j → i=j)
include hx

/-- The string of σ² over the first l ≤ 7 sites anticommutes with σ^a, a ≠ 2, at
each of them. -/
theorem prefix_anti_spin {a : Fin 3} (ha : a ≠ 2) : ∀ l, l ≤ 7 → ∀ k, k < l →
    prefixWord x l*spin (x k) a= -(spin (x k) a*prefixWord x l)
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | l+1, hl, k, hk => by
    change prefixWord x l*spin (x l) 2*spin (x k) a= -(spin (x k) a*(prefixWord x l*spin (x l) 2))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · have ih := prefix_anti_spin ha l (by omega) k h
      have hne : x l ≠ x k := fun e => by
        have := hx l k (by omega) (by omega) e
        omega
      have c := spin_comm hne 2 a
      calc prefixWord x l*spin (x l) 2*spin (x k) a
          =prefixWord x l*spin (x k) a*spin (x l) 2 := by rw [mul_assoc,c.eq,← mul_assoc]
        _ = -(spin (x k) a*(prefixWord x l*spin (x l) 2)) := by
          rw [ih,neg_mul,mul_assoc]
    · subst h
      have c := prefix_comm_spin (R := 5) hx (le_refl k) (by omega) a
      have hs := spin_anti (x k) (show (2:Fin 3) ≠ a from fun e => ha e.symm)
      calc prefixWord x k*spin (x k) 2*spin (x k) a
          =prefixWord x k*(spin (x k) 2*spin (x k) a) := mul_assoc _ _ _
        _ = -(spin (x k) a*(prefixWord x k*spin (x k) 2)) := by
          rw [hs,mul_neg,← mul_assoc,c.eq,mul_assoc]

theorem frontier_isHermitian {k : ℕ} (hk : k ≤ 6) : (frontier x k).IsHermitian := by
  have c := prefix_comm_spin (R := 5) hx (le_refl k) hk 0
  rw [frontier,IsHermitian,conjTranspose_mul,(spin_isHermitian _ _).eq,
    (prefixWord_isHermitian x k).eq]
  exact c.eq.symm

/-- The parity anticommutes with every frontier word of the window. -/
theorem parity_anti {k : ℕ} (hk : k ≤ 6) : parity x*frontier x k= -(frontier x k*parity x) := by
  have c := prefix_comm_prefix x 7 k
  have h := prefix_anti_spin hx (show (0:Fin 3) ≠ 2 by decide) 7 le_rfl k (by omega)
  change prefixWord x 7*(prefixWord x k*spin (x k) 0)= -(prefixWord x k*spin (x k) 0*prefixWord x 7)
  rw [← mul_assoc,c.eq,mul_assoc,h,mul_neg,← mul_assoc]

theorem partner_isHermitian' {k : ℕ} (hk : k ≤ 6) : (partner x k).IsHermitian :=
  partner_isHermitian (parity_isHermitian x) (frontier_isHermitian hx hk) (parity_anti hx hk)

theorem partner_sq' {k : ℕ} (hk : k ≤ 6) : partner x k*partner x k=1 :=
  partner_sq (parity_sq x) (parity_anti hx hk) ((frontier_isMajorana hx).sq k hk)

theorem frontier_coef {l m : ℕ} (hl : l ≤ 6) (hm : m ≤ 6) :
    coef (frontier x l) (frontier x m)=if l=m then 1 else 0 := by
  split_ifs with h
  · subst h
    exact coef_self_of_sq ((frontier_isMajorana hx).sq l hl)
  · exact coef_eq_zero_of_anti ((frontier_isMajorana hx).anti l m hl hm h)

theorem partner_coef {l m : ℕ} (hl : l ≤ 6) (hm : m ≤ 6) :
    coef (partner x l) (partner x m)=if l=m then 1 else 0 := by
  rw [partner,partner,coef_partner (parity_sq x) (parity_anti hx hl)]
  exact frontier_coef hx hl hm

/-- A frontier word and a partner of another index commute. -/
theorem frontier_comm_partner {j k : ℕ} (hj : j ≤ 6) (hk : k ≤ 6) (hjk : j ≠ k) :
    Commute (frontier x j) (partner x k) := by
  have hQj := parity_anti hx hj
  have hQk := parity_anti hx hk
  have hjk' := (frontier_isMajorana hx).anti j k hj hk hjk
  refine Commute.smul_right ?_ _
  show frontier x j*(parity x*frontier x k)=parity x*frontier x k*frontier x j
  calc frontier x j*(parity x*frontier x k)=-(parity x*frontier x j*frontier x k) := by
        rw [← mul_assoc,show frontier x j*parity x= -(parity x*frontier x j) by rw [hQj,neg_neg],
          neg_mul]
    _ = parity x*frontier x k*frontier x j := by rw [mul_assoc,hjk',mul_neg,neg_neg,mul_assoc]

end Window

section Flips
variable {x : ℕ → Fin K}

/-- The flip σ²_{x_l} anticommutes with f_l. -/
theorem flip_anti_frontier (l : ℕ) :
    spin (x l) 2*frontier x l= -(frontier x l*spin (x l) 2) := by
  have c := prefix_comm_two x l l
  have hs := spin_anti (x l) (show (2:Fin 3) ≠ 0 by decide)
  rw [frontier,← mul_assoc,← c.eq,mul_assoc,hs,mul_neg,mul_assoc]

/-- The flip σ²_{x_l} anticommutes with g_l. -/
theorem flip_anti_partner (l : ℕ) :
    spin (x l) 2*partner x l= -(partner x l*spin (x l) 2) := by
  have c := prefix_comm_two x 7 l
  rw [partner,mul_smul_comm,smul_mul_assoc,← smul_neg]
  congr 1
  rw [parity,← mul_assoc,← c.eq,mul_assoc,flip_anti_frontier l,mul_neg,mul_assoc]

/-- A string of σ² over sites other than w commutes with the Pauli matrices of w. -/
theorem prefix_comm_off {w : Fin K} (a : Fin 3) :
    ∀ k, (∀ i, i < k → x i ≠ w) → Commute (prefixWord x k) (spin w a)
  | 0, _ => Commute.one_left _
  | k+1, h => (prefix_comm_off a k fun i hi => h i (by omega)).mul_left
      (spin_comm (h k (by omega)) 2 a)

/-- f_k acts on the sites x_0, …, x_k. -/
theorem frontier_supported (k : ℕ) : IsSiteSupported ((range (k+1)).image x) (frontier x k) :=
  isSiteSupported_of_commute fun w hw a => by
    have h : ∀ i, i < k+1 → x i ≠ w := fun i hi e => hw (mem_image.mpr ⟨i,mem_range.mpr hi,e⟩)
    show Commute (prefixWord x k*spin (x k) 0) (spin w a)
    exact (prefix_comm_off a k fun i hi => h i (by omega)).mul_left
      (spin_comm (h k (by omega)) 0 a)

private theorem comm_of_anti_anti {A B q : Reg K} (hA : A*q= -(q*A)) (hB : B*q= -(q*B)) :
    Commute (A*B) q := by
  show A*B*q=q*(A*B)
  rw [mul_assoc,hB,mul_neg,← mul_assoc,hA,neg_mul,neg_neg,mul_assoc]

end Flips

section Supports
variable {x : ℕ → Fin K} (hx : ∀ i j, i ≤ 5+1 → j ≤ 5+1 → x i=x j → i=j)
include hx

/-- g_k acts on the sites x_k, …, x_6: at x_i with i < k the strings of Q and of
f_k both carry σ², so a Pauli matrix there meets two signs or none. -/
theorem partner_supported {k : ℕ} (hk : k ≤ 6) :
    IsSiteSupported ((Icc k 6).image x) (partner x k) :=
  isSiteSupported_of_commute fun w hw a => by
    refine Commute.smul_left ?_ _
    show Commute (prefixWord x 7*(prefixWord x k*spin (x k) 0)) (spin w a)
    by_cases hin : ∃ i, i < k ∧ x i=w
    · obtain ⟨i,hi,rfl⟩ := hin
      have hne : x k ≠ x i := fun e => by
        have := hx k i (by omega) (by omega) e
        omega
      by_cases ha : a=2
      · subst ha
        exact (prefix_comm_two x 7 i).mul_left
          ((prefix_comm_two x k i).mul_left (spin_comm hne 0 2))
      · rw [← mul_assoc]
        exact (comm_of_anti_anti (prefix_anti_spin hx ha 7 le_rfl i (by omega))
          (prefix_anti_spin hx ha k (by omega) i hi)).mul_left (spin_comm hne 0 a)
    · push Not at hin
      have h7 : ∀ i, i < 7 → x i ≠ w := fun i hi e => by
        by_cases hik : i < k
        · exact hin i hik e
        · exact hw (mem_image.mpr ⟨i,mem_Icc.mpr ⟨by omega,by omega⟩,e⟩)
      exact (prefix_comm_off a 7 h7).mul_left
        ((prefix_comm_off a k fun i hi => h7 i (by omega)).mul_left
          (spin_comm (h7 k (by omega)) 0 a))

/-- The parity commutes with the hopping generator of the window. -/
theorem parity_comm_hopGen : Commute (parity x) (hopGen 6 (frontier x)) :=
  Commute.sum_right _ _ _ fun j hj => by
    have hj' := mem_range.mp hj
    refine Commute.symm ?_
    exact comm_of_anti_anti (by rw [parity_anti hx (by omega),neg_neg])
      (by rw [parity_anti hx (by omega),neg_neg])

end Supports

section Band
variable {n : ℕ} {s : Fin (n+2)} (hs : s.val+6 ≤ n+1) {V : Reg (n+2)} (hV : HasSpread 4 V)
include hs hV

/-- **Upper band.** After a unitary of spread 4 the frontier word f_j has no
component along f_l for l > j+4: σ²_{x_l} commutes with V f_j V* and
anticommutes with f_l. -/
theorem band_frontier {j l : ℕ} (hl : l ≤ 6) (hjl : j+4 < l) :
    coef (frontier (shift s) l) (V*frontier (shift s) j*star V)=0 := by
  have hsup := hV _ _ (frontier_supported (x := shift s) j)
  have hout : shift s l ∉ thicken 4 ((range (j+1)).image (shift s)) := by
    intro hm
    obtain ⟨u,hu,h1,-⟩ := mem_thicken.mp hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [mem_range] at hi
    rw [shift_val (by omega),shift_val (by omega)] at h1
    omega
  exact coef_eq_zero_of_flip (spin_sq _ _) (commute_spin_of_not_mem hsup hout 2)
    (flip_anti_frontier l)

/-- **Lower band.** After a unitary of spread 4 the partner g_k has no component
along g_l for l < k-4. -/
theorem band_partner {k l : ℕ} (hk : k ≤ 6) (hlk : l+4 < k) :
    coef (partner (shift s) l) (V*partner (shift s) k*star V)=0 := by
  have hsup := hV _ _ (partner_supported (shift_injOn (R := 5) (by omega)) hk)
  have hout : shift s l ∉ thicken 4 ((Icc k 6).image (shift s)) := by
    intro hm
    obtain ⟨u,hu,-,h2⟩ := mem_thicken.mp hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [mem_Icc] at hi
    rw [shift_val (by omega),shift_val (by omega)] at h2
    omega
  exact coef_eq_zero_of_flip (spin_sq _ _) (commute_spin_of_not_mem hsup hout 2)
    (flip_anti_partner l)

end Band

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.FreeStall
