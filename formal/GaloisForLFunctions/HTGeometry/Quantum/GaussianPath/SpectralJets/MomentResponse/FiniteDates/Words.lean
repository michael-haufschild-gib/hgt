import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Digits
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Scale

/-! # Four harmonics per selected energy

Squaring the product yields one mode per pair of words. Off the
diagonal, the frequency is a nonzero charge of height at most three. -/

open Finset
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
noncomputable section
variable {I : Type} [Fintype I]

abbrev Word (I : Type) := I → Fin 4

def turn (E t : ℝ) := Complex.exp (-(Complex.I*((t:ℂ)*E)))

def offset (z : I → ℂ) (a : Word I) := ∏ i, z i ^ (a i).val

def signal (E : I → ℝ) (z : I → ℂ) (t : ℝ) :=
  ∏ i, shortSum (turn (E i) t * z i)

def energy (E : I → ℝ) (a : Word I) := ∑ i, ((a i).val:ℝ) * E i

theorem offset_norm {z : I → ℂ} (hz : ∀ i, ‖z i‖ = 1) (a : Word I) :
    ‖offset z a‖ = 1 := by
  simp only [offset,norm_prod,norm_pow,hz,one_pow,prod_const_one]

private theorem factor (E : I → ℝ) (z : I → ℂ) (t : ℝ) (a : Word I) :
    offset (fun i => turn (E i) t * z i) a = offset z a * turn (energy E a) t := by
  simp only [offset,turn,mul_pow,prod_mul_distrib,←Complex.exp_nat_mul,←Complex.exp_sum]
  rw [mul_comm]
  congr 2
  simp only [energy,Complex.ofReal_sum,mul_sum,←sum_neg_distrib]
  exact sum_congr rfl fun i _ => by push_cast; ring

private theorem waves (x y t : ℝ) :
    turn x t * conj (turn y t) = Complex.exp (Complex.I * (((y-x:ℝ):ℂ)*t)) := by
  rw [turn,turn,←Complex.exp_conj,map_neg,map_mul,Complex.conj_I,map_mul,
    Complex.conj_ofReal,Complex.conj_ofReal,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem forced {E : I → ℝ} {w : I → ℂ} {t : ℝ} (h : ∀ i, ‖turn (E i) t-w i‖ ≤ 2/5) :
    (12:ℝ)^Fintype.card I ≤ ‖signal E (fun i => (ray (w i))⁻¹) t‖^2 := by
  rw [signal,norm_prod,←prod_pow,←show ∏ _ : I, (12:ℝ) = 12^Fintype.card I by rw [prod_const,card_univ]]
  refine prod_le_prod (by intros; norm_num) fun i _ => ?_
  have hu : ‖turn (E i) t‖ = 1 := by simp [turn,Complex.norm_exp]
  exact short_lower (by rw [norm_mul,norm_inv,ray_norm,hu,inv_one,one_mul]) (alignment hu (h i))

theorem expansion [DecidableEq I] (E : I → ℝ) (z : I → ℂ) (t : ℝ) :
    ((‖signal E z t‖^2:ℝ):ℂ) =
      ∑ a : Word I, ∑ b : Word I, offset z a * conj (offset z b) *
        Complex.exp (Complex.I*(((energy E b-energy E a:ℝ):ℂ)*t)) := by
  have hex : signal E z t = ∑ a : Word I, offset z a * turn (energy E a) t := by
    unfold signal shortSum
    rw [prod_univ_sum (κ:=fun _ : I => Fin 4) (fun _ => univ)
      (fun i j => (turn (E i) t * z i) ^ j.val),Fintype.piFinset_univ]
    exact sum_congr rfl fun a _ => factor E z t a
  rw [Complex.ofReal_pow,←Complex.mul_conj',hex,map_sum,sum_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    rw [map_mul,mul_mul_mul_comm,waves]

variable {K : ℕ} {S : Finset (Fin K)}
abbrev Kept (S : Finset (Fin K)) := {j : Fin K // j ∉ S}

theorem kept_size (S : Finset (Fin K)) : Fintype.card (Kept S) = K-S.card := by
  change Fintype.card {j : Fin K // j ∉ S} = _
  rw [Fintype.card_subtype_compl (fun j => j ∈ S),Fintype.card_fin]
  congr 1
  exact Fintype.card_coe S

/-- A pair of distinct words gives a nonzero integer form on the
original K slots, vanishing at the omitted slots. -/
theorem energy_gap (hK : 3 ≤ K) {E : Fin K → ℝ} {δ : ℝ} (hs : spaced S E δ)
    {a b : Word (Kept S)} (hn : a ≠ b) :
    δ ≤ |energy (fun i : Kept S => E i.val) b-energy (fun i : Kept S => E i.val) a| := by
  let m : Fin K → ℤ := fun j => if h : j ∉ S then
    ((b ⟨j,h⟩).val:ℤ) - (a ⟨j,h⟩).val else 0
  have hmem : m ∈ band K := by
    apply (mem_band _).mpr
    intro i
    unfold m
    split
    · next hi =>
        have h₁ := (b ⟨i,hi⟩).isLt
        have h₂ := (a ⟨i,hi⟩).isLt
        exact abs_le.mpr ⟨by omega,by omega⟩
    · simp
  have hz (i) (hi : i ∈ S) : m i=0 := by simp [m,hi]
  have hne : m ≠ 0 := by
    intro hm
    apply hn
    funext i
    have hi := congrFun hm i.val
    simp only [m,dif_pos i.property,Pi.zero_apply] at hi
    change ((b i).val:ℤ) - (a i).val = 0 at hi
    exact Fin.ext (by omega)
  have he : form E m = energy (fun i : Kept S => E i.val) b -
      energy (fun i : Kept S => E i.val) a := by
    unfold form energy
    rw [←Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ S),
      sum_eq_zero (fun j _ => by rw [hz _ j.property,Int.cast_zero,zero_mul]),zero_add,
      ←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [m,dif_pos i.property,Int.cast_sub,Int.cast_natCast,sub_mul]
  exact he ▸ hs m hmem hne hz

#print axioms energy_gap
#print axioms expansion
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
