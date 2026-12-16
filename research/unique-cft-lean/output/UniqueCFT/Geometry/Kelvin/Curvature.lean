module

public import UniqueCFT.Geometry.Kelvin.Quadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Inversion transforms a quadratic supporting inequality exactly.
The error in the original graph is multiplied by the squared distance
to the pole. The normal displacement of the pole contributes a term
of first order with the favorable sign. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Set Filter
open scoped Topology ComplexConjugate

def reflected (a n : ℂ) := -(a / conj a) * conj n

variable {z a n p c : ℂ} {B : Set ℂ} {K : ℝ}

theorem reflected_unit (ha : a ≠ 0) (hn : ‖n‖ = 1) : ‖reflected a n‖ = 1 := by
  rw [reflected,norm_mul,norm_neg,norm_div,Complex.norm_conj,Complex.norm_conj,
    hn,mul_one,div_self (norm_ne_zero_iff.mpr ha)]

private theorem complex_identity (ha : a ≠ 0) (hz : z ≠ 0) (n : ℂ) :
    n * conj (z-a) =
      (conj (reflected a n) * (inv z-inv a) -
        n * conj a * ((‖inv z-inv a‖^2:ℝ):ℂ)) * ((‖z‖^2:ℝ):ℂ) := by
  have ha' : conj a ≠ 0 := by simpa using ha
  have hz' : conj z ≠ 0 := by simpa using hz
  rw [Complex.ofReal_pow,Complex.ofReal_pow,← Complex.mul_conj',← Complex.mul_conj']
  simp only [reflected,inv,map_neg,map_mul,map_div₀,map_sub,map_inv₀,Complex.conj_conj]
  field_simp
  ring

theorem inversion_dot (ha : a ≠ 0) (hz : z ≠ 0) (n : ℂ) :
    dot n (z-a) =
      (dot (reflected a n) (inv z-inv a) - dot n a * ‖inv z-inv a‖^2) * ‖z‖^2 := by
  have hi (w : ℂ) : (n * conj w).re = dot n w := by
    rw [← Complex.conj_re (n * conj w),map_mul,Complex.conj_conj]
    rfl
  have hs (w : ℂ) (r : ℝ) : (w * (r:ℂ)).re = w.re * r := by simp
  have h := congrArg Complex.re (complex_identity ha hz n)
  rw [hi,hs,Complex.sub_re,hs,hi] at h
  exact h

theorem inversion_sq (ha : a ≠ 0) (hz : z ≠ 0) :
    ‖z-a‖^2 = ‖a‖^2 * ‖inv z-inv a‖^2 * ‖z‖^2 := by
  rw [← dist_eq_norm,← dist_eq_norm,inv,inv,dist_inv_inv₀
    (by simpa using hz) (by simpa using ha),Complex.dist_conj_conj,
    Complex.norm_conj,Complex.norm_conj]
  have ha' := norm_ne_zero_iff.mpr ha
  have hz' := norm_ne_zero_iff.mpr hz
  field_simp

theorem inversion_iff (ha : a ≠ 0) (hz : z ≠ 0) (n : ℂ) (t : ℝ) :
    dot n (z-a) < t * ‖z-a‖^2 ↔
      dot (reflected a n) (inv z-inv a) < (dot n a+t*‖a‖^2) * ‖inv z-inv a‖^2 := by
  rw [inversion_dot ha hz,inversion_sq ha hz,← mul_assoc t,
    mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))]
  constructor <;> intro h <;> linarith only [h]

theorem QuadraticAt.convex_of_pole (h : QuadraticAt B p n K)
    (ha : p-c ≠ 0) (hc : dot n (p-c) + K*‖p-c‖^2 < 0) :
    ConvexAt ((fun z => c + inv z) ⁻¹' B) (inv (p-c)) (reflected (p-c) n) := by
  have hi : inv (p-c) ≠ 0 := fun h => ha (involutive.injective (h.trans inv_zero.symm))
  have ht : Tendsto (fun z => c + inv z) (𝓝 (inv (p-c))) (𝓝 p) := by
    have h' : Tendsto (fun z => c + inv z) (𝓝 (inv (p-c))) (𝓝 (c + inv (inv (p-c)))) :=
      tendsto_const_nhds.add (continuousAt_inv hi)
    rwa [inv_inv,show c + (p-c) = p by abel] at h'
  refine ⟨reflected_unit ha h.unit,-(dot n (p-c) + K*‖p-c‖^2),
    -(dot n (p-c) + (-K)*‖p-c‖^2),neg_pos.mpr hc,?_,?_⟩
  · linarith only [mul_nonneg h.nonneg (sq_nonneg ‖p-c‖)]
  filter_upwards [ht.eventually h.bounds, eventually_ne_nhds hi] with z hz hne
  have hi' : inv z ≠ 0 := by simpa [inv] using hne
  have ho (t : ℝ) := inversion_iff ha hi' n t
  rw [show c + inv z - p = inv z - (p-c) by abel] at hz
  simp only [inv_inv] at ho
  rw [neg_neg,neg_neg]
  exact ⟨fun hl => hz.1 ((ho (-K)).mpr hl),fun hu => (ho K).mp (hz.2 hu)⟩

variable {e q : ℂ} {b l : ℝ}

theorem pole_bound (hn : ‖n‖ = 1) (hK : 0 ≤ K)
    (he : ‖e‖ = 1) (hb : 0 < b) (hb' : b ≤ 1) (ht : b ≤ dot n (-e))
    (hl : 0 < l) (hk : 8*K*l < b) (hp : ‖p-q‖ ≤ b*l/4) :
    p-(q-l • e) ≠ 0 ∧ dot n (p-(q-l • e)) + K*‖p-(q-l • e)‖^2 < 0 := by
  have ha : p-(q-l • e) = (p-q) - l • (-e) := by rw [smul_neg,sub_neg_eq_add]; abel
  have hd : dot n (p-(q-l • e)) ≤ -3*b*l/4 := by
    rw [ha,dot_sub,dot_smul]
    have hu := (le_abs_self _).trans (dot_bound n (p-q))
    rw [hn,one_mul] at hu
    linarith only [hu,mul_le_mul_of_nonneg_left ht hl.le,hp]
  have hu : ‖p-(q-l • e)‖ ≤ 2*l := by
    rw [ha]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg hl.le,norm_neg,he,mul_one]
    linarith only [hp,mul_le_mul_of_nonneg_right hb' hl.le,hl]
  constructor
  · intro hz
    rw [hz,dot,mul_zero,Complex.zero_re] at hd
    linarith only [hd,mul_pos hb hl]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hK
  linarith only [hd,hh,mul_lt_mul_of_pos_right hk hl,mul_pos hb hl]

theorem QuadraticAt.convex_inversion (h : QuadraticAt B p n K)
    (he : ‖e‖ = 1) (hb : 0 < b) (hb' : b ≤ 1) (ht : b ≤ dot n (-e))
    (hl : 0 < l) (hk : 8*K*l < b) (hp : ‖p-q‖ ≤ b*l/4) :
    ConvexAt ((fun z => (q-l • e) + inv z) ⁻¹' B)
      (inv (p-(q-l • e))) (reflected (p-(q-l • e)) n) := by
  obtain ⟨ha,hc⟩ := pole_bound h.unit h.nonneg he hb hb' ht hl hk hp
  exact h.convex_of_pole ha hc

end UniqueCFT.Geometry.Kelvin
end
