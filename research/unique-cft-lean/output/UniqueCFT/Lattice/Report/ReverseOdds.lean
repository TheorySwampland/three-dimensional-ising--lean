module

public import UniqueCFT.Lattice.Report.ReverseCovariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Changing a single prescribed coarse symbol is an exact tilt of
the reverse law. Scaling its likelihood ratio makes the test bounded
by one independently of the other observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D
open scoped Classical

namespace Law

variable {A B : Type} [Fintype A] [Fintype B] (q : Law A)
    {f g L K : A → ℝ} {m : ℝ}

theorem tilt_rescale (hL : ∀ z, 0 < L z) (hK : ∀ z, 0 < K z)
    (hm : 0 < m) (he : ∀ z, L z = m * K z) :
    q.tilt L hL = q.tilt K hK := by
  have hh : q.mean L = m * q.mean K := by rw [← q.mean_const_mul, ← funext he]
  ext z
  simp only [tilt, hh, he z]
  rw [mul_left_comm, mul_div_mul_left _ _ hm.ne']

theorem tilt_difference (hL : ∀ z, 0 < L z) (hg : ∀ z, 0 < g z)
    (hK : ∀ z, 0 < K z) (hm : 0 < m) (he : ∀ z, L z * g z = m * K z) (f : A → ℝ) :
    let p := q.tilt L hL
    ((q.tilt K hK).mean f - p.mean f) * p.mean g = p.covariance f g := by
  intro p
  have hu : p.tilt g hg = q.tilt K hK := by
    rw [show p = q.tilt L hL from rfl, tilt_tilt]
    exact q.tilt_rescale _ _ hm he
  rw [← hu, sub_mul, mul_comm _ (p.mean g), tilt_mul_mean, covariance]
  exact congrArg (· - _) (congrArg p.mean (funext fun _ => mul_comm _ _))

theorem observed_difference (T : Site → A → Law B) (O : Finset Site) {x y : Site → B}
    (ho : (0:Site) ∈ O) (hxy : ∀ j ∈ O, j ≠ 0 → x j = y j)
    (hm : 0 < m) (f : A → ℝ) :
    let p := q.observed T O x
    let g := fun z => m * ((T 0 z).mass (y 0) / (T 0 z).mass (x 0))
    ((q.observed T O y).mean f - p.mean f) * p.mean g = p.covariance f g := by
  intro p g
  refine q.tilt_difference _ (g := g)
    (fun z => mul_pos hm (div_pos ((T 0 z).positive _) ((T 0 z).positive _))) _ hm ?_ f
  intro z
  have he : ∏ j ∈ O.erase 0, (T j z).mass (x j) =
      ∏ j ∈ O.erase 0, (T j z).mass (y j) :=
    Finset.prod_congr rfl fun j hj => congrArg (T j z).mass
      (hxy j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  dsimp only [g]
  rw [← Finset.prod_erase_mul O (fun j => (T j z).mass (x j)) ho,
    ← Finset.prod_erase_mul O (fun j => (T j z).mass (y j)) ho, he]
  have hp := (T 0 z).positive (x 0)
  field_simp

theorem odds_bounds (b c : A) (hm : 0 < m) (hb : m ≤ q.mass b) (hc : m ≤ q.mass c) :
    m^2 ≤ m * (q.mass b / q.mass c) ∧ |m * (q.mass b / q.mass c)| ≤ 1 := by
  have hp := q.positive c
  rw [pow_two, abs_of_pos (mul_pos hm (div_pos (q.positive b) hp))]
  constructor
  · exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr
      ((mul_le_of_le_one_right hm.le (q.le_one _)).trans hb)) hm.le
  · rw [← mul_div_assoc, div_le_iff₀ hp, one_mul]
    exact (mul_le_of_le_one_right hm.le (q.le_one _)).trans hc

end Law
end UniqueCFT.Report
end
