module

public import StressTensor.IsingIII.RadialSpin.Odd.Angular.Main
import StressTensor.Shear.Tilt
import UniqueCFT.Lattice.TwoPoint.Full
import Mathlib.Tactic.Linarith

/-! Below energy two the spin-even states are scalars. In particular
neither a vector nor an axial vector can have energy Δ + 1. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open QFTInfra.Foundation UniqueCFT.Radial
open StressTensor.Separation StressTensor.Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {d : ℝ} {x : Space μ}

/-- A half turn fixes the state because the open frequency band contains
only zero. Combining it with inversion fixes the third coordinate mirror. -/
private theorem third_fixed (hd : 0 < d) (hb : d < 2)
    (he : UniqueCFT.Radial.Even hμ x) (hx : Mode hcf.1 d x) :
    reflect hμ (axis 2) x = x := by
  have ha : x ∈ angularSpace hμ 1 := by
    simpa only [Nat.cast_one] using
      even_angular hμ hcf (m := 1) le_rfl hd (by norm_num; exact hb) he hx
  have hband : band 1 = {0} := by
    ext k
    rw [band, Int.ceil_one, Finset.mem_Ioo, Finset.mem_singleton]
    omega
  have ht : turn hμ 0 1 (Real.pi / 2) x = x := by
    apply ext_inner_left ℝ
    intro y
    obtain ⟨c, hc⟩ := (angularSpace_iff hμ).mp ha (innerSL ℝ y)
    have hp := hc Real.pi
    have hz := hc 0
    simp only [hband, Finset.sum_singleton, wave_zero, mul_one, zero_div, turn_zero] at hp hz
    exact Complex.ofReal_inj.mp (hp.trans hz.symm)
  have hn : planeNormal 0 1 (Real.pi / 2) = (-1 : ℝ) • axis 0 := by simp [planeNormal]
  rw [turn_apply, hn, reflect_normal_smul hμ _ (by norm_num)] at ht
  apply (reflect hμ (axis 1)).injective
  apply (reflect hμ (axis 0)).injective
  rw [invert_axis, hx.invert_fixed hμ hb.le he, ht]

/-- Conjugate the fixed coordinate mirror by a reflection taking its
normal to an arbitrary normal of the same length. -/
theorem even_scalar (hd : 0 < d) (hb : d < 2)
    (he : UniqueCFT.Radial.Even hμ x) (hx : Mode hcf.1 d x) : Scalar hμ x := by
  intro y
  by_cases hy : y = 0
  · exact hy ▸ reflect_origin hμ x
  let v := radius y • axis 2 - y
  have hv : (mirror v).motion (radius y • axis 2) = y :=
    mirror_compare (by rw [UniqueCFT.sqLength_smul, axis_sqLength, mul_one, UniqueCFT.radius_sq])
  have he' : UniqueCFT.Radial.Even hμ (reflect hμ v x) := by
    apply Subtype.ext
    rw [spin_val, reflect_val, Shear.reflect_spin, ← spin_val, show spin hμ x = x from he]
  have ht := third_fixed hμ hcf hd hb he' (hx.reflect_mode hμ v)
  rw [← hv, ← reflect_conjugate, reflect_normal_smul hμ _ (UniqueCFT.radius_pos_of_ne y hy).ne',
    ht, reflect_twice]

theorem axis_vector_zero {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (j : Fin 3) {x : Space μ}
    (he : UniqueCFT.Radial.Even hμ x) (hx : Mode hcf.1 (Δ + 1) x)
    (hr : ∀ k : Fin 3, reflect hμ (axis k) x = (ε * (if k = j then -1 else 1 : ℝ)) • x) :
    x = 0 := by
  obtain ⟨_, hK, _⟩ := hcf.2
  obtain ⟨hlo, hhi⟩ := UniqueCFT.TwoPoint.strict_dimension_bounds (ν := ν) hμ hcf.1 hK
  have hs := even_scalar hμ hcf (by linarith only [hlo]) (by linarith only [hhi]) he hx
  by_contra hn
  have hi (k : Fin 3) : ε * (if k = j then -1 else 1 : ℝ) = 1 :=
    smul_left_injective ℝ (m := x) hn
      ((hr k).symm.trans ((hs (axis k)).trans (one_smul ℝ x).symm))
  rcases hε with rfl | rfl
  · have h := hi j
    norm_num at h
  obtain ⟨k, hk⟩ := exists_ne j
  have h := hi k
  norm_num [hk] at h

end StressTensor.IsingIII.RadialSpin.Odd
end
