module

public import UniqueCFT.Conformal.Spectrum.Imaginary

/-! An annihilator in the energy graph of the range of a large
imaginary shift vanishes. Test it on heat regularizations of its first
coordinate. The two diagonal field coefficients have imaginary part
tending to zero, leaving only the energy commutator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge.Regular

open QFTInfra.WightmanAxiom QFTModel.Ising3D Diamond.Domain Filter
open scoped InnerProductSpace Topology

variable {R : WightmanFamily 2} {f : RealTest} (F : Regular R f) {t s : ℝ}

def shifted (t : ℝ) (x : space R) : space R := F.A x + offset t • x

theorem shifted_mem {x : space R} (hx : x ∈ hot R) :
    F.shifted t x ∈ (clock R).generatorDomain :=
  (energy_add (F.derivative _ hx).1 (energy_smul (offset t) (hot_mem hx)).1).1

theorem energy_shifted {x : space R} (hx : x ∈ hot R) :
    H R (F.shifted t x) = H R (F.A x) + offset t • H R x := by
  rw [shifted, (energy_add (F.derivative _ hx).1 (energy_smul (offset t) (hot_mem hx)).1).2,
    (energy_smul (offset t) (hot_mem hx)).2]

private theorem imag_shift (x y : space R) :
    (⟪x,offset t • y⟫_ℂ).im = t * (⟪x,y⟫_ℂ).re := by
  rw [inner_smul_right, offset, mul_assoc, Complex.I_mul_im, Complex.re_ofReal_mul]

private def defect (t : ℝ) (x : space R) (s : ℝ) : ℝ :=
  (⟪x,F.A ((timeHeat R).T s x)⟫_ℂ).im +
    (⟪H R x,F.A ((timeHeat R).T s (H R x))⟫_ℂ).im +
    t * ((⟪x,(timeHeat R).T s x⟫_ℂ).re + (⟪H R x,(timeHeat R).T s (H R x)⟫_ℂ).re)

private theorem defect_limit (t : ℝ) (x : space R) :
    Tendsto (F.defect t x) (𝓝[>] 0) (𝓝 (t * (‖x‖^2 + ‖H R x‖^2))) := by
  have hq (y : space R) : Tendsto (fun s => (⟪y,(timeHeat R).T s y⟫_ℂ).re)
      (𝓝[>] 0) (𝓝 (‖y‖^2)) := by
    have h := (tendsto_const_nhds (x := y)).inner (𝕜 := ℂ) (timeHeat_tendsto R y)
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact (Complex.continuous_re.tendsto _).comp h
  simpa only [zero_add] using! ((F.imaginary_zero x).add (F.imaginary_zero (H R x))).add
    (((hq x).add (hq (H R x))).const_mul t)

private theorem defect_bound {x : space R} (hx : x ∈ (clock R).generatorDomain)
    (ho : ∀ y ∈ hot R,
      ⟪x,F.shifted t y⟫_ℂ + ⟪H R x,H R (F.shifted t y)⟫_ℂ = 0) (hs : 0 < s) :
    |F.defect t x s| ≤ ‖H R x‖ * (F.C * (‖x‖ + ‖H R x‖)) := by
  let y := (timeHeat R).T s x
  have hy : y ∈ hot R := Magnetic.mem_core _ hs x
  have he : H R y = (timeHeat R).T s (H R x) :=
    (heat_preserves_energy (positiveSpectrum R Diamond.time time_future) hs.le hx).2
  have h := congrArg Complex.im (ho y hy)
  rw [F.energy_shifted hy, shifted, inner_add_right, inner_add_right, Complex.add_im,
    Complex.add_im, Complex.add_im, imag_shift, imag_shift, Complex.zero_im] at h
  have hd : F.defect t x s = -(⟪H R x,H R (F.A y) - F.A (H R y)⟫_ℂ).im := by
    rw [defect, ← he, inner_sub_right, Complex.sub_im]
    unfold y at *
    linarith
  rw [hd,abs_neg]
  refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((F.derivative y hy).2.trans ?_) (norm_nonneg _)))
  apply mul_le_mul_of_nonneg_left _ F.nonneg
  rw [he]
  exact add_le_add ((timeHeat R).contract _ hs.le _) ((timeHeat R).contract _ hs.le _)

theorem annihilator_zero (ht : 2*F.C < |t|) {x : space R}
    (hx : x ∈ (clock R).generatorDomain)
    (ho : ∀ y ∈ hot R,
      ⟪x,F.shifted t y⟫_ℂ + ⟪H R x,H R (F.shifted t y)⟫_ℂ = 0) : x = 0 := by
  have he := le_of_tendsto (F.defect_limit t x).abs
    (show ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |F.defect t x s| ≤ ‖H R x‖ * (F.C * (‖x‖ + ‖H R x‖)) from
      by filter_upwards [self_mem_nhdsWithin] with s hs using F.defect_bound hx ho hs)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖^2 + ‖H R x‖^2)] at he
  by_contra hn
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hn
  have hb : ‖H R x‖ * (‖x‖ + ‖H R x‖) ≤ 2 * (‖x‖^2 + ‖H R x‖^2) := by
    nlinarith [sq_nonneg (‖x‖ - ‖H R x‖)]
  have hl := mul_lt_mul_of_pos_right ht (by positivity : 0 < ‖x‖^2 + ‖H R x‖^2)
  linarith only [hl,he,mul_le_mul_of_nonneg_left hb F.nonneg]

end UniqueCFT.GNS.Spectrum.Edge.Regular
end
