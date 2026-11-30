module

public import NonzeroQFT.HankelMollification
import Mathlib.Analysis.Complex.Liouville

/-! Cauchy's estimate for displacement of a uniformly mollified moment cluster. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Set Metric

/-- A half-plane bound controls the oscillation on the central real interval. -/
theorem norm_sub_le_of_bounded_halfPlane {G : ℂ → ℂ} {δ B : ℝ} (hδ : 0 < δ)
    (hd : DifferentiableOn ℂ G {z | -δ < z.re})
    (hB : ∀ z, -δ < z.re → ‖G z‖ ≤ B) {t : ℝ} (ht : |t| ≤ δ / 4) :
    ‖G t - G 0‖ ≤ (2 * B / δ) * |t| := by
  let s := closedBall (0 : ℂ) (δ / 4)
  have hball (z : ℂ) (hz : z ∈ s) : closedBall z (δ / 2) ⊆ {w : ℂ | -δ < w.re} := by
    intro w hw
    have hz' : ‖z‖ ≤ δ / 4 := by simpa [s, mem_closedBall, dist_eq_norm] using hz
    have hw' : ‖w - z‖ ≤ δ / 2 := mem_closedBall_iff_norm.mp hw
    have hw'' := (abs_le.mp (Complex.abs_re_le_norm (w - z))).1
    have hz'' := (abs_le.mp (Complex.abs_re_le_norm z)).1
    simp only [Complex.sub_re] at hw''
    change -δ < w.re
    linarith
  have hd' (z : ℂ) (hz : z ∈ s) : DifferentiableAt ℂ G z :=
    hd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (hball z hz (mem_closedBall_self (by positivity))))
  have hc (z : ℂ) (hz : z ∈ s) : ‖deriv G z‖ ≤ 2 * B / δ := by
    calc
      ‖deriv G z‖ ≤ B / (δ / 2) :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hδ)
          (hd.diffContOnCl_ball (hball z hz))
          (fun w hw => hB w (hball z hz (sphere_subset_closedBall hw)))
      _ = 2 * B / δ := by ring
  have h0 : (0 : ℂ) ∈ s := mem_closedBall_self (by positivity)
  have htc : (t : ℂ) ∈ s := by simpa [s, mem_closedBall, dist_eq_norm] using ht
  simpa using (convex_closedBall (0 : ℂ) (δ / 4)).norm_image_sub_le_of_norm_deriv_le
    hd' hc h0 htc

/-- Moving the right cluster a small real distance changes the actual smeared moment by
at most a constant times that distance, uniformly in the profiles of all unit bumps. -/
theorem UniformMollifiedClusterExtension.real_sub_le {μ : FieldLaw} {m : FieldMirror} {v : Point 2}
    {k l : ℕ} {x : Fin k → Point 2} {y : Fin l → Point 2} {δ r B : ℝ}
    (h : UniformMollifiedClusterExtension μ m v x y δ r B) (hδ : 0 < δ)
    (f : Fin k → RealTest) (g : Fin l → RealTest)
    (hf : ∀ i, IsUnitBumpAt (f i) (x i) r) (hg : ∀ j, IsUnitBumpAt (g j) (y j) r)
    {t : ℝ} (ht : |t| ≤ δ / 4) :
    |mixedMoment μ (Fin.append (fun i => m.reflectTest (f i)) (fun j => shiftProbe (t • v) (g j))) -
      mixedMoment μ (Fin.append (fun i => m.reflectTest (f i)) g)| ≤ (2 * B / δ) * |t| := by
  obtain ⟨G,hd,_,hG,hB⟩ := h f g hf hg
  have h := norm_sub_le_of_bounded_halfPlane hδ hd hB ht
  have h0 := hG 0 (by linarith)
  have hshift : (fun j => shiftProbe ((0 : ℝ) • v) (g j)) = g := by
    funext j
    exact SchwartzMap.ext fun z => by simp
  rw [hshift] at h0
  rw [Complex.ofReal_zero] at h0
  rw [hG t (by linarith [(abs_le.mp ht).1]), h0, ← Complex.ofReal_sub] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
