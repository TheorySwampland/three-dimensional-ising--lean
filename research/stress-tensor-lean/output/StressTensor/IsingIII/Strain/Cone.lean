module

public import StressTensor.IsingIII.Strain.Basic
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring

/-! A scalar mean value on the moving segment expresses the normalized
variation through a continuous function of both endpoints, the
direction and the intermediate time. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Strain

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {v : Fin 3 → RealTest} {Δ s : ℝ} {p e : Point 2}

private theorem velocity_smooth (v : Fin 3 → RealTest) :
    ContDiff ℝ ∞ (velocity v) :=
  contDiff_pi.mpr fun i => (v i).smooth _

private theorem directional_mean (v : Fin 3 → RealTest) (y u : Point 2) (hs : 0 < s) :
    ∃ t ∈ Set.Ioo 0 s, (fderiv ℝ (velocity v) (y + t • u) u) ⬝ᵥ u =
      ((velocity v (y + s • u) - velocity v y) ⬝ᵥ u) / s := by
  let L : Point 2 →ₗ[ℝ] ℝ := {
    toFun := fun a => a ⬝ᵥ u
    map_add' := fun a b => add_dotProduct a b u
    map_smul' := fun c a => smul_dotProduct c a u }
  let g (t : ℝ) := y + t • u
  have hg (t : ℝ) : HasDerivAt g u t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add y
  have hd (t : ℝ) : HasDerivAt (fun b => velocity v (g b) ⬝ᵥ u)
      ((fderiv ℝ (velocity v) (g t) u) ⬝ᵥ u) t :=
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (((velocity_smooth v).differentiable (by simp) (g t)).hasFDerivAt.comp_hasDerivAt t (hg t))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun b => velocity v (g b) ⬝ᵥ u)
    (fun t => (fderiv ℝ (velocity v) (g t) u) ⬝ᵥ u) hs
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  exact ⟨t,ht,by simpa only [g, zero_smul, add_zero, sub_zero, sub_dotProduct] using he⟩

private abbrev Parameters := Point 2 × Point 2 × ℝ × ℝ

private def sampleRate (Δ : ℝ) (v : Fin 3 → RealTest) (z : Parameters) : ℝ :=
  (-2 * Δ) * (((fderiv ℝ (velocity v) (z.1 + z.2.2.2 • z.2.1) z.2.1) ⬝ᵥ z.2.1) /
    (z.2.1 ⬝ᵥ z.2.1)) +
    (Δ / 3) * (divergence v (z.1 + z.2.2.1 • z.2.1) + divergence v z.1)

private theorem rate_sample (Δ : ℝ) (v : Fin 3 → RealTest) (y u : Point 2) (hs : 0 < s) :
    ∃ t ∈ Set.Ioo 0 s, rate Δ v (y + s • u) y = sampleRate Δ v (y,u,s,t) := by
  obtain ⟨t,ht,he⟩ := directional_mean v y u hs
  refine ⟨t,ht,?_⟩
  simp only [rate, sampleRate, add_sub_cancel_left, UniqueCFT.radius_sq_eq_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, he]
  rw [mul_div_mul_left _ _ hs.ne', div_div]

private theorem sampleRate_continuousAt (Δ : ℝ) (v : Fin 3 → RealTest)
    (p : Point 2) (he : radius e = 1) :
    ContinuousAt (sampleRate Δ v) (p,e,0,0) := by
  have hu : Continuous (fun z : Parameters => z.2.1) := continuous_snd.fst
  have hx : Continuous (fun z : Parameters => z.1 + z.2.2.2 • z.2.1) :=
    continuous_fst.add (continuous_snd.snd.snd.smul hu)
  have hy : Continuous (fun z : Parameters => z.1 + z.2.2.1 • z.2.1) :=
    continuous_fst.add (continuous_snd.snd.fst.smul hu)
  have hD := (((velocity_smooth v).continuous_fderiv (by simp)).comp hx).clm_apply hu
  have hn : e ⬝ᵥ e ≠ 0 := by rw [← UniqueCFT.radius_sq_eq_dotProduct, he, one_pow]; exact one_ne_zero
  have hdiv := (divergence v).continuous
  exact (continuousAt_const.mul ((hD.dotProduct hu).continuousAt.div
    (hu.dotProduct hu).continuousAt hn)).add
    (continuousAt_const.mul ((hdiv.comp hy).add (hdiv.comp continuous_fst)).continuousAt)

private theorem sampleRate_center (Δ : ℝ) (v : Fin 3 → RealTest)
    (p : Point 2) (he : radius e = 1) :
    sampleRate Δ v (p,e,0,0) = (-2 * Δ) * slope v p e := by
  simp only [sampleRate, slope, zero_smul, add_zero]
  rw [← UniqueCFT.radius_sq_eq_dotProduct, he, one_pow]
  ring

/-- A fixed sign and a positive lower bound work simultaneously on a
ball of centers, an open neighborhood of directions, and all short
positive steps. Nearby directions need not have length exactly one. -/
theorem exists_cone (hd : 0 < Δ) (he : radius e = 1) (hne : slope v p e ≠ 0) :
    ∃ (δ d c : ℝ), 0 < δ ∧ (d = 1 ∨ d = -1) ∧ 0 < c ∧
      ∀ y u : Point 2, dist y p < δ → dist u e < δ → ∀ s : ℝ, 0 < s → s < δ →
        c ≤ d * rate Δ v (y + s • u) y := by
  have hn : sampleRate Δ v (p,e,0,0) ≠ 0 := by
    rw [sampleRate_center Δ v p he]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hd.ne') hne
  obtain ⟨d,hd',hp⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ 0 < d * sampleRate Δ v (p,e,0,0) := by
    rcases hn.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact neg_pos.mpr h⟩
    · exact ⟨1, Or.inl rfl, by rwa [one_mul]⟩
  have hlim := (sampleRate_continuousAt Δ v p he).tendsto.const_mul d
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp
    (hlim.eventually_const_lt (half_lt_self hp))
  refine ⟨δ,d,_,hδ,hd',half_pos hp,?_⟩
  intro y u hy hu s hs hs'
  obtain ⟨t,ht,hr⟩ := rate_sample Δ v y u hs
  rw [hr]
  apply le_of_lt
  apply hnear (y := (y,u,s,t))
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs, abs_of_pos ht.1]
  exact max_lt hy (max_lt hu (max_lt hs' (ht.2.trans hs')))

end StressTensor.IsingIII.Strain
end
