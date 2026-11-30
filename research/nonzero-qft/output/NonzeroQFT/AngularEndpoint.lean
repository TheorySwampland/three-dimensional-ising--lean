module

public import NonzeroQFT.AngularInsertion
public import NonzeroQFT.AngularStripGlue
public import NonzeroQFT.AngularTube

/-! Reflection and the imaginary-angle norm identity for lower-order endpoint clusters. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Complex Filter Set
open scoped Topology ComplexConjugate

/-- Reflect one coordinate of a complex spacetime point. -/
def angularTimeReflection (i : Fin 3) (x : Fin 3 → ℂ) (k : Fin 3) : ℂ :=
  if k = i then -x k else x k

/-- Reflection and complex conjugation send the left endpoint at angle
`-conj u` to the rotation of the reflected endpoint at angle `u`. -/
theorem angularTimeReflection_conj_planeAction {i j : Fin 3} (hij : i ≠ j)
    (u : ℂ) (x : Fin 3 → ℂ) :
    angularTimeReflection i (fun k => conj (complexPlaneAction i j (-conj u) x k)) =
      complexPlaneAction i j u (angularTimeReflection i (fun k => conj (x k))) := by
  funext k
  rcases eq_or_ne k i with rfl | hki
  · simp [angularTimeReflection, complexPlaneAction, hij.symm, Complex.cos_conj, Complex.sin_conj]
    ring
  rcases eq_or_ne k j with rfl | hkj
  · simp [angularTimeReflection, complexPlaneAction, hij.symm, Complex.cos_conj, Complex.sin_conj]
  · simp [angularTimeReflection, complexPlaneAction, hki, hkj]

/-- In (A42) the full complex Gram formula is unnecessary once the cluster orbit
is holomorphic. The real Gram identity for the two oppositely rotated endpoints,
together with rotation invariance at the preceding even order, suffices. -/
theorem norm_endpoint_imaginary_rotation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : ℂ → H} {r : ℝ} (hr : 0 < r) (hV : DifferentiableOn ℂ V (angularVerticalStrip 0 r))
    (hGram : ∀ t : ℝ, |t| < r → inner ℂ (V (-(t : ℂ))) (V (t : ℂ)) = inner ℂ (V 0) (V 0))
    (b : ℝ) : ‖V ((b : ℂ)*I)‖ = ‖V 0‖ := by
  let S := angularVerticalStrip 0 r
  have hS : IsOpen S := isOpen_lt ((continuous_re.sub continuous_const).abs) continuous_const
  have hpre : S = re ⁻¹' Metric.ball 0 r := by
    ext z
    simp [S, Metric.mem_ball]
  have hconn : IsPreconnected S := by
    rw [hpre]
    exact ((convex_ball (0 : ℝ) r).linear_preimage reCLM.toLinearMap).isPreconnected
  let F (u : ℂ) := inner ℂ (V (-conj u)) (V u)
  have hF : DifferentiableOn ℂ F S := by
    intro u hu
    have hminus : -conj u ∈ S := by
      simpa only [S, mem_angularVerticalStrip, neg_re, conj_re, sub_zero, abs_neg] using hu
    let R : ℂ →L⋆[ℂ] ℂ := -(starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
    have hleft : DifferentiableAt ℂ (fun w => innerSL ℂ (V (-conj w))) u :=
      (hV.differentiableAt (hS.mem_nhds hminus)).comp_semilinear₂ (innerSL ℂ) R
    exact (hleft.clm_apply (hV.differentiableAt (hS.mem_nhds hu))).differentiableWithinAt
  have h0 : (0 : ℂ) ∈ S := by simpa [S] using hr
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    have hm : MapsTo Complex.ofReal {(0 : ℝ)}ᶜ {((0 : ℝ) : ℂ)}ᶜ :=
      fun _ hx he => hx (Complex.ofReal_injective he)
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin hm
  have hall : ∀ᶠ x : ℝ in 𝓝[≠] 0, |x| < r := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
    simpa [Metric.mem_ball] using hx
  have hident := (hF.analyticOnNhd hS).eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => inner ℂ (V 0) (V 0)) analyticOnNhd_const hconn h0
    (ht.frequently ((hall.mono fun x hx => by simpa [F] using hGram x hx).frequently))
  have heq := hident (show (b : ℂ) * I ∈ S by simpa [S, Complex.mul_re] using hr)
  have hnorm := congrArg Complex.re heq
  simp [F, ← Complex.ofReal_pow] at hnorm
  nlinarith [norm_nonneg (V ((b : ℂ)*I)), norm_nonneg (V 0)]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
