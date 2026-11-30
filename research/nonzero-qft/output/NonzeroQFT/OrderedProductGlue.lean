module

public import NonzeroQFT.OrderedTubePropagation
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Uniqueness and gluing of the ordered holomorphic product limits in §7.3. -/

@[expose] public section
noncomputable section

namespace NonzeroQFT

open Filter Set
open scoped Topology

/-- Compatible holomorphic branches on open sets define a holomorphic function on their union. -/
theorem exists_holomorphic_glue {κ E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : κ → Set E) (F : κ → E → H) (hopen : ∀ i, IsOpen (U i))
    (hdiff : ∀ i, DifferentiableOn ℂ (F i) (U i))
    (hcompat : ∀ i j, EqOn (F i) (F j) (U i ∩ U j)) :
    ∃ G, DifferentiableOn ℂ G (⋃ i, U i) ∧ ∀ i, EqOn G (F i) (U i) := by
  classical
  let G : E → H := fun x =>
    if hx : x ∈ ⋃ i, U i then F (mem_iUnion.mp hx).choose x else 0
  have hG (i : κ) : EqOn G (F i) (U i) := by
    intro x hx
    have hxU : x ∈ ⋃ i, U i := mem_iUnion.mpr ⟨i, hx⟩
    simp only [G, dite_eq_left hxU]
    exact hcompat _ _ ⟨(mem_iUnion.mp hxU).choose_spec, hx⟩
  exact ⟨G, DifferentiableOn.iUnion_of_isOpen (fun i => (hdiff i).congr (hG i)) hopen, hG⟩

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [CompleteSpace H]

/-- Holomorphic functions on an open convex domain agree everywhere if they agree
on the real part of a ball about a real point. -/
theorem eqOn_of_eq_on_real_cube {U : Set (ι → ℂ)} (hU : IsOpen U) (hconv : Convex ℝ U)
    {c : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (fun i => (c i : ℂ)) r ⊆ U)
    {F G : (ι → ℂ) → H} (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U)
    (heq : ∀ x : ι → ℝ,
      (fun i => (x i : ℂ)) ∈ Metric.ball (fun i => (c i : ℂ)) r →
      F (fun i => (x i : ℂ)) = G (fun i => (x i : ℂ))) : EqOn F G U := by
  let center : ι → ℂ := fun i => (c i : ℂ)
  have hc : center ∈ U := hball (Metric.mem_ball_self hr)
  let D := F - G
  have hD : DifferentiableOn ℂ D U := hF.sub hG
  have hDc : ContinuousAt D center := (hD center hc).continuousWithinAt.continuousAt
    (hU.mem_nhds hc)
  have hbound : ∀ᶠ z in 𝓝 center, ‖D z‖ < ‖D center‖ + 1 :=
    hDc.norm (Iio_mem_nhds (lt_add_one _))
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.mp hbound
  let ρ := min δ r
  have hρ : 0 < ρ := lt_min hδ hr
  have hρr : Metric.ball center ρ ⊆ Metric.ball center r :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hlocal : EqOn F G (Metric.ball center ρ) := by
    intro z hz
    obtain ⟨θ, hθ, hprop⟩ := norm_le_on_compact_of_real_cube_rpow (H := H)
      (Metric.isOpen_ball : IsOpen (Metric.ball center ρ)) (convex_ball _ _)
      (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hz) hρ (by rfl)
    have hzbound : ‖D z‖ ≤ (‖D center‖ + 1) * (0 / (‖D center‖ + 1)) ^ θ :=
      hprop (hD.mono (hρr.trans hball)) le_rfl (by positivity)
        (fun w hw => (hδb w (Metric.ball_subset_ball (min_le_left _ _) hw)).le)
        (fun x hx => by simp [D, heq x (hρr hx)]) z (mem_singleton z)
    have hz0 : ‖D z‖ ≤ 0 := by
      simpa only [zero_div, Real.zero_rpow hθ.ne', mul_zero] using hzbound
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hz0)
  intro z hz
  let line (w : ℂ) : ι → ℂ := w • (z - center) + center
  have hline : Differentiable ℂ line := by
    dsimp only [line]
    fun_prop
  let V := line ⁻¹' U
  have hV : IsOpen V := hU.preimage hline.continuous
  let lineAffine : ℂ →ᵃ[ℝ] (ι → ℂ) :=
    ((LinearMap.toSpanSingleton ℂ (ι → ℂ) (z - center)).restrictScalars ℝ).toAffineMap +
      AffineMap.const ℝ ℂ center
  have hVconv : Convex ℝ V := hconv.affine_preimage lineAffine
  have hV0 : (0 : ℂ) ∈ V := by simpa [V, line] using hc
  have hV1 : (1 : ℂ) ∈ V := by simpa [V, line] using hz
  have hevent : F ∘ line =ᶠ[𝓝 0] G ∘ line := by
    apply Filter.Eventually.mono _ (fun w hw => hlocal hw)
    exact hline.continuous.continuousAt (by simpa [line] using Metric.ball_mem_nhds center hρ)
  have hFline := (hF.comp hline.differentiableOn (fun _ hw => hw : MapsTo line V U)).analyticOnNhd hV
  have hGline := (hG.comp hline.differentiableOn (fun _ hw => hw : MapsTo line V U)).analyticOnNhd hV
  have h1 := hFline.eqOn_of_preconnected_of_eventuallyEq hGline hVconv.isPreconnected hV0 hevent hV1
  simpa [line] using h1

/-- The positive-delay branches with a common real trace glue on the full zero-delay tube. -/
theorem exists_holomorphic_glue_of_real_trace
    (U : ℝ → Set (ι → ℂ)) (F : ℝ → (ι → ℂ) → H) (f : (ι → ℝ) → H)
    (hanti : Antitone U) (hopen : ∀ t > 0, IsOpen (U t))
    (hconvex : ∀ t > 0, Convex ℝ (U t))
    (hball : ∀ t > 0, ∃ (c : ι → ℝ) (r : ℝ), 0 < r ∧
      Metric.ball (fun i => (c i : ℂ)) r ⊆ U t)
    (hcover : U 0 = ⋃ t, ⋃ (_ : 0 < t), U t)
    (hdiff : ∀ t > 0, DifferentiableOn ℂ (F t) (U t))
    (htrace : ∀ t > 0, ∀ x : ι → ℝ, (fun i => (x i : ℂ)) ∈ U t →
      F t (fun i => (x i : ℂ)) = f x) :
    ∃ G, DifferentiableOn ℂ G (U 0) ∧ (∀ t > 0, EqOn G (F t) (U t)) ∧
      ∀ x : ι → ℝ, (fun i => (x i : ℂ)) ∈ U 0 → G (fun i => (x i : ℂ)) = f x := by
  have hcompat (s t : Ioi (0 : ℝ)) : EqOn (F s) (F t) (U s ∩ U t) := by
    let u := max (s : ℝ) (t : ℝ)
    have hu : 0 < u := s.property.trans_le (le_max_left _ _)
    have hus : U u ⊆ U s := hanti (le_max_left _ _)
    have hut : U u ⊆ U t := hanti (le_max_right _ _)
    obtain ⟨c, r, hr, hcr⟩ := hball u hu
    have heq : EqOn (F s) (F t) (U u) :=
      eqOn_of_eq_on_real_cube (hopen u hu) (hconvex u hu) hr hcr
        ((hdiff s s.property).mono hus) ((hdiff t t.property).mono hut)
        (fun x hx => (htrace s s.property x (hus (hcr hx))).trans
          (htrace t t.property x (hut (hcr hx))).symm)
    refine heq.mono ?_
    intro z hz
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · simpa only [u, max_eq_right hst] using hz.2
    · simpa only [u, max_eq_left hts] using hz.1
  have hcover' : U 0 = ⋃ t : Ioi (0 : ℝ), U t := by
    rw [hcover]
    ext z
    simp only [mem_iUnion]
    exact ⟨fun ⟨t, ht, hz⟩ => ⟨⟨t, ht⟩, hz⟩, fun ⟨t, hz⟩ => ⟨t, t.property, hz⟩⟩
  obtain ⟨G, hG, hEq⟩ := exists_holomorphic_glue
    (fun t : Ioi (0 : ℝ) => U t) (fun t => F t)
    (fun t => hopen t t.property) (fun t => hdiff t t.property) hcompat
  refine ⟨G, hcover' ▸ hG, fun t ht => hEq ⟨t, ht⟩, ?_⟩
  intro x hx
  obtain ⟨t, ht⟩ := mem_iUnion.mp (hcover' ▸ hx)
  exact (hEq t ht).trans (htrace t t.property x ht)

end NonzeroQFT
end
