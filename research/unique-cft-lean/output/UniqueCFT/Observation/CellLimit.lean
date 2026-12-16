module

public import UniqueCFT.Observation.CellRadius

/-! Uniformizing the microscopic moment bounds on the actual grid.
Both the signal and the noise spaces are allowed to vary with the
microscopic index. The observation parameters stay fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling.MaskedContrast

open MeasureTheory Filter

variable {N M K : ℕ} {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- Only the linear test restricted to one ball is needed at each radius.
Two consecutive restrictions provide the annular difference by subtraction. -/
structure LimGridMoment (s : Scale) (l : Filter ι) (μ : ∀ i, Measure (Ω i))
    (D : ∀ i, MaskedContrast N M K (Ω i)) (F : ∀ i, Ω i → ℝ)
    (G : ∀ i, Position → ℝ → Ω i → ℝ) (A P : ℝ) : Prop where
  test : ∀ᶠ i in l, MemLp (F i) 2 (μ i)
  boundary : LimL2Bound l μ (fun i => (D i).full (gridMask N M K).boundary)
    (2 * A * s.N ^ 4 * s.L * s.h ^ (1 - s.δ))
  masked : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S,
    LimL2Bound l μ (fun i => (D i).corrected p ((gridMask N M K).region S))
      (A * (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.h) ^ (1 - s.δ)))
  empty : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 →
    ∀ᶠ i in l, G i p 2 = 0
  ball : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 →
    ∀ u : ℝ, s.TestRadius u →
      LimL2Bound l μ (fun i x => F i x - G i p u x) (P * u ^ s.β)

variable {s : Scale} {l : Filter ι} {μ : ∀ i, Measure (Ω i)}
    {D : ∀ i, MaskedContrast N M K (Ω i)} {F : ∀ i, Ω i → ℝ}
    {G : ∀ i, Position → ℝ → Ω i → ℝ} {A P A' P' C J : ℝ}

/-- A fixed strict enlargement of the constants lets us realize every
moment bound simultaneously, with no per-cell additive loss. -/
theorem LimGridMoment.eventually (h : LimGridMoment s l μ D F G A P)
    (hA : A < A') (hP : P * (1 + (2 : ℝ) ^ s.β) < P') :
    ∀ᶠ i in l, (D i).GridMoment s (μ i) (F i) (G i) A' P' C := by
  have hn := s.N_pos
  have hl := s.L_pos
  have hh := s.hh
  have hm := s.M_pos
  have hb := h.boundary.eventually (B := 2 * A' * s.N ^ 4 * s.L * s.h ^ (1 - s.δ))
    (by gcongr)
  have hu : ∀ᶠ i in l, ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S,
      L2Bound (μ i) ((D i).corrected p ((gridMask N M K).region S))
        (A' * (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.h) ^ (1 - s.δ))) := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun hp =>
      eventually_all.mpr fun S => ?_
    have := zero_lt_one.trans_le (layerRadius_one_le (p.val.1 - 1))
    exact (h.masked p hp S).eventually (mul_lt_mul_of_pos_right hA (by positivity))
  have hc : ∀ᶠ i in l, ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 →
      CoreMoment s (μ i) (F i) (G i p) P' C := by
    exact eventually_all.mpr fun p => eventually_all.mpr fun hp =>
      eventually_all.mpr fun hp0 => eventually_coreMoment (G := fun i => G i p)
        hP (h.empty p hp hp0) (h.ball p hp hp0)
  filter_upwards [h.test, hb, hu, hc] with i ht hb' hu' hc'
  exact ⟨ht, hb'.integral_le, fun p hp S => (hu' p hp S).integral_le, hc'⟩

/-- Pointwise eventual mixing is enough. This formulation allows the
separation estimate to have its own microscopic threshold for every
individual annulus. -/
theorem eventually_gridMixing
    (hb : ∀ᶠ i in l, MixingBound (μ i) ((D i).full (gridMask N M K).boundary)
      (fun x => Real.cos (F i x)) (J * s.L ^ (-s.q)))
    (hc : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 →
      ∀ u : ℝ, s.TestRadius u → C * s.ratio ≤ u → u ≤ 1 →
      ∀ᶠ i in l, MixingBound (μ i) ((D i).correctedIncrement p)
        (fun x => Real.cos (G i p u x) - Real.cos (G i p (2 * u) x))
        (J * (s.ratio / u) ^ (s.q + reflectionGain N M p)))
    (ho : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → 0 < p.val.1 →
      ∀ᶠ i in l, MixingBound (μ i) ((D i).correctedIncrement p) (fun x => Real.cos (F i x))
        (J * s.ratio ^ (s.q + reflectionGain N M p) * layerRadius (p.val.1 - 1) ^ (-s.q))) :
    ∀ᶠ i in l, (D i).GridMixing s (μ i) (F i) (G i) J C := by
  refine hb.mp ?_
  have hc' : ∀ᶠ i in l, ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 →
      ∀ u : ℝ, s.TestRadius u → C * s.ratio ≤ u → u ≤ 1 →
      MixingBound (μ i) ((D i).correctedIncrement p)
        (fun x => Real.cos (G i p u x) - Real.cos (G i p (2 * u) x))
        (J * (s.ratio / u) ^ (s.q + reflectionGain N M p)) := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun hp =>
      eventually_all.mpr fun h0 => (eventually_all_finite s.finite_testRadius).mpr
        fun u hu => eventually_all.mpr fun hsep => eventually_all.mpr fun h1 =>
          hc p hp h0 u hu hsep h1
  have ho' : ∀ᶠ i in l, ∀ p : ↥(grid N K), p.val ∉ frozen N M K → 0 < p.val.1 →
      MixingBound (μ i) ((D i).correctedIncrement p) (fun x => Real.cos (F i x))
        (J * s.ratio ^ (s.q + reflectionGain N M p) * layerRadius (p.val.1 - 1) ^ (-s.q)) :=
    eventually_all.mpr fun p => eventually_all.mpr fun hp => eventually_all.mpr (ho p hp)
  filter_upwards [hc', ho'] with i h1 h2 h3
  exact ⟨h3, h1, h2⟩

end UniqueCFT.Observation.Tiling.MaskedContrast
end
