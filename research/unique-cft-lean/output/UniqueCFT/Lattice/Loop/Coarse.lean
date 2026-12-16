module

public import UniqueCFT.Lattice.Loop.Upper
public import UniqueCFT.Selection.Loop.Band
public import UniqueCFT.Selection.PotentialCoarse

/-! One fixed-angle computation on the Ising plane supplies the
cofinal selection bound for all sufficiently fine moving tables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.MovingControl

open MeasureTheory Filter Set Loop UniqueCFT.Geometry QFTModel.Ising3D

variable {P : AngularProfile} {T : ℕ → ℕ} {A r B D : ℝ}
    {i : ℕ} {χ : ℝ × ℝ → ℝ} {V : ℝ → ℝ} {X : Type*}
    {q : ℝ → ℝ → (ℝ × ℝ) → SingleWing X} {a c E F J L N : ℝ}

/-- Both the strength and the scale of the fixed-angle comparison
can depend on the single coarse index i. -/
theorem cofinal_of_fixed_angle (h : MovingControl P T A r) (ν : CriticalState)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (hz : CoarseBudget P i D V (loopWork P.α (labelLaw P.a P.b χ) q))
    (hf : FixedCost a c E F L)
    (hβ : ∀ᵐ β ∂volume.restrict (Icc (P.scale i / 4) (P.scale i)),
      Linked P χ (q β) β ∧ FixedAngle (labelLaw P.a P.b χ) (q β)
        (planeEntropy ν) a c E F J L N P.α) :
    ∀ᶠ k in atTop, CofinalBound (sample (P.table k)) := by
  have := hc.probability hn
  obtain ⟨_, _, hy⟩ := planeStraightPrefix ν
  obtain ⟨c₀, c₁, h₁, hu⟩ :=
    planeLoop_band ν P.kernel hf (hβ.mono fun _ h' => h'.2)
  apply h.cofinal_of_loop (c₀ := c₀) hy hc hn hz
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) Real.pi_pos.le) h₁
  filter_upwards [hu] with t ht
  filter_upwards [ht, hβ] with β h₀ hlink
  rw [← hlink.1.smooth_eq]
  exact h₀

/-- The growth information in P already proves integrability of the
fixed-angle reading. Domination by this reading then proves time
integrability of the normalized work. -/
theorem cofinal_of_physical (h : MovingControl P T A r) (ν : CriticalState)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (hz : CoarseBudget P i D V (loopWork P.α (labelLaw P.a P.b χ) q))
    (hf : FixedCost a c E F L) (hi : P.scale i ≤ Real.pi / 2)
    (hβ : ∀ᵐ β ∂volume.restrict (Icc (P.scale i / 4) (P.scale i)),
      Linked P χ (q β) β ∧ PhysicalAngle (labelLaw P.a P.b χ) (q β)
        (planeEntropy ν) β a (Real.log 2) c E F J L) :
    ∀ᶠ k in atTop, CofinalBound (sample (P.table k)) := by
  have := hc.probability hn
  obtain ⟨K, U, hs⟩ := planeLogEstimate ν
  apply h.cofinal_of_fixed_angle (J := J)
    (N := SingleWing.smallBound (planeEntropy ν) (Real.log 2) U c) ν hc hn hz hf
  filter_upwards [hβ, ae_restrict_mem measurableSet_Icc] with β h' hb
  obtain ⟨ha, hl⟩ := P.admissible i
  have hu : β ∈ Ioc 0 P.η := ⟨by linarith [hb.1], hb.2.trans hl⟩
  have hw := h'.2.weighted_work hs (hb.2.trans hi) P.kernel (h'.1.weighted hu hc hn)
  exact ⟨h'.1, h'.2.fixed hs hf P.kernel hw⟩

/-- It is sufficient to verify the anchor estimate from lattice scale
one onward. The profile itself controls both the earlier time tail and
the absolute integrability requirements. -/
theorem cofinal_of_anchors (h : MovingControl P T A r) (ν : CriticalState)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (hz : CoarseBudget P i D V (loopWork P.α (labelLaw P.a P.b χ) q))
    (hf : FixedCost a c E F L) (hi : P.scale i ≤ Real.pi / 2)
    (hβ : ∀ᵐ β ∂volume.restrict (Icc (P.scale i / 4) (P.scale i)),
      AnchoredProfile P χ (q β) (planeEntropy ν) β a c E F J L) :
    ∀ᶠ k in atTop, CofinalBound (sample (P.table k)) := by
  obtain ⟨K, U, hs⟩ := planeLogEstimate ν
  obtain ⟨_, _, hy⟩ := planeStraightPrefix ν
  apply h.cofinal_of_loop (c₀ := bandConstant P K E J) hy hc hn hz
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) Real.pi_pos.le) (hf.coefficient_nonneg P.α)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  filter_upwards [hβ, ae_restrict_mem measurableSet_Icc] with β h' hb
  obtain ⟨ha, hl⟩ := P.admissible i
  exact h'.upper hc hn hs hf ⟨by linarith [hb.1], hb.2.trans hl⟩ (hb.2.trans hi) ht

end UniqueCFT.Selection.MovingControl
end
