module

public import UniqueCFT.Lattice.Loop.Table
public import UniqueCFT.Selection.PotentialBand
public import UniqueCFT.Selection.PotentialDissipation

/-! One physical angle band on the critical Ising plane suffices to
control the selection tables. No work bound or measurability of the
single-wing samples below the band is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Loop UniqueCFT.Geometry QFTModel.Ising3D
open Entropy Entropy.Sweep

variable {P : AngularProfile} {T : ℕ → ℕ} {A r B D : ℝ} {i : ℕ}
  {χ : ℝ × ℝ → ℝ} {V : ℝ → ℝ} {I : ℝ → ℝ → ℝ → ℝ}
  {q : ℝ → ℝ → (ℝ × ℝ) → SingleWing ℂ} {a c E L : ℝ}

/-- Work of the sampled wing, extended by zero below the observed
angular band. The table and the sampled wing use the same physical angle. -/
def bandSample (ε : ℝ) (q : ℝ → ℝ → (ℝ × ℝ) → SingleWing ℂ) (z : MotionPoint) : ℝ :=
  if 1 / 4 ≤ z.1 then (q (ε * z.1) z.2.2 z.2.1).work else 0

theorem bandSample.nonneg (ε : ℝ) (q : ℝ → ℝ → (ℝ × ℝ) → SingleWing ℂ) (z : MotionPoint) :
    0 ≤ bandSample ε q z := by
  unfold bandSample
  split
  · exact SingleWing.work_nonneg _
  · exact le_rfl

theorem bandSample.read {ε u t α : ℝ} (hu : 1 / 4 ≤ u) :
    loopWork α (labelLaw a c χ) q t (ε * u) =
      testedWing α a c χ (bandSample ε q) u t := by
  simp only [loopWork, testedWing, bandSample, ite_eq_left hu]
  rfl

/-- The measured work in the table estimate can be restricted to the
band where the single-wing input is actually known. -/
theorem MovingControl.cofinal_of_table_band (h : MovingControl P T A r) (ν : CriticalState)
    (hP : P.U = loopProfile (planeEntropy ν) I)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (hz : CoarseBudget P i D V
      (bandWork (P.scale i) (loopWork P.α (labelLaw P.a P.b χ) q)))
    (hw : RadiusWindow P a c E L) (hi : P.scale i ≤ Real.pi / 2)
    (hβ : ∀ᵐ β ∂volume.restrict (Icc (P.scale i / 4) (P.scale i)),
      Loop.Table P χ (q β) (planeEntropy ν) I β a c E L) :
    ∀ᶠ k in atTop, CofinalBound (sample (P.table k)) := by
  obtain ⟨C, d, _, _, hd⟩ := planeDiskExterior ν
  obtain ⟨K, U, hs⟩ := planeLogEstimate ν
  obtain ⟨_, _, hy⟩ := planeStraightPrefix ν
  have hf := hw.fixed hc
  refine h.cofinal_of_band (c₀ := bandConstant P K E (2 * separatorBound (Real.log 2) C d))
    hy hc hn hz (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) Real.pi_pos.le)
    (hf.coefficient_nonneg P.α) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  filter_upwards [hβ, ae_restrict_mem measurableSet_Icc] with β hβ' hb
  have han := hβ'.anchored hP hc hw (planeStripEntropy ν) hd
    (regionEntropy_exteriorMonotone (planeLaw ν))
  obtain ⟨ha, hl⟩ := P.admissible i
  exact han.upper hc hn hs hf ⟨by linarith only [ha, hb.1], hb.2.trans hl⟩
    (hb.2.trans hi) ht

/-- An anchored physical band and its comparison with the full angular
work of the corresponding table. The anchor constants can depend on i. -/
structure AnchoredBand (ν : CriticalState) (P : AngularProfile) (I : ℝ → ℝ → ℝ → ℝ)
    (χ : ℝ × ℝ → ℝ) (Z : MotionPoint → ℝ) (i : ℕ) where
  q : ℝ → ℝ → (ℝ × ℝ) → SingleWing ℂ
  a : ℝ
  c : ℝ
  E : ℝ
  L : ℝ
  window : RadiusWindow P a c E L
  measured : Measurable (bandSample (P.scale i) q)
  controlled : ∀ᵐ z ∂motionLaw P.a P.b, 1 / 4 ≤ z.1 → bandSample (P.scale i) q z ≤ Z z
  table : ∀ᵐ β ∂volume.restrict (Icc (P.scale i / 4) (P.scale i)),
    Loop.Table P χ (q β) (planeEntropy ν) I β a c E L

/-- From the common radius derivative estimates and angular work of the
moving profile, one sufficiently late anchored band gives the required
cofinal comparison. The exceptional sets can depend on the band. -/
theorem MovingControl.cofinal_of_energy_band (h : MovingControl P T A r) (ν : CriticalState)
    {Z : ℕ → MotionPoint → ℝ} {S : ℕ → ℝ → ℝ} {e w : ℕ → ℝ} {X Y k : ℝ}
    (hP : P.U = loopProfile (planeEntropy ν) I) (hρ : P.ρ = powerDensity P.p)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (he : SliceEnergy P T (fun i t => workAverage P.α P.a P.b P.p t (Z i)) S e w X Y)
    (hz : WorkControl P T A r k Z)
    (ht : ∃ᶠ i in atTop, Nonempty (AnchoredBand ν P I χ (Z i) i)) :
    ∀ᶠ n in atTop, CofinalBound (sample (P.table n)) := by
  have hd := he.coarse_of_work hρ
    (hz.exponent.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)) hc hn
    ((hz.nonneg.and hz.finite).mono fun i hi =>
      ⟨hi.1, eventually_atTop.mpr ⟨T i, hi.2⟩⟩)
  have hs : ∀ᶠ i in atTop, P.scale i ≤ Real.pi / 2 :=
    (P.small.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds (half_pos Real.pi_pos))
  obtain ⟨j, ⟨b⟩, hi, hj⟩ := (ht.and_eventually (hs.and hd)).exists
  have hb := hj (bandSample (P.scale j) b.q) (loopWork P.α (labelLaw P.a P.b χ) b.q)
    b.measured (bandSample.nonneg _ _) b.controlled (Eventually.of_forall fun _ =>
      (ae_restrict_mem measurableSet_Icc).mono fun _ hu => bandSample.read hu.1)
  exact h.cofinal_of_table_band ν hP hc hn hb b.window hi b.table

end UniqueCFT.Selection
end
