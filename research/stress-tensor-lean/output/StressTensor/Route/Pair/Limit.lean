module

public import StressTensor.Joint.Spin
public import StressTensor.Joint.Fusion.Pair

/-! The two distinct magnetic endpoints have separate inner shells. The
bounded representatives permit multiplication in the common L² space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route.Pair

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open Joint
open scoped Topology

theorem mul_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v w x y z : Lp ℝ 2 P} {C B : ℝ}
    (hw : w =ᵐ[P] fun ω => u ω * v ω) (hz : z =ᵐ[P] fun ω => x ω * y ω)
    (hu : ∀ᵐ ω ∂P, |u ω| ≤ C) (hy : ∀ᵐ ω ∂P, |y ω| ≤ B) :
    ‖w - z‖ ≤ C * ‖v - y‖ + B * ‖u - x‖ := by
  have hm : MemLp (fun ω => u ω * y ω) 2 P := by
    refine (Lp.memLp y).of_le_mul (c := C)
      ((Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable y)) ?_
    filter_upwards [hu] with ω h
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  let q := hm.toLp _
  have hq : q =ᵐ[P] (fun ω => u ω * y ω) := hm.coeFn_toLp
  refine (norm_sub_le_norm_sub_add_norm_sub w q z).trans (add_le_add ?_ ?_)
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hu,hw,hq,Lp.coeFn_sub w q,Lp.coeFn_sub v y] with ω h hw' hq' h₁ h₂
    simp only [h₁, h₂, Pi.sub_apply, hw', hq', ← mul_sub, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hy,hq,hz,Lp.coeFn_sub q z,Lp.coeFn_sub u x] with ω h hq' hz' h₁ h₂
    simp only [h₁, h₂, Pi.sub_apply, hz', hq', ← sub_mul, norm_mul, Real.norm_eq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem mul_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v w : ℕ → Lp ℝ 2 P} {x y z : Lp ℝ 2 P} {C B : ℝ}
    (h₁ : Tendsto u atTop (𝓝 x)) (h₂ : Tendsto v atTop (𝓝 y))
    (hw : ∀ j, w j =ᵐ[P] fun ω => u j ω * v j ω) (hz : z =ᵐ[P] fun ω => x ω * y ω)
    (hu : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, |u j ω| ≤ C) (hy : ∀ᵐ ω ∂P, |y ω| ≤ B) :
    Tendsto w atTop (𝓝 z) := by
  have ht := ((tendsto_iff_norm_sub_tendsto_zero.mp h₂).const_mul C).add
    ((tendsto_iff_norm_sub_tendsto_zero.mp h₁).const_mul B)
  rw [mul_zero, mul_zero, add_zero] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hu.mono fun j hj => mul_bound (hw j) hz hj hy) ht)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {z : ℝ → NormalizationFactor} {D : ShellData μ}
    {u v : ℕ → Site} {x e : Point 2} {r : ℝ}

def spinCap (ν : CriticalState) (z : ℝ → NormalizationFactor) (a r : ℝ) (u : Site) :=
  Joint.forecast ν (layer (r/16) a) u (magnetic z a u)

theorem spinCap_local (ν : CriticalState) (z : ℝ → NormalizationFactor) (a r : ℝ) (u : Site) :
    SpinLocal (shell u (layer (r/16) a)) (spinCap ν z a r u) :=
  forecast_local _ _ _ _

def product (w : Realization ν p a μ) (z : ℝ → NormalizationFactor)
    (r : ℝ) (u v : ℕ → Site) (j : ℕ) :=
  Kernel.lift w j (Mirror.reading ν ((spinCap_local ν z (a j) r (u j)).product
    (spinCap_local ν z (a j) r (v j))))

theorem product_ae (w : Realization ν p a μ) (z : ℝ → NormalizationFactor)
    (r : ℝ) (u v : ℕ → Site) (j : ℕ) :
    product w z r u v j =ᵐ[law μ] fun ω =>
      spinCap ν z (a j) r (u j) (w.spin j ω) * spinCap ν z (a j) r (v j) (w.spin j ω) :=
  Kernel.lift_ae w j (Mirror.reading_ae ν ((spinCap_local ν z (a j) r (u j)).product
    (spinCap_local ν z (a j) r (v j))))

theorem capped (w : Realization ν p a μ) (hv : MagneticFamily ν p μ z D.magnetic)
    (hr : 0 < r) (y : Point 2) : Capped (μ := μ) (D.magnetic y (r/16)) :=
  limit_capped w (fun j => magnetic_local z (a j) (roundSite (a j) y))
    (v := D.magnetic y) (fun s hs => (hv y s hs).2 w _ (round_tendsto w y)) (by positivity)

theorem product_limit (w : Realization ν p a μ) (hv : MagneticFamily ν p μ z D.magnetic)
    (hr : 0 < r)
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 (x + r • e)))
    (hk : Tendsto (fun j => latticePoint (a j) (v j)) atTop (𝓝 (x - r • e))) :
    Tendsto (product w z r u v) atTop (𝓝 (bulkMap μ (D.pairVector x e r))) := by
  have hs : 0 < r / 16 := by positivity
  have h₁ := (hv _ _ hs).2 w u hu
  have h₂ := (hv _ _ hs).2 w v hk
  obtain ⟨C,hC⟩ := forecast_cap w (fun j => magnetic_local z (a j) (u j))
    (v := D.magnetic (x + r • e)) (fun s hs' => (hv _ s hs').2 w u hu) hs
  obtain ⟨B,hB⟩ := capped w hv hr (x - r • e)
  have hb := (limit_law μ).quasiMeasurePreserving.ae hB
  have hp := (limit_law μ).quasiMeasurePreserving.ae
    (D.pair_identify x e (capped w hv hr))
  refine mul_tendsto (C := C) (B := B) h₁ h₂ ?_ ?_ ?_ ?_
  · intro j
    filter_upwards [product_ae w z r u v j, pull_ae w j (r/16) (magnetic_local z (a j) (u j)),
      pull_ae w j (r/16) (magnetic_local z (a j) (v j))] with ω hw ha hq
    exact hw.trans (congrArg₂ (· * ·) ha.symm hq.symm)
  · filter_upwards [hp, Lp.coeFn_compMeasurePreserving (D.pairVector x e r) (limit_law μ),
      Lp.coeFn_compMeasurePreserving (D.magnetic (x+r • e) (r/16)) (limit_law μ),
      Lp.coeFn_compMeasurePreserving (D.magnetic (x-r • e) (r/16)) (limit_law μ)]
        with ω hω h₀ hu' hv'
    exact h₀.trans (hω.trans (congrArg₂ (· * ·) hu'.symm hv'.symm))
  · filter_upwards [hC] with j hj
    filter_upwards [pull_ae w j (r/16) (magnetic_local z (a j) (u j))] with ω he
    rw [he]
    exact hj _
  · filter_upwards [hb, Lp.coeFn_compMeasurePreserving (D.magnetic (x-r • e) (r/16))
      (limit_law μ)] with ω hω he
    rw [show bulkMap μ _ ω = _ from he]
    exact hω

end StressTensor.Route.Pair
end
