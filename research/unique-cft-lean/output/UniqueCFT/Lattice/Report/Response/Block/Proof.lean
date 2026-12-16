module

public import UniqueCFT.Lattice.Report.Response.Block.Unit
public import UniqueCFT.Lattice.Report.Response.Invariant
import UniqueCFT.Lattice.Signed.Proof

/-! Actual critical-lattice block estimate. The signed determinant and
arm bounds are supplied by the lattice theorems. No scale covariance
or limiting field law is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open MeasureTheory Mixing Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {ν : CriticalState} {L : Functional} {M c : ℝ}

theorem Magnetic.critical_tendsto (h : Magnetic ν L M) {S : Finset Site}
    {F : SpinConfiguration → ℝ} (hf : SpinLocal S F) {ι : Type*} {l : Filter ι}
    {z : ι → Site} (hz : Tendsto (fun i => latticeRadius (z i)) l atTop) :
    Tendsto (fun i => ratio ν (z i) F) l (𝓝 (L F)) :=
  h.tendsto (signedDeterminant ν) hf hz

theorem Magnetic.critical_shift (h : Magnetic ν L M) {S : Finset Site}
    {F : SpinConfiguration → ℝ} (hf : SpinLocal S F) (d : Site) :
    L (shiftReading d F) = L F := h.shift (signedDeterminant ν) hf d

namespace Block

theorem parameter (h : Magnetic ν L M) : Nonempty (Parameter ν L) :=
  exists_parameter h (signedDeterminant ν)

/-- One exponent controls every compact target window strictly inside
the unit cell. The gain is independent of the test and the threshold
is independent of the fine mesh and all permitted letter rules. -/
theorem normalized_rate (h : Magnetic ν L M) (p : NormalizationTest) (hc : 0 < c) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ r : ℝ, r < 1/2 → ∀ f : RealTest, tsupport ⇑f ⊆ Metric.closedBall 0 r →
      ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ∀ {A : Type} [Fintype A],
        ∀ (K : Site → Instrument A) (H : A → ℝ), ReportAt ν L s K H c →
          0 < referenceGain ν p L s n K H ∧
          squareError ν p s n K H f (referenceGain ν p L s n K H) ≤ C * (n:ℝ)^(-θ) := by
  obtain ⟨P⟩ := parameter h
  obtain ⟨D,hd,hu⟩ := unit_bound ν p
  obtain ⟨B,hb,hw⟩ := exists_window_bound ν
  refine ⟨P.exponent,P.exponent_pos,?_⟩
  intro r hr f hf
  let C := D / c^2 * P.tableConstant B M f
  have hC : 0 ≤ C := mul_nonneg (by positivity) (P.tableConstant_nonneg hb M f)
  refine ⟨C+1, add_pos_of_nonneg_of_pos hC one_pos, ?_⟩
  filter_upwards [hu,eventually_gt_atTop 0,eventual_margin hr] with n hunit hn hm
  intro s A _ K H hk
  obtain ⟨hp,hq⟩ := hunit s hk.width
  exact ⟨hk.positive hc hp,(P.normalized h hw hb hc hd hp hq hn hm hf hk).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩

end Block
end UniqueCFT.Report.Response
end
