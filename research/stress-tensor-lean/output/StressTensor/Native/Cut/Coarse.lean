module

public import StressTensor.Native.Cut.Stage
public import StressTensor.Probe.Coarse.Curry

/-! Passage from any sequence of fixed-ratio experiments to the common
coarse limit. The fine mesh and cutoff may be chosen independently for
each relative width. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Cut

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open MeasureTheory StressTensor.Affine
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {ρ : RealTest} {R M : ℝ} {s : ℕ} {A : Tensor}

variable {X : ℝ → ℕ → ℝ → ℝ} {L ω β κ : ℝ}

theorem Stage.fine (d : Stage) (hM : d.δ^(-ω) < d.M) :
    ∀ᶠ n in atTop, (d.R n / d.s n)^ω ≤ d.M := by
  have ht := (d.ratio.inv₀ d.positive.ne').rpow_const (p := ω)
    (Or.inl (inv_ne_zero d.positive.ne'))
  simp only [inv_div,Real.inv_rpow d.positive.le,← Real.rpow_neg d.positive.le] at ht
  exact ht.eventually_le_const hM

theorem coarse {d : ℕ → Stage} {v : ℕ → ℝ}
    (hl : CoarseLimit X ω L) (hω : 0 < ω) (hu : ω < 1)
    (hx : WindowComparison X β κ) (hβ : 0 < β) (hκ : 0 < κ)
    (hδ : Tendsto (fun j => (d j).δ) atTop (𝓝[>] 0))
    (hM : ∀ j, (d j).δ^(-ω) < (d j).M)
    (hv : ∀ j, Tendsto (fun n => X ((d j).R n) ((d j).s n) (d j).M) atTop (𝓝 (v j))) :
    Tendsto v atTop (𝓝 L) := by
  obtain ⟨l,δ,τ,hreg,hτ⟩ := Probe.Coarse.regime hω hu hκ
  have hy := window_limit hreg hx hβ hκ hτ hl
  obtain ⟨C,D,c,_,_,hc,he⟩ := window_to_coarse hreg hx hβ hκ hτ
  have hz := ((Unit.Ratio.small_power hβ).comp hδ).const_mul C
  rw [mul_zero] at hz
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz)
  have hlt : ∀ᶠ j in atTop, (d j).δ < c :=
    hδ.eventually (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc))
  filter_upwards [hlt] with j hj
  have hd := (d j).positive
  have ht := ((d j).ratio.rpow_const (p := β) (Or.inr hβ.le)).const_mul C
  have hp := ((tendsto_rpow_neg_atTop hreg.power).comp (d j).grow).const_mul D
  have hE := ht.add hp
  rw [mul_zero,add_zero] at hE
  refine le_of_tendsto_of_tendsto ((hv j).dist (hy.comp (d j).grow)) hE ?_
  filter_upwards [(d j).grow.eventually (he _ (half_pos hd)), (d j).odd,
    (d j).ratio.eventually_const_le (half_lt_self hd), (d j).ratio.eventually_le_const hj,
    (d j).fine (hM j), (d j).fits] with n hn ho h1 h2 h3 h4
  rw [Real.dist_eq]
  exact hn _ _ ho h1 h2 h3 h4

end StressTensor.Native.Cut
end
