module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Strip
import Mathlib.Tactic.Linarith

/-! The closed alternatives for a point on either wing in the
narrow strip. The inward branch keeps the slope bound even at the
tips of both added regions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Anchor

variable (p : Track) {z : ℂ} {i : Bool}

private theorem lip_continuous {f : ℂ → ℝ} (h : ∀ z w, |f z - f w| ≤ dist z w) :
    Continuous f := by
  have hf : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun z w => by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h z w
  exact hf.continuous

private theorem wing_slope (hz : z ∈ p.plan.support) (ha : |z.re| ≤ 2*p.ρ)
    (hb : |z.im| ≤ 3*p.ρ) : 64*z.im ≤ |z.re| := by
  have ht (h : z ∈ p.pocket) : 64*z.im ≤ |z.re| := by
    have hx : |z.re| ≤ 3*(p.b*p.r) := by linarith only [ha,p.inside,p.size]
    have hy : |z.im| ≤ 2*(p.b*p.r) := by linarith only [hb,p.inside,p.size]
    linarith only [p.pocket_slope h hx hy,le_abs_self z.im]
  rcases hz with (hz|hz)|hz
  · exact ht (Or.inl hz.1)
  · exact ht (Or.inr hz.1)
  rcases hz.1 with hh|hh
  · have he := (pole_below (z := z) (r := p.r) hh).2.2
    linarith only [he,abs_nonneg z.re]
  exact ht hh.1

theorem strip_closure (hz : z ∈ closure (p.plan.wing i)) (hl : |p.axisCut z| < 2*p.ρ) :
    (p.axisCut z = z.re ∧ |z.im| ≤ 3*p.ρ ∧ 64*z.im ≤ |z.re|) ∨
    (p.axisCut z = p.across z ∧ |p.high z-(p.r-p.ρ)| ≤ p.ρ) := by
  let A := {w : ℂ | p.axisCut w = w.re ∧ |w.im| ≤ 3*p.ρ ∧ 64*w.im ≤ |w.re|}
  let B := {w : ℂ | p.axisCut w = p.across w ∧ |p.high w-(p.r-p.ρ)| ≤ p.ρ}
  let C := {w : ℂ | |p.axisCut w| < 2*p.ρ}
  have hx := lip_continuous p.axis_lip
  have ha : IsClosed A := (isClosed_eq hx Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_im.abs continuous_const).inter
      (isClosed_le (Complex.continuous_im.const_mul _) Complex.continuous_re.abs))
  have hb : IsClosed B := (isClosed_eq hx (lip_continuous p.across_lip)).inter
    (isClosed_le ((lip_continuous p.high_lip).sub continuous_const).abs continuous_const)
  have ho : IsOpen C := isOpen_lt hx.abs continuous_const
  apply closure_minimal _ (ha.union hb) (ho.inter_closure ⟨hl,hz⟩)
  rintro w ⟨hw,hu,hj,_⟩
  change |p.axisCut w| < 2*p.ρ at hw
  rcases p.strip hu hj hw.le with ⟨he,hv⟩|⟨he,hv,_⟩
  · rw [he] at hw
    exact Or.inl ⟨he,hv.le,p.wing_slope hu hw.le hv.le⟩
  exact Or.inr ⟨he,hv.le⟩

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
