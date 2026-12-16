module

public import UniqueCFT.Analysis.Rigidity.Chain.TariffFee
public import UniqueCFT.Analysis.Rigidity.Chain.TariffEnd

/-! Convert the logarithmic derivative of the squared residual and
the two-point slope comparison into the required edge decrease. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set
open scoped RealInnerProductSpace

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {f : E → Y} {U : E → E} {β ε M K : ℝ} {x y : E}

theorem fee_cost (hβ : β ∈ Ioo (0:ℝ) 1) (he : 0 < ε) (hM : 0 < M)
    (hK : K ≤ ε*M/16) (hfx : DifferentiableAt ℝ f x) (hfy : DifferentiableAt ℝ f y)
    (h : short (fun z => ‖f z‖) 1 x y)
    (hsx : M ≤ slope (fun z => ‖f z‖) x) (hsy : M ≤ slope (fun z => ‖f z‖) y)
    (hx : slope (fun z => ‖f z‖) x/2*‖f x‖^2 ≤ fderiv ℝ (fun z => ‖f z‖^2) x (U x))
    (hy : slope (fun z => ‖f z‖) y/2*‖f y‖^2 ≤ fderiv ℝ (fun z => ‖f z‖^2) y (U y))
    (hd : -(β/100*min (slope (fun z => ‖f z‖) x) (slope (fun z => ‖f z‖) y))*‖y-x‖^2 ≤
      ⟪y-x,U y-U x⟫) :
    ∃ c, HasDerivAt (fun t : ℝ => fee β ε (fun z => ‖f z‖)
        (x-t • U x) (y-t • U y)) c 0 ∧ c ≤ -(K*(‖f x‖+‖f y‖)*‖y-x‖) := by
  obtain ⟨a,ha,hax⟩ := end_value hfx h.1 hx
  obtain ⟨b,hb,hby⟩ := end_value hfy h.2.1 hy
  obtain ⟨c,hc,ht⟩ := fee_derivative (v := fun z => ‖f z‖) (U := U) (x := x) (y := y)
    hβ he hM h.1 h.2.1 hsx hsy ha hb hax hby hd
  refine ⟨c,hc,ht.trans ?_⟩
  rw [neg_mul,neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK
    (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _))

end UniqueCFT.Rigidity.Chain.Tariff
end
