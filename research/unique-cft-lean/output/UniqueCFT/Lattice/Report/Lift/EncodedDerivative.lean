module

public import UniqueCFT.Lattice.Report.Lift.ReadDerivative
public import UniqueCFT.Lattice.Report.Lift.LevelDerivative

/-! Combine the differentiable rooted readouts and the common
exponential modulus to obtain the derivative in the state norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter QFTModel.Ising3D Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a} {μ : FieldLaw} {Δ : ℝ}
    {good : ℕ → Prop} {K : Kernel P.menu.A}

theorem Sound.encoded_deriv (h : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hK : Fixed P D.slot μ n D.positive Δ K) (hw : w.value^2 * Projection.ratio < 1)
    (L : Direction P D.slot) :
    HasDerivAt (fun z => encoded P μ (perturb K L z) w a) (Projection.instrument hK w a L) 0 := by
  obtain ⟨_,_,_,hμ,_⟩ := hK.realized
  obtain ⟨C,hc,hs⟩ := L.score_bound
  obtain ⟨B,hb⟩ := hs.local_decay hc hμ
  have hr := h.perturb_realized hk hK.lower L
  have hm := hr.mono fun _ hz => (hz.encoded_spec w a).mem
  have hf := ((hk.perturb hK.lower L).and hr).mono fun _ hz => hb hz.1 hz.2
  have hd := deriv_of_read hw hm hf (h.eventually_read_deriv hk hK L)
  rw [perturb_zero,localResponse_fixed hK] at hd
  exact hd

end UniqueCFT.Report.Lift
end
