module

public import UniqueCFT.Lattice.Report.Lift.SiteUniform
public import UniqueCFT.Lattice.Report.Lift.LogMass
public import UniqueCFT.Lattice.Report.Lift.Moving
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Differentiate each rooted cylinder ratio in a common open
neighborhood, then identify the result at the fixed kernel with the
readout of the physical instrument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter QFTModel.Ising3D Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a} {μ : FieldLaw} {Δ : ℝ}
    {good : ℕ → Prop} {K : Kernel P.menu.A}

theorem Sound.eventually_read_deriv (h : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hK : Fixed P D.slot μ n D.positive Δ K) (L : Direction P D.slot) :
    ∀ᶠ z in 𝓝 (0:ℝ), ∀ x, HasDerivAt
      (fun t => read w x (encoded P μ (perturb K L t) w a))
      (Projection.total a (localResponse μ (perturb K L z) L) x) z := by
  obtain ⟨_,_,_,hμ,_⟩ := hK.realized
  obtain ⟨C,hc,hs⟩ := L.score_bound
  obtain ⟨s,hi,ho,h0⟩ := mem_nhds_iff.mp
    ((hk.perturb hK.lower L).and (hK.lower.small P.menu.pos L))
  have he (z) (hz : z ∈ s) : Eligible P D.slot μ (perturb K L z) := (hi hz).1
  have hr (z) (hz : z ∈ s) : Realized P μ (perturb K L z) := h.realized (he z hz)
  filter_upwards [ho.mem_nhds h0] with z hz x
  refine hasDerivAt_of_tendstoUniformlyOn
    (f := fun j t => cylinderRatio μ (perturb K L t) j a x)
    ho (hs.uniform_total hc hμ he hr x a) ?_
    (fun t ht => ((hr t ht).encoded_spec w a).read_limit x) hz
  refine .of_forall fun j t ht => ?_
  have hp : ∀ᶠ u in 𝓝 t, Permitted K L u :=
    (ho.eventually_mem ht).mono fun _ hu => (hi hu).2
  simp only [cylinderRatio,Function.update_eq_self,surround_box,Finset.sum_sub_distrib]
  exact (log_mass_deriv μ hk.support L (box j) x hp).sub
    (log_mass_deriv μ hk.support L (box j) (Function.update x 0 a) hp)

theorem Sound.read_deriv (h : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hK : Fixed P D.slot μ n D.positive Δ K) (hw : w.value^2 * Projection.ratio < 1)
    (L : Direction P D.slot) (x : Site → P.menu.A) :
    HasDerivAt (fun z => read w x (encoded P μ (perturb K L z) w a))
      (read w x (Projection.instrument hK w a L)) 0 := by
  have hd := (h.eventually_read_deriv hk hK L).self_of_nhds x
  obtain ⟨_,hf⟩ := Projection.response_decay hK (Projection.signed L)
  rw [perturb_zero,localResponse_fixed hK] at hd
  rw [Projection.instrument,hf.read_bracket hw a x]
  exact hd

end UniqueCFT.Report.Lift
end
