module

public import UniqueCFT.Model.Report.Projection.CenterLayer
public import UniqueCFT.Model.Report.Projection.CenterObserve
public import UniqueCFT.Model.Report.Projection.SymmetricLayer
public import UniqueCFT.Model.Report.Projection.CenterMotion
public import UniqueCFT.Model.Report.Null.RealMarker
public import UniqueCFT.Model.Report.Null.SymmetricReading

/-! Injectivity of the physical central coordinate modulo instrument
directions. Expand a symmetric fixed vector in symmetric layers, read
each through the same critical field, and retain the neutral term
in the magnetic block limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null Spatial
open _root_.UniqueCFT.Radial (coordinate packetRadius)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    (M : MenuAction Cube.action P.menu) (ho : Odd n)

include h hs hk hf hn ho in
theorem physical_layer (j : ℕ) (F : (Site → P.menu.A) → ℝ)
    (hread : Reads (box j) F) (he : ∀ x, F (P.menu.flip ∘ x) = F x)
    (hg : ∀ g x, F ((Cube.action.relabel M.act g).table x) = F x) :
    (center hμ hcf hL hr w a (bracket w a F)).val.val =
      coordinate hcf.1 3 (packetRadius j) (readField μ hL a (box j) F) := by
  let _ : Nonempty P.menu.A := ⟨a⟩
  obtain ⟨_,hb⟩ := hread.boxBound w
  let f : ↥(localized P.menu.A) := ⟨F,Arc.Path.rapid hb⟩
  exact center_layer hμ hcf hL hr w a (real_projected_unit hμ hcf h hs hk hf hL hr hn)
    (center_translation hμ hcf hL hr a) f hread
    (symmetric_reading hμ hcf h hs hk hf hL hr hn M ho f he hg)

include hs hk hf hn ho in
theorem center_injective (hb : Buffer P D.slot n) (ht : D.Transfer (encoded P μ K w a))
    (hl : D.Layers (encoded P μ K w a)) (v : Space P.menu.A)
    (he : D.evenDerivative (encoded P μ K w a) v = v)
    (hg : ∀ g, (Cube.action.relabel M.act g).Symmetric w v)
    (hz : center hμ hcf hL hr w a v = 0) : observe h w a v = 0 := by
  let u := encoded P μ K w a
  have hchain : Chain D u μ Δ K := ⟨h,hs.scale,hf,hb,ht,fun hu => hs.tower hk hf hu⟩
  obtain ⟨_,_,_,_,hm,_,hy⟩ := hs.successor hk hf
  obtain ⟨V,C,γ,_,hγ,hγ',hrd,hs',hg',hV,hv⟩ := symmetric_layers v hl he M hg
  have h₀ := center_zero_series hμ hcf hL hr w a (V := V)
    (fun j => physical_layer hμ hcf h hs hk hf hL hr hn M ho j (V j) (hrd j) (hs' j) (hg' j))
    hγ hγ' hv hz
  exact center_observe hchain hμ hcf hL hr (hs.encoded_input hk) ho hn
    (hm.observe_power hy (hm.tendsto_radial w a) h hf hs.scale hs.interior ht)
    he V hγ hγ' hrd hs' hV hv h₀

end UniqueCFT.Report.Projection
end
