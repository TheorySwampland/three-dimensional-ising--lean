module

public import UniqueCFT.Lattice.Loop.Splice.Probe
public import UniqueCFT.Model.Loop.Splice.Control
public import UniqueCFT.Model.Loop.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The original upper payment itself is a vanishing majorant. The
aperture threshold is chosen for the fixed field law before extracting
any subsequence of the lattice scales. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Filter MeasureTheory Real Entropy Entropy.Sweep Entropy.Sweep.Inner.Saturation
open GNS.Spectrum Selection Selection.Loop.Splice Entropy.Sweep.Splice
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {P : AngularProfile}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}

theorem upper_of_splice (h : FixedArmLimit hμ hR P.α t) (ha : 0 < P.α)
    (d : LoopData P (planeEntropy ν) (log 2)) (hl : Q.localRadii)
    (hu : SpliceControl hμ hR P.α) :
    VanishingMajorant iteratedTail (Q.law t) (Q.upperPrice (planeEntropy ν) t) := by
  have he := planeExteriorDecay ν
  refine ⟨_,⟨.of_forall (price_integrable d he Q t),?_⟩,
    .of_forall fun _ => .of_forall fun _ => le_rfl⟩
  apply tendsto_order.mpr
  refine ⟨fun b hb => .of_forall fun ij =>
    hb.trans_le (integral_nonneg (price_nonneg d he Q t ij)),?_⟩
  intro c hc
  obtain ⟨D,hD,hd⟩ := density_exists hl
  have hw : Tendsto (fun ε : ℝ => factor Q D * ε) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [id_eq,mul_zero] using ht.const_mul (factor Q D)
  obtain ⟨ε,hε,hc'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    (hw.eventually_lt_const hc)).exists
  obtain ⟨k,hk,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hu ε hε)
  change 0 < k at hk
  apply eventually_curry_iff.mpr
  filter_upwards [P.small.eventually (Ioc_mem_nhdsGT threshold_pos),
    P.small.eventually (Ioc_mem_nhdsGT (by positivity : 0 < k/2048))] with i hi hi'
  by_contra hh
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  obtain ⟨ψ,hψ,hr⟩ := (h.subsequence hφ).extract ha
  have hv := (h.subsequence hφ).subsequence hψ
  have hg : ∀ β ∈ Icc (P.scale i/4) (P.scale i),
      Estimate ν (t ∘ φ ∘ ψ) ε (1024*β) := by
    intro β hβ
    have hb : 1024*β ∈ Ioo 0 k :=
      ⟨by linarith only [hi.1,hβ.1],by linarith only [hk,hi'.2,hβ.2]⟩
    exact hs hb _ hv hr
  obtain ⟨n,hn⟩ := (test_bound d hl hD hd hε hi.2 hr hg).exists
  exact hf (ψ n) (hn.trans_lt hc')

end UniqueCFT.FixedArmLimit
end
