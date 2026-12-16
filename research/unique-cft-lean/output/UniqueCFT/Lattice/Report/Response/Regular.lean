module

public import UniqueCFT.Lattice.Report.Regular
public import UniqueCFT.Lattice.Report.Response.Stability
public import UniqueCFT.Lattice.Report.Response.Channel
import Mathlib.Tactic.Linarith

/-! A strictly interior odd analytic sensor in the calibrated physical cell.
The uniform response persists on adjoining arbitrary auxiliary letters
and perturbing their joint law in the mean first norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open Entropy (Pattern)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {r R a K : ℝ}
    {f : RealTest} {L : Functional}

theorem sensor_regular (hf : IsUnitBumpAt f 0 r) (hr : r < R) (t : ℝ) :
    (sensor f t).Regular R (1/4) :=
  ⟨Unit,inferInstance,fun _ => f,kernel t,
    fun _ => ⟨(window_support hf).1,(window_support hf).2.trans (Metric.closedBall_subset_ball hr)⟩,
    fun b => ⟨⟨_,kernel_lipschitz t b⟩,kernel_analytic t b⟩,
    fun _ _ => bit_mass _ _,fun _ => rfl⟩

theorem exists_regular_bit (ν : CriticalState) (p : NormalizationTest)
    (hr : 0 < r) (hk : 0 < K) :
    ∃ G : Sensor Bool, G.Regular r (1/4) ∧
      (∀ ω b, (G.read (-ω)).mass (!b) = (G.read ω).mass b) ∧
      ∃ c > 0, ∀ᶠ a in 𝓝[>] (0 : ℝ), G.Supported ν p a (Annulus.core r a) ∧
      ∀ R ≥ r, ∀ L, Calibrated ν R a K L →
        c ≤ L (fun σ => (G.read (normalizedMagnetization ν p a σ)).mean score) ∧
        L (fun σ => (G.read (normalizedMagnetization ν p a σ)).mean score) ≤ K := by
  obtain ⟨f,hf,t,_,c,hc,h⟩ := exists_sensor ν p (half_pos hr) hk
  have hl := half_lt_self hr
  refine ⟨sensor f t,sensor_regular hf hl t,sensor_flip f t,c,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin,h] with a ha hu
  exact ⟨hu.1.mono (Annulus.core_mono ha hl.le),
    fun _ hR => hu.2 _ (hl.le.trans hR)⟩

/-- Uniform response for perturbations of a joint sensor on any larger
finite alphabet, with the fine cell still inside the unit radius. -/
theorem Magnetic.regular_bit (h : Magnetic ν L K) (p : NormalizationTest) (hr : 0 < r) :
    ∃ G : Sensor Bool, G.Regular r (1/4) ∧
      (∀ ω b, (G.read (-ω)).mass (!b) = (G.read ω).mass b) ∧
      ∃ c > 0, ∃ δ > 0, ∀ᶠ a in 𝓝[>] (0 : ℝ), G.Supported ν p a (Annulus.core r a) ∧
        ∀ R ≥ r, R ≤ 1 → ∀ {A : Type} [Fintype A],
          ∀ (F : Sensor A) (W : Pattern (Annulus.core R a) → Law (A × Bool)),
          (microscopic ν (Annulus.core R a)).mean (fun x =>
            ((F.together G).rule ν p a (Annulus.core R a) x).distance (W x)) ≤ δ →
          c ≤ gain ν a * L (output W (fun x => score x.2)) ∧
            gain ν a * L (output W (fun x => score x.2)) ≤ K := by
  have hk := h.positive
  obtain ⟨G,hg,hf,c,hc,he⟩ := exists_regular_bit ν p hr hk
  refine ⟨G,hg,hf,c/2,half_pos hc,c/(2*K),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds zero_lt_one),he] with a ha ha' hw
  refine ⟨hw.1,?_⟩
  intro R hr' hR A _ F W he'
  have hm := h.calibrated ha ha' hR
  exact stable_together hm hk (Finset.Subset.refl _)
    (hw.1.mono (Annulus.core_mono ha hr')) (hw.2 R hr' _ hm).1 F W he'

end UniqueCFT.Report.Response
end
