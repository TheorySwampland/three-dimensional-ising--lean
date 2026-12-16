module

public import UniqueCFT.Lattice.Reserve.Spin
public import UniqueCFT.Field.Coupling.Dense
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import NonzeroQFT.Magnetization

/-! Lower bounds survive weak convergence for continuous local cylinders. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling.Reserve

open Set MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Mixing
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)
open scoped BoundedContinuousFunction Topology

variable {V : Set (Point 2)} {F H : TemperedField → ℝ}
    {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- The pointwise representatives of bounded continuous local cylinders. -/
def Window (V : Set (Point 2)) (F : TemperedField → ℝ) : Prop :=
  ∃ (ι : Type), Finite ι ∧ ∃ (f : ι → Cylinder.Test V) (G : (ι → ℝ) → ℝ) (C : ℝ),
    Continuous G ∧ (∀ x, |G x| ≤ C) ∧ F = G ∘ Cylinder.read f

theorem Window.abs (h : Window V F) : Window V (fun ω => |F ω|) := by
  obtain ⟨ι, hi, f, G, C, hG, hC, rfl⟩ := h
  exact ⟨ι, hi, f, fun x => |G x|, C, hG.abs, fun x => (abs_abs _).le.trans (hC x), rfl⟩

theorem Window.bounded (h : Window V F) : ∃ g : TemperedField →ᵇ ℝ, F = g := by
  obtain ⟨ι, _, f, G, C, hG, hC, rfl⟩ := h
  have hc : Continuous (Cylinder.read f) := continuous_pi fun i => continuous_eval_const _
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ (hG.comp hc) C
    (fun ω => (Real.norm_eq_abs _).le.trans (hC _)), rfl⟩

theorem Window.spin (h : Window V F) (ν : CriticalState) (p : NormalizationTest)
    {e : ℝ} (he : 0 < e) :
    ∃ S : Finset Site, (∀ i ∈ S, latticePoint e i ∈ V) ∧
      SpinLocal S (F ∘ normalizedMagnetization ν p e) := by
  classical
  obtain ⟨ι, hi, f, G, _, _, _, rfl⟩ := h
  let : Fintype ι := Fintype.ofFinite ι
  choose T hT hr using fun i => exists_spin_local ν p he (f i).property.1
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (f i).property.2 (hT i x hi)
  · intro σ τ heq
    refine congrArg G (funext fun i => hr i σ τ fun x hx => ?_)
    exact heq _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)

theorem tendsto_integral (hμ : IsSubsequentialScalingLimit ν p a μ)
    (g : TemperedField →ᵇ ℝ) :
    Tendsto (fun n => ∫ σ, g (normalizedMagnetization ν p (a n) σ) ∂ν.val.toMeasure)
      atTop (𝓝 (∫ ω, g ω ∂μ.toMeasure)) := by
  have ht := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousAt
    |>.tendsto.comp hμ.2
  refine ht.congr fun n => ?_
  have hc : Continuous (normalizedMagnetization ν p (a n)) :=
    (continuous_const_smul _).comp (continuous_rawMagnetization (hμ.1.1 n))
  exact integral_map hc.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable

/-- The inner radius and comparison factor work for every finite exterior test. -/
theorem exists_window_lower (hμ : IsSubsequentialScalingLimit ν p a μ)
    (z : Point 2) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ F H, Window (Metric.closedBall z r) F →
      Window (Metric.ball z R)ᶜ H →
      Lower μ.toMeasure (fun ω => |F ω|) (fun ω => |H ω|) := by
  obtain ⟨r, hr, hs, he⟩ := exists_physical_lower ν z hR
  refine ⟨r, hr, hs, ?_⟩
  intro F H hF hH
  obtain ⟨f, hf⟩ := hF.abs.bounded
  obtain ⟨g, hg⟩ := hH.abs.bounded
  rw [hf, hg]
  refine le_of_tendsto_of_tendsto ((tendsto_integral hμ f).mul (tendsto_integral hμ g))
    ((tendsto_integral hμ (f * g)).const_mul 2) ?_
  filter_upwards [hμ.1.2.eventually_le_const hr] with n hn
  obtain ⟨S, hS, lf⟩ := hF.abs.spin ν p (hμ.1.1 n)
  obtain ⟨T, hT, lh⟩ := hH.abs.spin ν p (hμ.1.1 n)
  have hl := he (hμ.1.1 n) hn S T (fun x hx => Metric.mem_closedBall.mp (hS x hx))
    (fun x hx => not_lt.mp (fun hh => hT x hx (Metric.mem_ball.mpr hh)))
    _ _ lf lh (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  rw [hf, hg] at hl
  exact hl

end UniqueCFT.Coupling.Reserve

end
