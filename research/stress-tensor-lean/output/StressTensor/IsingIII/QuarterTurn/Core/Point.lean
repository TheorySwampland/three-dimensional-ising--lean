module

public import StressTensor.IsingIII.QuarterTurn.Core.Graph
public import StressTensor.IsingIII.QuarterTurn.Magnetic
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Box.Image
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Ring

/-! An equality on an open patch of imaginary rotations continues to
both real boost orbits. This supplies the upper edge from just one
pairing identity for each unscaled probe. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn.Core

open Complex Filter UniqueCFT
open UniqueCFT.Modular (motion low low_tendsto standard)
open UniqueCFT.Modular.Borchers (strip interior interior_open interior_le punctured_le)
open UniqueCFT.Modular.Inclusion (base_point top_point strip_unique_top)
open scoped Real Topology InnerProductSpace
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin.Intrinsic
open StressTensor.IsingIII.OPE.Buffered

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable {n : ℕ} {X : Config 2 n}

theorem rotate_zero : rotate 0 = id := by
  funext x i
  fin_cases i <;> simp [rotate]

theorem rotate_after (α : ℝ) : rotate (α + π / 2) = turn ∘ rotate α := by
  funext x i
  fin_cases i <;> simp [rotate, turn, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two] <;> ring

theorem rotate_near (hX : X ∈ kjBox n) :
    ∀ᶠ α in 𝓝 (0 : ℝ), rotate α ∘ X ∈ kjBox n := by
  have hc : Continuous (fun α => rotate α ∘ X) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases j <;> simp [rotate] <;> fun_prop
  exact hc.continuousAt.eventually ((isOpen_kjBox n).eventually_mem (by
    simpa only [rotate_zero, Function.id_comp] using hX))

theorem half_mem {w : ℂ} (hw : w ∈ strip) : w / 2 ∈ band := by
  have him : (w / 2).im = w.im / 2 := by simp
  change 0 ≤ _ ∧ _ ≤ π / 2
  rw [him]
  exact ⟨div_nonneg hw.1 zero_le_two, div_le_div_of_nonneg_right hw.2 zero_le_two⟩

theorem path_inside (hX : X ∈ kjBox n) {w : ℂ} (hw : w ∈ band) :
    Tube.Inside (boosted X w) :=
  Path.inside (kjBox_ordered hX) (kjBox_space hX).1 (kjBox_space hX).2 hw.1 hw.2

variable (h : IsMagneticCFTLimit ν z μ R Δ) {x y : GNS.space R}

/-- The analytic continuation of a magnetic point word along its orbit. -/
def point (X : Config 2 n) (w : ℂ) : GNS.space R :=
  Tube.ket (GNS.Spectrum.Wick.actualPair h.2.1.reconstruction) (boosted X w)

theorem point_vertical (α : ℝ) (ho : Magnetic.Ordered (rotate α ∘ X)) :
    point h X (↑α * I) = Magnetic.vector h (rotate α ∘ X) := by
  rw [point, boosted_vertical, Word.ket_eq h ho]

theorem point_real (hX : X ∈ kjBox n) (t : ℝ) :
    point h X t = GNS.Spectrum.boostUnitary R 0 t (Magnetic.vector h X) := by
  have ho : Magnetic.Ordered X := kjBox_ordered hX
  rw [← Word.ket_eq h ho]
  exact Boost.real _ (Path.wick_inside ho) t (path_inside hX (real_mem_band t))

theorem point_analytic (hX : X ∈ kjBox n) (u : GNS.space R) :
    AnalyticOnNhd ℂ (fun w => ⟪u, point h X w⟫_ℂ) band := by
  let D := boosted X ⁻¹' {Z | Tube.Inside Z}
  have ho : IsOpen D := (Tube.isOpen_inside n).preimage (boosted_entire X).continuous
  have hd : DifferentiableOn ℂ (fun w => ⟪u, point h X w⟫_ℂ) D :=
    (Tube.holomorphic (GNS.Spectrum.Wick.actualPair h.2.1.reconstruction) u).comp
      (boosted_entire X).differentiableOn (fun _ hw => hw)
  exact (hd.analyticOnNhd ho).mono fun _ hw => path_inside hX hw

theorem point_norm (hX : X ∈ kjBox n) {w : ℂ} (hw : w ∈ band) :
    ‖point h X w‖ = ‖point h X (↑w.im * I)‖ := by
  let P := GNS.Spectrum.Wick.actualPair h.2.1.reconstruction
  have hz := path_inside hX (vertical_mem_band hw.1 hw.2)
  have he : (fun i => boost w.re (boosted X (↑w.im * I) i)) = boosted X w := by
    funext i
    rw [boosted, ← Path.boost_add, re_add_im]
    rfl
  have ht := Boost.real P hz w.re (he.symm ▸ path_inside hX hw)
  rw [he] at ht
  exact (congrArg norm ht).trans ((GNS.Spectrum.boostUnitary R 0 w.re).norm_map _)

theorem point_bound (hX : X ∈ kjBox n) : ∃ C : ℝ, ∀ w ∈ band, ‖point h X w‖ ≤ C := by
  have hc : ContinuousOn (point h X) band :=
    (Tube.continuous (GNS.Spectrum.Wick.actualPair h.2.1.reconstruction)).comp
      (boosted_entire X).continuous.continuousOn (fun _ hw => path_inside hX hw)
  have hv : ContinuousOn (fun t : ℝ => point h X (↑t * I)) (Set.Icc 0 (π / 2)) :=
    hc.comp (continuous_ofReal.mul continuous_const).continuousOn
      fun _ ht => vertical_mem_band ht.1 ht.2
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  exact ⟨C, fun w hw => (point_norm h hX hw).trans_le (hC w.im hw)⟩

/-- The top edge at every real boost follows by analytic continuation
from a small segment of rotations around each point of the open box. -/
theorem point_top (hX : X ∈ kjBox n)
    (he : ∀ Z ∈ kjBox n,
      ⟪x, Magnetic.vector h (turn ∘ Z)⟫_ℂ = ⟪y, Magnetic.vector h Z⟫_ℂ) (t : ℝ) :
    ⟪x, point h X (↑t + ↑(π / 2 : ℝ) * I)⟫_ℂ = ⟪y, point h X t⟫_ℂ := by
  let D := Set.range (fun s : ℝ => (s : ℂ))
  let F := fun z : ℂ => ⟪x, point h X (z + ↑(π / 2 : ℝ) * I)⟫_ℂ
  let G := fun z : ℂ => ⟪y, point h X z⟫_ℂ
  have hf : AnalyticOnNhd ℂ F D := by
    rintro _ ⟨s, rfl⟩
    have hz : (s : ℂ) + ↑(π / 2 : ℝ) * I ∈ band := by
      simp only [band, Set.mem_ofPred_eq, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
      exact ⟨(half_pos Real.pi_pos).le, le_rfl⟩
    have hd : Differentiable ℂ (fun z : ℂ => z + ↑(π / 2 : ℝ) * I) := by fun_prop
    exact (point_analytic h hX x _ hz).comp
      (f := fun z : ℂ => z + ↑(π / 2 : ℝ) * I) (hd.analyticAt s)
  have hg : AnalyticOnNhd ℂ G D :=
    (point_analytic h hX y).mono (by rintro _ ⟨s,rfl⟩; exact real_mem_band s)
  have hd : IsPreconnected D := isPreconnected_range continuous_ofReal
  let p := fun s : ℝ => (s : ℂ) * I
  have hp : Continuous p := continuous_ofReal.mul continuous_const
  have h₀ : p 0 ∈ D := ⟨0, by simp [p]⟩
  refine (hf.eqOn_of_preconnected_of_mem_closure hg hd h₀ ?_) (show (t : ℂ) ∈ D from ⟨t,rfl⟩)
  apply mem_closure_of_tendsto ((hp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin, (rotate_near hX).filter_mono nhdsWithin_le_nhds]
    with α (ha : 0 < α) hα
  constructor
  · have ho : Magnetic.Ordered (rotate α ∘ X) := kjBox_ordered hα
    have ho' : Magnetic.Ordered (rotate (α + π / 2) ∘ X) := by
      rw [rotate_after]
      exact kjBox_space hα
    change F (↑α * I) = G (↑α * I)
    dsimp only [F, G]
    rw [← add_mul, ← ofReal_add, point_vertical h _ ho', point_vertical h _ ho, rotate_after]
    exact he _ hα
  · intro heq
    have hi := congrArg Complex.im (show p α = p 0 from heq)
    exact ha.ne' (by simpa only [p, mul_I_im, ofReal_re] using hi)

end StressTensor.IsingIII.QuarterTurn.Core
end
