module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Bridge.Window
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-! Split the relative displacement into its time and spatial coordinates.
For positive regulator the inserted word stays in the tube for all real
displacements, so every spatial slice against a compact window is integrable. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Bridge

open Filter MeasureTheory OPE.Buffered.Tube
open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open scoped Topology ContDiff

variable {n : ℕ} {Λ : Type*} {z : Position n} {h : Current.Time} {η : Current.Space}
    {B : (Fin 3 → ℂ) → ℂ}

private theorem split_window (hh : HasCompactSupport ⇑h) (hη : HasCompactSupport ⇑η)
    {A : Point 2 → ℂ} (hA : Continuous A) :
    (∀ t : ℝ, Integrable (fun y : Fin 2 → ℝ => (η y : ℂ) * A (Fin.cons t y))) ∧
    Integrable (fun t : ℝ => h t • ∫ y : Fin 2 → ℝ, (η y : ℂ) * A (Fin.cons t y)) ∧
    (∫ w : Point 2, A w * Current.window h η w) =
      ∫ t : ℝ, h t • ∫ y : Fin 2 → ℝ, (η y : ℂ) * A (Fin.cons t y) := by
  let F := fun w : Point 2 => A w * Current.window h η w
  have hi : Integrable F :=
    (hA.mul (Current.window h η).continuous).integrable_of_hasCompactSupport
      (Current.window_compact hh hη).mul_left
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have hm : MeasurePreserving e := (volume_preserving_piFinSuccAbove (n := 2) (fun _ => ℝ) 0).symm
  have hp := hm.integrable_comp_of_integrable hi
  have he : (fun t : ℝ => ∫ y : Fin 2 → ℝ, (F ∘ e) (t,y)) =
      fun t : ℝ => h t • ∫ y : Fin 2 → ℝ, (η y : ℂ) * A (Fin.cons t y) := by
    funext t
    rw [← integral_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    change F ((0 : Fin 3).insertNth t y) = _
    rw [Fin.insertNth_zero']
    simp only [F, Current.window_apply, Fin.cons_zero, Fin.tail_cons, Complex.real_smul]
    ring
  refine ⟨?_, he ▸ hp.integral_prod_left, ?_⟩
  · intro t
    have hc : Continuous (fun y : Fin 2 → ℝ => (Fin.cons t y : Point 2)) :=
      (Fin.consEquivL ℝ (fun _ : Fin 3 => ℝ)).continuous.comp
        (continuous_const.prodMk continuous_id)
    have hs : HasCompactSupport (fun y => (η y : ℂ)) :=
      hη.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    exact ((Complex.continuous_ofReal.comp η.continuous).mul (hA.comp hc)).integrable_of_hasCompactSupport
      hs.mul_right
  · exact (hm.integral_comp' F).symm.trans
      ((integral_prod _ hp).trans (congrArg (fun f : ℝ → ℂ => ∫ t, f t) he))

/-- A single identity supplies integrability in both variables and the
change from a real spacetime integral to the complex time section. -/
theorem window_formula (W : JointDistribution 2 Λ) (l : Fin n → Λ) (a : Λ)
    (i : Fin n) (b : Bool) (hz : z ∈ forwardTube 2 n)
    (hh : HasCompactSupport ⇑h) (hη : HasCompactSupport ⇑η) (hB : Continuous B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let q := fun t : ℝ => (t : ℂ) + (side b : ℂ) * (ε : ℂ) * Complex.I
      let S := fun (t : ℝ) (y : Fin 2 → ℝ) =>
        (η y : ℂ) * B ![q t, (y 0 : ℂ), (y 1 : ℂ)] * kernel W l a i z (q t) y
      (∀ t, Integrable (S t)) ∧ Integrable (fun t => h t • ∫ y, S t y) ∧
      (∫ w : Point 2, point (Separation.branch W l a i b) (insertPoint b i z ε w) *
        (B (offset b ε w) * Current.window h η w)) = ∫ t, h t • ∫ y, S t y := by
  filter_upwards [self_mem_nhdsWithin, eventually_insertPoint b i hz] with ε (hε : 0 < ε) hw
  let K := fun w : Point 2 => point (Separation.branch W l a i b) (insertPoint b i z ε w)
  have hK : Continuous K :=
    (point_differentiableOn _).continuousOn.comp_continuous (continuous_insertPoint b i z ε) hw
  have ho : Continuous (offset b ε) :=
    (smooth_offset b).continuous.comp (continuous_const.prodMk continuous_id)
  have hs := split_window hh hη ((hB.comp ho).mul hK)
  dsimp only [K, Function.comp_apply, Pi.mul_apply] at hs
  simp_rw [offset_cons, ← kernel_insert W l a i z b hε, ← mul_assoc] at hs
  refine ⟨hs.1, hs.2.1, Eq.trans ?_ hs.2.2⟩
  apply integral_congr_ae
  filter_upwards with w
  ring

theorem window_integrable (W : JointDistribution 2 Λ) (l : Fin n → Λ) (a : Λ)
    (i : Fin n) (b : Bool) (hz : z ∈ forwardTube 2 n)
    (hh : HasCompactSupport ⇑h) (hη : HasCompactSupport ⇑η) (hB : ContDiff ℝ ∞ B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∀ t : ℝ, Integrable (fun y : Fin 2 → ℝ =>
        (η y : ℂ) * B ![(t : ℂ) + (side b : ℂ) * (ε : ℂ) * Complex.I, (y 0 : ℂ), (y 1 : ℂ)] *
          kernel W l a i z ((t : ℂ) + (side b : ℂ) * (ε : ℂ) * Complex.I) y)) ∧
      Integrable (fun t : ℝ => h t • ∫ y : Fin 2 → ℝ,
        (η y : ℂ) * B ![(t : ℂ) + (side b : ℂ) * (ε : ℂ) * Complex.I, (y 0 : ℂ), (y 1 : ℂ)] *
          kernel W l a i z ((t : ℂ) + (side b : ℂ) * (ε : ℂ) * Complex.I) y) := by
  filter_upwards [window_formula W l a i b hz hh hη hB.continuous] with ε hε
  exact ⟨hε.1, hε.2.1⟩

#check @window_formula
#print axioms window_formula
#check @window_integrable
#print axioms window_integrable

end StressTensor.IsingIII.WardCharge.Observable.Local.Bridge
end
