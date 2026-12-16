module

public import UniqueCFT.Entropy.Pulse.Translate
public import UniqueCFT.Entropy.Pulse.Spread
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A common finite charge controls every translated perturbation

Divide a change into equal vertical increments. Move these separately
by a grid of horizontal translations and enlarge both the test and the
background. The total is controlled by one increment in the averaged
direction. In particular, neither differentiation of a supremum nor
additivity of a limiting derivative is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra MeasureTheory Filter Set
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {U : Profile → VonNeumannAlgebra H} {X Y : VonNeumannAlgebra H}
    {b B f : Profile} {δ s : ℝ} {m : ℕ}

structure ShiftWindow (Ω : H) (U : Profile → VonNeumannAlgebra H)
    (X Y : VonNeumannAlgebra H) (b B : Profile) (δ : ℝ) : Prop where
  width : 0 < δ
  small : Direction b
  large : Direction B
  subset : X ≤ Y
  test : Approximable Y
  apart : Apart (U (B+B)) Y
  shift : ∀ t ∈ Icc 0 δ, translateProfile b t ≤ B
  move : ∀ t ∈ Icc 0 δ, ∃ u : Motion H, u Ω = Ω ∧ conjugate u X ≤ Y ∧
    ∀ g : Profile, Direction g → conjugate u (U g) = U (translateProfile g t)

namespace ShiftWindow

variable (w : ShiftWindow Ω U X Y b B δ) (c : IncreasingCost Ω U) (v : Vacuum Ω)

private theorem divide (hm : 0 < m) (f : Profile) : m • ((m:ℝ)⁻¹ • f) = f := by
  funext x
  change m • ((m:ℝ)⁻¹ * f x) = f x
  rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

include w in
theorem spread_le (hf : f ≤ b) (hm : 0 < m) : spread f δ m ≤ B := by
  have hv : 0 ≤ (m:ℝ)⁻¹ := by positivity
  unfold spread
  refine (Finset.sum_le_sum (fun j hj => show (m:ℝ)⁻¹ • translateProfile f
    (gridTranslate δ m j) ≤ (m:ℝ)⁻¹ • B from ?_)).trans_eq ?_
  · intro x
    exact mul_le_mul_of_nonneg_left
      ((hf _).trans (w.shift _ (gridTranslate_mem w.width hj) x)) hv
  · rw [Finset.sum_const, Finset.card_range, divide hm]

theorem direction (hf : Direction f) (m : ℕ) : Direction (spread f δ m) :=
  Direction.sum fun _ _ => (hf.translateRight _).scale (by positivity)

include w c v in
private theorem shift_step (hf : Direction f) (hb : f ≤ b) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    stepCost Ω U X b f ≤ stepCost Ω U Y B (translateProfile f t) := by
  obtain ⟨u,hu,hx,hm⟩ := w.move t ht
  have he : translateProfile f t ≤ B := fun x =>
    (hb (x+t)).trans (w.shift t ht x)
  refine le_trans ?_ (c.mixed (w.small.translateRight t) w.large (hf.translateRight t) (w.shift _ ht)
    (w.apart.mono (c.mono (add_le_add_right he B)) le_rfl))
  unfold stepCost
  rw [← chargeAt_fixed u v.unit hu (U b) (U (b+f)) X, hm b w.small, hm _ (w.small.add hf)]
  exact chargeAt_mono _ _ _ hx

include w c v in
theorem average (hf : Direction f) (hb : f ≤ b) (hm : 0 < m) :
    chargeAt Ω (U 0) (U f) X ≤ stepCost Ω U Y B (spread f δ m) := by
  let g := (m:ℝ)⁻¹ • f
  have hg : Direction g := hf.scale (by positivity)
  have hn : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hf' : g ≤ f := (hf.le_scale (inv_le_one_of_one_le₀ hn)).trans_eq (one_smul _ _)
  have hb' : b ≤ B := by
    have e := w.shift 0 ⟨le_rfl,w.width.le⟩
    intro x
    simpa only [translateProfile, add_zero] using e x
  have ha := w.apart.mono (c.mono (add_le_add hb' (hf'.trans (hb.trans hb')))) w.subset
  have hstep := c.vertical v m w.small hg ((divide hm f).le.trans hb) ha
  rw [divide hm] at hstep
  let a := fun j => (m:ℝ)⁻¹ • translateProfile f (gridTranslate δ m j)
  have hd (j : ℕ) : Direction (a j) := (hf.translateRight _).scale (by positivity)
  have hh := c.horizontal v w.large (a := a) (fun j _ => hd j) (w.spread_le hb hm) w.apart w.test
  refine hstep.trans (le_trans ?_ hh)
  rw [show m • stepCost Ω U X b g = ∑ _j ∈ Finset.range m, stepCost Ω U X b g by simp]
  exact Finset.sum_le_sum fun j hj =>
    w.shift_step c v hg (hf'.trans hb) (gridTranslate_mem w.width hj)

end ShiftWindow
end UniqueCFT.Entropy.Pressure
end
