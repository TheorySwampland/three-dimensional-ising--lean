module

public import UniqueCFT.Conformal.Pressure.Local
public import UniqueCFT.Entropy.Pulse.LocalUpper
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An upper background controls every lower increment

Subdivide an arbitrary change into equal vertical increments. Every
partial height stays below the same reference background. The size
of the full change and the slopes of its boundary layers need not
satisfy uniform bounds.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra UniqueCFT.Modular.Inclusion MeasureTheory Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : VonNeumannAlgebra H} {w f b : Profile} {C : ℝ} {I : Set ℝ}

theorem bounded_background (hb : ∃ M, ∀ x, |b x| ≤ M) (hf : Direction f) :
    Allowed (-(b+f)) := by
  obtain ⟨M,hm⟩ := hb
  obtain ⟨A,ha⟩ := hf.bounded
  refine Allowed.bounded (k := -(M+A)) (M := M) ?_
  intro x
  have hl : 0 ≤ f x := hf.nonneg x
  change -(M+A) ≤ -(b x + f x) ∧ -(b x + f x) ≤ M
  exact ⟨neg_le_neg (add_le_add ((le_abs_self _).trans (hm x)) (ha x)),
    neg_le.mpr ((abs_le.mp (hm x)).1.trans (le_add_of_nonneg_right hl))⟩

/-- Only the final background plus one increment must stay separated. -/
theorem outward_vertical (K : Kinematics G) (hΩ : ‖G.vacuum‖ = 1) (h : MixedCut G)
    (n : ℕ) (hb : ∃ M, ∀ x, |b x| ≤ M) (hf : Direction f)
    (hd : Direction (b - (w + n • f)))
    (hp : Apart (oppositeCut G.net (b+f)) X) :
    stepCost G.vacuum (oppositeCut G.net) X w (n • f) ≤
      n • stepCost G.vacuum (oppositeCut G.net) X b f := by
  induction n with
  | zero => simp [stepCost, chargeAt_self]
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc] at hd
    have hd' : Direction (b - (w+n • f)) := by
      simpa only [sub_add_cancel, sub_add_eq_sub_sub] using hd.add hf
    have he : w+n • f ≤ b := sub_nonneg.mp hd'.nonneg
    have hj : w ≤ w+n • f := le_add_of_nonneg_right (hf.repeat n).nonneg
    have hk : w+n • f ≤ w+n • f+f := le_add_of_nonneg_right hf.nonneg
    have hx := hp.mono (oppositeCut_mono G.net (add_le_add_left he f)) le_rfl
    have heq : w+n • f + (b-(w+n • f)) = b := by abel
    have hc := outward_mixed K hΩ h (w := w+n • f)
      (by rw [heq]; exact bounded_background hb hf) hf hd' (by rwa [heq])
    rw [heq] at hc
    rw [succ_nsmul, succ_nsmul, stepCost, ← add_assoc]
    exact (chargeAt_subadditive hΩ hx (oppositeCut_mono G.net hj)
      (oppositeCut_mono G.net hk)).trans (add_le_add (ih hd') hc)

/-- A single small-height estimate at one fixed upper background. -/
structure LocalDensity (G : Ground H) (X : VonNeumannAlgebra H) (b : Profile)
    (I : Set ℝ) (C : ℝ) : Prop where
  bounded : ∃ M, ∀ x, |b x| ≤ M
  small : ∃ ρ : ℝ, 0 < ρ ∧ ∀ f, Direction f → HasCompactSupport f →
    (∀ x, f x ≠ 0 → x ∈ I) → (∀ x, f x ≤ ρ) →
    Apart (oppositeCut G.net (b+f)) X ∧
    stepCost G.vacuum (oppositeCut G.net) X b f ≤ ENNReal.ofReal (C * ∫ x, f x)

/-- Errors of bounded height on arbitrarily thin shoulders are covered
by the same density. Only the *higher* end needs the fixed room. -/
theorem LocalDensity.bound (d : LocalDensity G X b I C) (K : Kinematics G)
    (hΩ : ‖G.vacuum‖ = 1) (h : MixedCut G) (hf : Direction f) (hc : HasCompactSupport f)
    (hi : ∀ x, f x ≠ 0 → x ∈ I) (hd : Direction (b-(w+f))) :
    stepCost G.vacuum (oppositeCut G.net) X w f ≤ ENNReal.ofReal (C * ∫ x, f x) := by
  obtain ⟨ρ,hρ,ht⟩ := d.small
  obtain ⟨M,hM⟩ := hf.bounded
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (M/ρ))
  have hn' : 0 < (n:ℝ) := (le_max_left _ _).trans_lt hn
  have hm := (div_lt_iff₀' hρ).mp ((le_max_right _ _).trans_lt hn)
  let g := (n:ℝ)⁻¹ • f
  have hgn : n • g = f := by
    funext x
    change n • ((n:ℝ)⁻¹ * f x) = f x
    rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]
  have hg : Direction g := hf.scale (inv_nonneg.mpr hn'.le)
  have hcg : HasCompactSupport g := hc.smul_left
  have hgi (x : ℝ) (hx : g x ≠ 0) : x ∈ I :=
    hi x fun he => hx (by simp [g,he])
  have hgu (x : ℝ) : g x ≤ ρ := by
    change (n:ℝ)⁻¹ * f x ≤ ρ
    rw [inv_mul_le_iff₀ hn']
    exact (hM x).trans (by rw [mul_comm]; exact hm.le)
  obtain ⟨ha,he⟩ := ht g hg hcg hgi hgu
  have hu := outward_vertical K hΩ h n d.bounded hg (by rwa [hgn]) ha
  rw [hgn] at hu
  refine hu.trans ((nsmul_le_nsmul_right he n).trans_eq ?_)
  rw [nsmul_eq_mul, show (n:ℝ≥0∞) = ENNReal.ofReal (n:ℝ) by simp,
    ← ENNReal.ofReal_mul hn'.le]
  apply congrArg ENNReal.ofReal
  simp only [g, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  field_simp

end UniqueCFT.Entropy.Pressure
end
