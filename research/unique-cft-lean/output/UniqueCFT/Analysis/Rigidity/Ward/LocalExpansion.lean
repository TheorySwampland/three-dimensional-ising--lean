module

public import UniqueCFT.Analysis.Rigidity.Ward.ShellTrace
import Mathlib.Tactic.Positivity

/-! Local consequences of a uniform short-distance expansion.
Only a bounded remainder is needed on each compact configuration set.
Incoming slots are fixed before estimating the remainder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter Set
open Profile (Config Cutoff)

variable {α X V : Type*} [Fintype α] {W : α → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Z : ∀ i, Position → W i} {a : α}
    {w χ : Position → ℝ} {R r : ℝ} {S : Set X}
    {f : X → Position → V} {T : ∀ i, X → W i →L[ℝ] V}

structure LocalExpansion (S : Set X) (f : X → Position → V)
    (T : ∀ i, X → W i →L[ℝ] V) (Z : ∀ i, Position → W i) : Prop where
  continuous : ∀ i, ContinuousOn (Z i) {z | z ≠ 0}
  local_bound : ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ x ∈ S,
    ContinuousOn (f x) {z | 0 < ‖z‖ ∧ ‖z‖ < ε} ∧
    ∀ z, 0 < ‖z‖ → ‖z‖ < ε → ‖f x z - ∑ i, T i x (Z i z)‖ ≤ C

theorem LocalExpansion.expands (h : LocalExpansion S f T Z) {x : X} (hx : x ∈ S) :
    Expands (f x) (fun i z => T i x (Z i z)) := by
  obtain ⟨ε,C,he,_,hb⟩ := h.local_bound
  exact ⟨ε,C,he,(hb x hx).2⟩

theorem LocalExpansion.small (h : LocalExpansion S f T Z) (hw : ShellTest w)
    (hr : r ∈ Ioo 0 1) :
    Small S r (shell w r f - ∑ i, shell w r (part T Z i)) := by
  obtain ⟨ε,C,he,hC,hb⟩ := h.local_bound
  obtain ⟨D,hD,hd⟩ := hw.estimate (M := 0) (s := Finset.univ) (f := f) (F := part T Z)
    hr he (fun x hx => (hb x hx).1)
    (fun i _ x _ => (T i x).continuous.comp_continuousOn (h.continuous i)) hC
    (fun x hx z hz ht => by simpa only [pow_zero,mul_one,part] using (hb x hx).2 z hz ht)
  refine Small.power ⟨hr.1.le,hr.2⟩ (m := 0+3) (by decide) hD ?_
  simpa only [shell,Pi.sub_apply,Finset.sum_apply] using hd

variable [∀ i, CompleteSpace (W i)] [CompleteSpace V]

theorem LocalExpansion.principal (h : LocalExpansion S f T Z) (c : Channels a Z)
    (hw : ShellTest w) :
    Removable S c.r (shell w c.r f - shell w c.r (part T Z a)) :=
  c.shell_main hw h.continuous (h.small hw c.ratio)

theorem LocalExpansion.odd (h : LocalExpansion S f T Z) (c : Channels a Z)
    (hχ : Cutoff χ R) (hr : RadialTest χ) (Y : Velocity)
    (he : ∀ i, c.r*(c.r^3*c.q i) = 1 → ∀ x ∈ S, ∀ z, part T Z i x (-z) = part T Z i x z) :
    Removable S c.r (fun x n => c.r^n •
      shell (fun z => (Y.b ⬝ᵥ z) * fderiv ℝ χ z (-z)) c.r f x n) := by
  have hw := (ShellTest.normal hχ).multiply
    (show Continuous (fun z : Position => Y.b ⬝ᵥ z) from continuous_const.dotProduct continuous_id')
  refine c.shell_quadratic hw h.continuous (h.small hw c.ratio) ?_
  intro i hi x hx
  ext n
  have hh := radial_odd_cancel Y hχ hr (F := fun z => part T Z i x (c.r^n • z))
    (fun z => by rw [smul_neg,he i hi x hx]) 1
  simp only [one_mul] at hh
  rw [shell,hh,smul_zero]
  rfl

end UniqueCFT.Rigidity.Ward
end
