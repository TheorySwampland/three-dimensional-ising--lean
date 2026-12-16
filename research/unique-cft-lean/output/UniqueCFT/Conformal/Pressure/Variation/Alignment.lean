module

public import UniqueCFT.Conformal.Pressure.Variation.Pair
import Mathlib.Tactic.Linarith

/-! The very same pressure coefficient works for every lower
approximation of one side. A change of the external arms contributes
only a translation in the integral of the error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Pressure
open UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {R h τ k : ℝ}
    {U : Frames G.net G.vacuum h τ k} {V : RailMotion G.net G.vacuum R}
    {c : DiskSeam U R} {s : Speed R h τ k} {l p q r : Path} {u t γ : ℝ}

theorem subinterval (R h τ k : ℝ) (l p : Path) (i : Bool) {a b : ℝ}
    (hI : Icc a b ⊆ Ioo 0 (offset R h τ k p i)) :
    Icc (a - -offset R h τ k l i) (b - -offset R h τ k l i) ⊆
      Ioo (offset R h τ k l i) (offset R h τ k (l++p) i) := by
  intro x hx
  obtain ⟨hl,hr⟩ := hI (show x - offset R h τ k l i ∈ Icc a b from
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
  rw [offset_append]
  exact ⟨sub_pos.mp hl, by linarith only [hr]⟩

theorem align (d : Rejoins c V s) (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (D : RailSchedule G.net G.vacuum R) (v : Vacuum G.vacuum)
    (K : Kinematics G) (C : CutData K.system) (hd : SidePrices K v c V s)
    (j : Index s p q) (i : Bool) (hI : Icc (u-γ) (t+γ) ⊆ Ioo 0 (offset R h τ k p i)) :
    ∃ B, 0 ≤ B ∧ ∀ (m : Index s p q), m ≤ j → m.val (!i) = j.val (!i) →
      ∀ p₀ w₀ : ℝ → ℝ, (∀ x, j.val i x - m.val i x = p₀ x - w₀ x) →
        Nonempty (AlignedPair G (placement d he hw D v) j m u t γ B p₀ w₀) := by
  obtain ⟨B,hB,hb⟩ := hd.on_pair he hw j i _ isCompact_Icc (subinterval R h τ k l p i hI)
  refine ⟨B,hB,fun m hm hfix p₀ w₀ hs => ?_⟩
  have h₁ : w₀ ≤ p₀ := fun x =>
    sub_nonneg.mp ((hs x) ▸ sub_nonneg.mpr (hm i x))
  have h₂ (x : ℝ) := (feeProfile_sub he hw j m i x).trans (hs _)
  exact ⟨AlignedPair.of_below (placement d he hw D v) i (feeFrame K v V i) hm
    (moving_eq d he hw D v hfix) hb
    (feeFrame_cut K v V C (pair he hw j).val i)
    (feeFrame_cut K v V C (pair he hw m).val i)
    (feeProfile_continuous _ _) (feeProfile_continuous _ _)
    (feeProfile_bounded _ _) (feeProfile_bounded _ _) h₂ h₁⟩

end UniqueCFT.Entropy.Pulse.Variation
end
