module

public import UniqueCFT.Lattice.Report.Explore
public import UniqueCFT.Lattice.Report.PinDisagreement
public import UniqueCFT.Lattice.Report.LocalRing
public import UniqueCFT.Lattice.Report.ReachDecay
public import UniqueCFT.Lattice.Report.Seam.Terminal
import Mathlib.Tactic.Linarith

/-! Deterministic disagreement exploration. At a free wall cell the
two posterior laws first compare the revealed cell. The common branch
turns the cell into a hard pin. In the other branch it is added to the
arbitrary exterior. The resulting two spatial budgets close by induction
on the number of unrevealed cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Reach

open MeasureTheory Filter Mixing QFTModel.Ising3D Seam
open Entropy (Pattern cylinder)
open Collar (pin pin_local pin_nonneg givenPins)
open scoped Classical

variable {ν : CriticalState} {a r ε : ℝ} {D k : ℕ}
    {J F C : Finset Site} {K : Site → SpinConfiguration → ℝ}
    {X Y f : SpinConfiguration → ℝ}

/-- The contraction parameter is numerical and independent of the
report alphabet, the cell size and the two exterior histories. -/
def rate : ℝ := 1 / 4096

theorem rate_pos : 0 < rate := by norm_num [rate]

private theorem paid (k : ℕ) {z : Site} (hz : z ∈ F) (hw : z ∈ wall J) :
    budget k J (F.erase z) + rate * (4096 * weight k z) = budget k J F := by
  rw [Reach.resolve k hz hw, rate]
  ring

set_option maxHeartbeats 600000 in
theorem explore (ha : 0 < a) (hd : a * (D : ℝ) = 1)
    (hr : 0 < r) (hr' : r < 1 / 2) (he : 0 ≤ ε)
    (h : ScreensRing ν a r D ε rate)
    (hk : Ready ν a r D k ε J F K)
    (hc : ∀ i ∈ C, i ∉ J.biUnion (cell D))
    (lx : SpinLocal C X) (ly : SpinLocal C Y)
    (hx : ∀ σ, 0 ≤ X σ) (hy : ∀ σ, 0 ≤ Y σ)
    (hx' : 0 < ∫ σ, X σ * factors J K σ ∂ν.val.toMeasure)
    (hy' : 0 < ∫ σ, Y σ * factors J K σ ∂ν.val.toMeasure)
    (lf : SpinLocal ((box k).biUnion (cell D)) f) (hf : ∀ σ, |f σ| ≤ 1) :
    |weightedMean ν (fun σ => X σ * factors J K σ) f -
      weightedMean ν (fun σ => Y σ * factors J K σ) f| ≤ budget k J F := by
  have hD : 0 < D := Nat.pos_of_ne_zero fun hz => by simp [hz] at hd
  induction F using Finset.strongInductionOn generalizing J C K X Y with
  | _ F ih =>
    have hK := factors_local hk.localAt
    have hn := factors_nonneg hk.nonneg
    have hX := lx.product hK
    have hY := ly.product hK
    have hx₀ (σ) := mul_nonneg (hx σ) (hn σ)
    have hy₀ (σ) := mul_nonneg (hy σ) (hn σ)
    by_cases hsafe : box (k+5) ⊆ J
    case neg =>
      have h₁ := weightedMean_abs_le ν hX lf hx₀ hf
      have h₂ := weightedMean_abs_le ν hY lf hy₀ hf
      exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans
        ((by norm_num : (1 : ℝ) + 1 ≤ 2).trans (guard hsafe F)))
    by_cases hfree : ∃ z ∈ wall J, z ∈ F
    case neg =>
      have hw (z : Site) (hz : z ∈ wall J) :=
        hk.fixed z (mem_wall.mp hz).1 (fun h => hfree ⟨z, hz, h⟩)
      have ht := terminal ν hD J C hc K hk.localAt hw lx ly
        (lf.mono (target_deep hsafe D)) hx' hy'
      rw [ht, sub_self, abs_zero]
      exact budget_nonneg k J F
    obtain ⟨z, hw, hz⟩ := hfree
    have hzJ := (mem_wall.mp hw).1
    have hl := hk.localAt z hzJ
    have h₀ := hk.nonneg z hzJ
    have hd' : 0 < 4096 * weight k z := mul_pos (by norm_num) (weight_pos k z)
    refine le_trans (pin_disagreement ν hX hY lf hx₀ hy₀ hf hx' hy' hd'
      (A := cell D z) (α := budget k J (F.erase z)) (η := rate) ?_ ?_ ?_)
      (paid k hz hw).le
    · intro g lg hg
      exact h.local_test (K := K) (z := z) (mem_wall.mp hw).2.1 (hk.ring hsafe hw) hk.localAt hk.nonneg
        hc lx ly hx hy hx' hy' lg hg
    · intro w hp hq
      obtain ⟨hx₁, ex⟩ := fixed_conditional hzJ hl h₀ w hp f
      obtain ⟨hy₁, ey⟩ := fixed_conditional hzJ hl h₀ w hq f
      rw [ex, ey]
      exact ih (F.erase z) (Finset.erase_ssubset hz) (hk.resolve ha hd hr hr' he w)
        hc lx ly hx hy hx₁ hy₁
    · intro w w' hp hq
      obtain ⟨hx₁, ex⟩ := peeled_conditional hzJ hl h₀ w hp f
      obtain ⟨hy₁, ey⟩ := peeled_conditional hzJ hl h₀ w' hq f
      rw [ex, ey]
      exact (ih (F.erase z) (Finset.erase_ssubset hz) (hk.lose z) (outside_erase hc z)
        (lx.product (pin_local w)) (ly.product (pin_local w'))
        (fun σ => mul_nonneg (hx σ) (pin_nonneg w σ))
        (fun σ => mul_nonneg (hy σ) (pin_nonneg w' σ)) hx₁ hy₁).trans
          (drop k J (F.erase z) z)

/-- The target region of any fixed radius may be left completely
unreported. All other cell histories remain arbitrary and common. -/
theorem eventually_forgets (k : ℕ) :
    ∀ᶠ n in atTop, ∀ {ν : CriticalState} {a r ε : ℝ} {D : ℕ}
      {C : Finset Site} {K : Site → SpinConfiguration → ℝ}
      {X Y f : SpinConfiguration → ℝ},
      0 < a → a * (D : ℝ) = 1 → 0 < r → r < 1 / 2 → 0 ≤ ε →
      ScreensRing ν a r D ε rate →
      (∀ z ∈ box n, SpinLocal (cell D z) (K z)) →
      (∀ z ∈ box n, ∀ σ, 0 ≤ K z σ) →
      (∀ z ∈ box n, z ∉ box k → CellFactor ν a r D z (K z) ε) →
      (∀ i ∈ C, i ∉ (box n).biUnion (cell D)) →
      SpinLocal C X → SpinLocal C Y → (∀ σ, 0 ≤ X σ) → (∀ σ, 0 ≤ Y σ) →
      0 < (∫ σ, X σ * factors (box n) K σ ∂ν.val.toMeasure) →
      0 < (∫ σ, Y σ * factors (box n) K σ ∂ν.val.toMeasure) →
      SpinLocal ((box k).biUnion (cell D)) f → (∀ σ, |f σ| ≤ 1) →
      |weightedMean ν (fun σ => X σ * factors (box n) K σ) f -
        weightedMean ν (fun σ => Y σ * factors (box n) K σ) f| ≤
          216 * (2 : ℝ) ^ (k+6) * (3/4 : ℝ)^n := by
  filter_upwards [eventually_geometric k] with n hn ν a r ε D C K X Y f ha hd hr hr' he
    h hl hp hs hc lx ly hx hy hx' hy' lf hf
  exact (explore ha hd hr hr' he h (Ready.initial hl hp hs) hc lx ly hx hy hx' hy' lf hf).trans hn

end UniqueCFT.Report.Reach
end
