module

public import UniqueCFT.Conformal.Pressure.Budget.Comparison
public import UniqueCFT.Conformal.Pressure.Budget.Moving
public import UniqueCFT.Conformal.Pressure.Budget.Truncate
public import UniqueCFT.Geometry.Pulse.Short.AnnularSection
import Mathlib.Tactic.Linarith

/-! A compact remote comparison suffices on every platform.
The testing side stays outside the same opening during truncation,
including the low portions of the two tails. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra Set
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {a L ρ s x : ℝ} {i : Rails a L}

theorem outside_platform (p : Platform i 128 ρ s x) :
    p.F '' (i.lower ∪ tails a L) ⊆ Short.outside (W ρ) := by
  have hw := W_pos p.room.width
  have hd : W ρ ≤ platformDepth 128 * ρ := by rw [← W_depth]; linarith only [hw]
  intro q hq z hz he
  rw [Short.box_closed hw] at he
  exact mem_shadow.mp hz (p.separate hq (he.1.trans hd) ⟨he.2.1,he.2.2.trans hd⟩)

theorem Comparison.of_remote (D : CutData K.system)
    (hr : ∀ {w : ℝ} {g f : Profile}, Remote w g → Small w f →
      Nonempty (UpperRectangle G.vacuum
        (oppositeCut G.net g) (oppositeCut G.net (g+f))
        (G.net.alg (region g ∩ Short.outside w))
        (oppositeCut G.net 0) (oppositeCut G.net f) (G.net.alg (rest w)))) :
    Comparison G a := by
  intro L ρ s x i p f hf _ hu hv hi
  obtain ⟨hs,g,hg,he⟩ := truncate_platform p
  have hw := W_pos p.room.width
  have hsmall : Small (W ρ) f := ⟨hw,hf.continuous,hf.nonneg,
    fun y => (hv y).trans (by linarith only [hw]),
    fun y hy => (hu y hy).trans (by linarith only [hw])⟩
  have ht := subset_inter (hi.trans (region_anti (le_add_of_nonneg_right hf.nonneg)))
    (outside_platform p)
  exact moving_of_limit D p.h_continuous hs (fun n => (hg n).continuous)
    (fun n => (hg n).toRegular.subquadratic) he hf.continuous hsmall.bounded ht
    (fun n => hr (hg n) hsmall)

end UniqueCFT.Entropy.Pressure.Budget
end
