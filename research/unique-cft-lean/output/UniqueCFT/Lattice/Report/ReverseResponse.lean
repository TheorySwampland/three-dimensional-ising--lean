module

public import UniqueCFT.Lattice.Report.ReverseSource
public import UniqueCFT.Lattice.Report.Speed.Derivative
import Mathlib.Tactic.Ring

/-! The coarse score depends explicitly on the observed symbol at the
origin. Once that symbol is common to two tables, the same reverse
smoothing estimate as for the fine score applies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Filter Radial
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n}
    {t : ℝ} {w : Weight} {C : ℝ} {a : P.menu.A}

namespace Radial.Step

variable (D : Step P n w a) (x : Site → P.menu.A) (u h : Space P.menu.A)

theorem response_boxBound (hc : ∀ z b, FirstOrder (D.logLetter z b) (P.region w) C)
    (hC : 0 ≤ C) (hu : u ∈ P.region w) :
    BoxBound w (2*(C*‖h‖)*w.value^n) (D.response x u h 0) :=
  (D.response_reads x u h 0).boxBound_of_bound w (Response.Block.cell_subset n)
    (mul_nonneg hC (norm_nonneg h)) (D.response_bound x u h hc hu 0)

theorem response_same {y : Site → P.menu.A} (hxy : x 0 = y 0) :
    D.response x u h 0 = D.response y u h 0 := by
  funext z
  rw [response,response,hxy]

theorem response_decay (w : Weight) (hw : w.value^3 * (3/4) < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest}
      {P : Protocol ν p} {a : P.menu.A} (D : Step P n w a),
      ∃ C ≥ (0:ℝ), ∀ {s : ℕ} {W : Allowed P s} {V : Allowed P (s*n)},
        D.Realized W V → ∀ h : Space P.menu.A,
          Projection.Decay (w.value⁻¹^3) (C*‖h‖) (fun x =>
            W.reverse D.positive (D.gain (W.radial w a)) D.slot a
              (D.response x (W.radial w a) h 0) x) := by
  obtain ⟨B,hB,hs⟩ := w.reverse_smoothing hw
  filter_upwards [hs] with n he ν p P a D
  obtain ⟨C,hC,hc⟩ := D.logLetter_bound
  have hp := w.pos
  refine ⟨2*C*w.value^n*B,by positivity,?_⟩
  intro s W V h h'
  let u := W.radial w a
  let f := fun x => D.response x u h' 0
  let K := 2*(C*‖h'‖)*w.value^n
  have hf (x) : BoxBound w K (f x) :=
    D.response_boxBound x u h' hc hC (W.radial_mem w a)
  have hd : 0 ≤ K := (hf (fun _ => a)).nonneg
  have hu : K * B = 2*C*w.value^n*B*‖h'‖ := by unfold K; ring
  have hg (x) := he h.1 a (hf x).normalize
  have hg₀ := hg (fun _ => a)
  rw [← h.2]
  refine ⟨hg₀.pos,hg₀.lt,hu ▸ mul_nonneg hd hB.le,?_,?_⟩
  · intro x
    rw [h.1.reverse_scale a (hf x) x,abs_mul,abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_left ((hg x).bound x) hd).trans_eq hu
  · intro m x y hxy
    have heq := D.response_same x u h' (hxy 0 (zero_box m))
    rw [← heq,h.1.reverse_scale a (hf x) x,h.1.reverse_scale a (hf x) y,
      ← mul_sub,abs_mul,abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_left ((hg x).vary m x y hxy) hd).trans_eq
      (by rw [← mul_assoc,hu])

end Radial.Step
end UniqueCFT.Report
end
