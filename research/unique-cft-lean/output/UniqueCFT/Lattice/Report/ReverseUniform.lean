module

public import UniqueCFT.Lattice.Report.ReverseLimit
import Mathlib.Tactic.Linarith

/-! The oscillation of the actual reverse kernel on a radially regular
unit ball goes uniformly to zero with increasing block ratio. The prior
is the unconditioned spin marginal with all fine coins integrated. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Filter Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {B ε : ℝ} (w : Weight)

theorem fill_truncated_reads {A : Type} (J : Finset Site) (a : A) (l : ℕ)
    (f : (Site → A) → ℝ) :
    Reads (Finset.univ.filter fun j : ↥J => latticeRadius j.val ≤ l)
      (fun x => f (cut a l (Update.fill J a x))) := by
  intro x y h
  apply cut_reads a l f
  intro i hi
  unfold Update.fill
  split
  · exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_box_iff_latticeRadius_le.mp hi⟩)
  · rfl

namespace Protocol

variable (P)

theorem back_flat (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (i : P.menu.I) (t : ℝ), |t| ≤ B * n →
      ∀ s : ℕ, ∀ (W : Allowed P s) (a : P.menu.A) (O : Finset Site)
        (f : (Site → P.menu.A) → ℝ), BoxUnit w f →
        ∀ x y, |W.back hn t i a O x f - W.back hn t i a O y f| ≤ ε := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr w.pos.le) w.decay
  have hd : 0 < ε/4 := by positivity
  obtain ⟨l,hl⟩ := (hp.eventually_le_const hd).exists
  filter_upwards [P.eventually_flat l hB hd] with n ha hn i t ht s W a O f hf x y
  let T := (P.menu.rule i).update hn t P.menu.mark
  let J := T.inputs O
  let g := f ∘ cut a l
  let c := ((W.array J).law ν.val).mean (fun z => g (Update.fill J a z))
  have hh (z) : |W.back hn t i a O z g - c| ≤ ε/4 :=
    ha hn i t ht s W a J O _ _ z (fun _ hi => (Finset.mem_filter.mp hi).2)
      (fill_truncated_reads J a l f) (fun _ => hf.size _)
  have hu (z) := W.back_gap hn t i a O z (g := g) (hf.truncate a l)
  rw [abs_le]
  constructor <;>
    linarith only [hl,abs_le.mp (hu x),abs_le.mp (hu y),abs_le.mp (hh x),abs_le.mp (hh y)]

theorem reverse_flat (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (t : ℝ), |t| ≤ B * n →
      ∀ s : ℕ, ∀ (W : Allowed P s) (V : Allowed P (s*n)), W.Follows V hn t →
        ∀ (a : P.menu.A) (f : (Site → P.menu.A) → ℝ), BoxUnit w f →
          ∀ x y, |W.reverse hn t V.slot a f x - W.reverse hn t V.slot a f y| ≤ ε := by
  filter_upwards [P.back_flat w hB he] with n hb hn t ht s W V h a f hf x y
  exact le_of_tendsto (((h.reverse_limit a hf x).sub (h.reverse_limit a hf y)).abs)
    (.of_forall fun m => hb hn V.slot t ht s W a (box m) f hf x y)

end Protocol
end UniqueCFT.Report
end
