module

public import UniqueCFT.Lattice.Report.ReverseTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arbitrary signed tests of the remote fine letters have exponentially
small covariance with a local fine test under the reverse conditional
law. The inner test may occupy a whole group of coarse blocks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Response.Block
open Instrument (region)
open scoped Classical

theorem Law.covariance_of_tilt {A : Type} [Fintype A] (q : Law A)
    {f g : A → ℝ} {δ : ℝ} (hf : ∀ z, |f z| ≤ 1)
    (h : |q.mean (fun z => (f z + 2) * g z) / q.mean (fun z => f z + 2) -
      q.mean g| ≤ δ) : |q.covariance f g| ≤ 3 * δ := by
  let F := fun z => f z + 2
  have hp : 0 < q.mean F :=
    q.mean_pos fun z => by unfold F; linarith only [abs_le.mp (hf z)]
  have hu : q.mean F ≤ 3 :=
    q.mean_le fun z => by unfold F; linarith only [abs_le.mp (hf z)]
  have he : q.covariance f g =
      q.mean F * (q.mean (fun z => F z * g z) / q.mean F - q.mean g) := by
    rw [mul_sub, mul_div_cancel₀ _ hp.ne']
    unfold F
    simp only [covariance, add_mul, mean_add, mean_const, mean_const_mul]
    ring
  rw [he, abs_mul, abs_of_pos hp]
  exact mul_le_mul hu h (abs_nonneg _) (by norm_num)

namespace Allowed.Follows

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n m k : ℕ} {W : Allowed P s} {V : Allowed P (s*n)}
    {hn : 0 < n} {t : ℝ} {O J S : Finset Site}
    {f : (↥J → P.menu.A) → ℝ} {g : (Site → P.menu.A) → ℝ}

theorem region_covariance (h : W.Follows V hn t) (a : P.menu.A) (x y : Site → P.menu.A)
    (anchor : ↥J → P.menu.A)
    (ho : ((P.menu.rule V.slot).update hn t P.menu.mark).inputs O ⊆ J)
    (hj : box (n*(m+2)) ⊆ J) (hk : k ≤ m) (hbox : box m ⊆ O)
    (hf : Reads (remote J n m) f) (bf : ∀ z, |f z| ≤ 1)
    (hc : ∀ i ∈ S, owner n i ∈ box k) (hg : Reads S g) (bg : ∀ z, |g z| ≤ 1) :
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    let q := (region W.conditional J y anchor).observed (T.compile J a).law O x
    |q.covariance f (fun z => g (Update.fill J a z))| ≤
      3 * Reach.budget (k+1) (box m) (box m) := by
  intro T q
  apply q.covariance_of_tilt bf
  exact h.region_tilt a x y anchor ho hj hk hbox
    (f := fun z => f z + 2) (fun z u he => congrArg (· + 2) (remote_far hn hf z u he))
    (fun z => by linarith only [abs_le.mp (bf z)]) hc hg bg

end Allowed.Follows
end UniqueCFT.Report
end
