module

public import UniqueCFT.Entropy.Pulse.RowTests
public import UniqueCFT.Entropy.Pulse.Physical

/-! Construction of the physical row using only measurements on its
actual disk, word arms and constant-speed arms. The cofinal shift is
taken after selecting the common physical arm length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Sweep Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R h τ k L z : ℝ}

theorem Speed.cuts_of_tests (s : Speed R h τ k) (hl : Local N.alg)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (hd : Nonempty (CompactTests N (disk R)))
    (ha : ∀ i w, Nonempty (CompactTests N (pathArm R h τ k i w)))
    (hg : Gluing N R h τ k) (u : Frames N Ω h τ k) :
    Cuts Ω (fun p => N.alg (pathArm R h τ k false p)) (N.alg (disk R))
      (fun p => N.alg (pathArm R h τ k true p)) u.op :=
  hg.cuts u hl s.step s.shoulder s.short (hd.some.disk_test hl hc s.radius)
    (fun i w => (ha i w).some.pathArm_test hl hc s.radius s.step s.shoulder s.short
      ((mul_comm _ _).trans_lt s.subluminal))

theorem Speed.realizes_of_tests (s : Speed R h τ k) (hl : Local N.alg)
    (hc : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (hd : Nonempty (CompactTests N (disk R)))
    (ha : ∀ i w, Nonempty (CompactTests N (pathArm R h τ k i w)))
    (hg : Gluing N R h τ k) (u : Frames N Ω h τ k) (v : Vacuum Ω) :
    (spatialGain Ω).cut.Realizes (full N Ω R h τ k) :=
  (s.cuts_of_tests hl hc hd ha hg u).realizes v

/-- Only the terminal contacts need compact support after the shrinking
step has been eliminated. No slope bound enters this construction. -/
theorem row_of_families (hL : 0 < L) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, ∃ τ k, Nonempty (Family N Ω R τ k (-z + e n)) ∧
      ∀ i, Nonempty (CompactTests N (constantArm R L (mean τ k) i))) :
    ∃ q : Row N Ω (netContact Ω (planeNet N) R) R L z, q.Tests := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp hr
  choose τ k hf ht using fun n => hj (n+j) (Nat.le_add_left _ _)
  choose p hp using fun n => (hf n).some.schedule hL
  have hn : Tendsto (fun n : ℕ => n+j) atTop atTop := tendsto_add_atTop_nat j
  let q : Row N Ω (netContact Ω (planeNet N) R) R L z :=
    ⟨hL, τ, k, fun n => (hf n).some.lower.le,
      fun n => (hf n).some.upper.le.trans (by norm_num), fun n => e (n+j),
      he.comp hn, p, hp⟩
  exact ⟨q, ht⟩

end UniqueCFT.Entropy.Pulse
end
