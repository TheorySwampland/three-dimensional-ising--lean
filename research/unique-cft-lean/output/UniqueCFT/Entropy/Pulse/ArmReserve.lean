module

public import UniqueCFT.Entropy.Pulse.Rim
public import UniqueCFT.Entropy.Pulse.PathArm
public import UniqueCFT.Entropy.Pulse.Shoulder
import Mathlib.Tactic.Ring

/-!
# Every admissible geometric pulse arm is a spatial test

The reserve at the initial rim works for both orientations and does not
depend on the number or order of the pulses. The empty arm is handled by
local generation of the empty region.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H}
    {R L K h τ k : ℝ} {right : Bool} {b c : ℝ → ℝ} {w : Path}

theorem CompactTests.arm_test (v : CompactTests N (arm R L right b c))
    (hl : Local N.alg) (hcy : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (hR : 0 < R) (hL : 0 ≤ L) (hK : 0 ≤ K) (hk : K*R < 1)
    (hc : ∀ t, HasDerivAt c (2 * b t) t) (hb : ∀ x y, |b x - b y| ≤ K * |x-y|)
    (hc₀ : c 0 = 0) (hb₀ : b 0 = 0) :
    (spatialGain Ω).test (N.alg (arm R L right b c)) := by
  rcases hL.eq_or_lt with hL | hL
  · subst L
    have he : arm R 0 right b c = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx, hx', _⟩ := (show x ∈ rawArm R 0 right b c from interior_subset hx)
      exact (lt_irrefl _) (hx.2.1.trans (by simpa only [hb₀, zero_mul, add_zero] using hx'))
    rw [he] at v ⊢
    exact v.empty Ω
  have he : Cyclic (N.alg (arm R L right b c)).commutant Ω :=
    (hcy _ (isOpen_disk _) (disk_nonempty hR)).mono
      (hl _ _ (isOpen_arm _ _ _ _ _) (isOpen_disk _) (fun _ hx _ hy => spacelike_disk hx hy))
  refine v.test_of_rim hl hcy (isOpen_arm _ _ _ _ _) he
    (arm_rim hc hb hc₀ hb₀ hR hK hk hL right) ?_
  intro x hx
  have ho : outside R right x := (show x ∈ rawArm R L right b c from interior_subset hx).1
  exact ho.2.2 0 ⟨neg_nonpos.mpr hR.le, hR.le⟩

theorem CompactTests.pathArm_test
    (v : CompactTests N (pathArm R h τ k right w))
    (hl : Local N.alg) (hcy : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (hR : 0 < R) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1/4) (hk : |k| * R < 1) :
    (spatialGain Ω).test (N.alg (pathArm R h τ k right w)) := by
  let p := if right then w else w.reverse
  have he := before k p hh hτ hτ' (mul_pos hτ hh).le
  exact CompactTests.arm_test (b := pathBend h τ k p) (c := pathDrift h τ k p) v hl hcy hR (duration_nonneg hh.le p) (abs_nonneg k) hk
    (hasDerivAt_pathDrift h τ k p) (fun x y => pathBend_sub_le k p x y hh hτ hτ') he.2 he.1

theorem CompactTests.constantArm_test
    (v : CompactTests N (constantArm R L k right))
    (hl : Local N.alg) (hcy : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (hR : 0 < R) (hL : 0 ≤ L) (hk : |k| * R < 1) :
    (spatialGain Ω).test (N.alg (constantArm R L k right)) := by
  refine CompactTests.arm_test (b := fun a => k*a) (c := fun a => k*a^2) v hl hcy hR hL (abs_nonneg k) hk ?_ ?_ ?_ ?_
  · intro t
    convert ((hasDerivAt_id' t).pow 2).const_mul k using 1
    simp
    ring
  · intro x y
    rw [← mul_sub, abs_mul]
  · simp
  · simp

variable [TopologicalSpace.SeparableSpace H]

theorem LocallyApproximable.arm_test (v : LocallyApproximable N (arm R L right b c))
    (hl : Local N.alg) (hcy : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (hR : 0 < R) (hL : 0 ≤ L) (hK : 0 ≤ K) (hk : K*R < 1)
    (hc : ∀ t, HasDerivAt c (2 * b t) t) (hb : ∀ x y, |b x - b y| ≤ K * |x-y|)
    (hc₀ : c 0 = 0) (hb₀ : b 0 = 0) :
    (spatialGain Ω).test (N.alg (arm R L right b c)) :=
  (v.tests (isOpen_arm _ _ _ _ _)).some.arm_test hl hcy hR hL hK hk hc hb hc₀ hb₀

theorem LocallyApproximable.pathArm_test
    (v : LocallyApproximable N (pathArm R h τ k right w))
    (hl : Local N.alg) (hcy : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (hR : 0 < R) (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1/4) (hk : |k| * R < 1) :
    (spatialGain Ω).test (N.alg (pathArm R h τ k right w)) :=
  (v.tests (isOpen_pathArm _ _ _ _ _ _)).some.pathArm_test hl hcy hR hh hτ hτ' hk

theorem LocallyApproximable.constantArm_test
    (v : LocallyApproximable N (constantArm R L k right))
    (hl : Local N.alg) (hcy : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (hR : 0 < R) (hL : 0 ≤ L) (hk : |k| * R < 1) :
    (spatialGain Ω).test (N.alg (constantArm R L k right)) :=
  (v.tests (isOpen_arm _ _ _ _ _)).some.constantArm_test hl hcy hR hL hk

end UniqueCFT.Entropy.Pulse
end
