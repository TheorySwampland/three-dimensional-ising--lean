module

public import UniqueCFT.Lattice.Planar.Arm
public import UniqueCFT.Geometry.Pulse.ArmGraph
public import UniqueCFT.Entropy.Pulse.RowFamily
public import UniqueCFT.Entropy.Planar.Development
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Physical interior tests for the two path arms and the
constant-speed arms of a refinement row. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Geometry.Wedge Geometry.Pulse Pulse PulseWord
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H) {S : Geometry.Wedge.System H}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      S.net.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    {T : Translation H} (hT : T.Covariant S.net.alg) (hl : Local S.net.alg)
    {R L K k h τ : ℝ} {b c : ℝ → ℝ}

include hμ hd hT hl

theorem arm_tests (hR : 0 < R) (hL : 0 ≤ L) (hK : 0 ≤ K) (hk : K*R < 1)
    (hc : ∀ t, HasDerivAt c (2*b t) t) (hb : ∀ x y, |b x - b y| ≤ K * |x-y|)
    (hc₀ : c 0 = 0) (hb₀ : b 0 = 0) (right : Bool) :
    Nonempty (CompactTests S.net (arm R L right b c)) := by
  have hbl : LipschitzWith ⟨K,hK⟩ b :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y => by simp only [Real.dist_eq]; exact hb x y
  exact D.compactTests_of_cap (ν := ν) hμ e hd hT hl hR hL
    (continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt)
    hbl.continuous hc₀ hb₀ (fun hL' => exists_slice_cap hR hL' hK hk hc hb hc₀ hb₀ right)

theorem path_tests (s : Speed R h τ k) (right : Bool) (w : Path) :
    Nonempty (CompactTests S.net (pathArm R h τ k right w)) := by
  let q := if right then w else w.reverse
  have he := before k q s.step s.shoulder s.short (mul_pos s.shoulder s.step).le
  exact D.arm_tests (ν := ν) hμ e hd hT hl s.radius (duration_nonneg s.step.le q)
    (abs_nonneg k) ((mul_comm _ _).trans_lt s.subluminal)
    (hasDerivAt_pathDrift h τ k q) (fun x y => pathBend_sub_le k q x y s.step s.shoulder s.short)
    he.2 he.1 right

theorem constant_tests (hR : 0 < R) (hL : 0 ≤ L) (hk : R * |k| < 1) (right : Bool) :
    Nonempty (CompactTests S.net (constantArm R L k right)) := by
  refine D.arm_tests (ν := ν) hμ e hd hT hl (b := fun a => k*a) (c := fun a => k*a^2)
    hR hL (abs_nonneg k) ((mul_comm _ _).trans_lt hk) ?_ ?_ (by simp) (by simp) right
  · intro t
    convert ((hasDerivAt_id' t).pow 2).const_mul k using 1
    simp
    ring
  · intro x y
    rw [← mul_sub, abs_mul]

theorem mean_tests (hR : 0 < R) (hL : 0 ≤ L) (hk : R * |k| < 1)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/2) (right : Bool) :
    Nonempty (CompactTests S.net (constantArm R L (mean τ k) right)) := by
  apply D.constant_tests (ν := ν) hμ e hd hT hl hR hL
  apply lt_of_le_of_lt _ hk
  apply mul_le_mul_of_nonneg_left _ hR.le
  rw [mean, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem row_tests {Ω : H} {C : ℝ → ℝ → ℝ} {z : ℝ} (q : Row S.net Ω C R L z)
    (hR : 0 < R) (hk : ∀ n, R * |q.k n| < 1) : q.Tests :=
  fun n => D.mean_tests (ν := ν) hμ e hd hT hl hR q.positive.le (hk n) (q.lower n) (q.upper n)

end UniqueCFT.Entropy.Planar.Records
end
