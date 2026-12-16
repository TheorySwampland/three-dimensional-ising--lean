module

public import UniqueCFT.Entropy.WordContinuity
import Mathlib.Tactic.Linarith

/-!
# Continuity in the vacuum vector with a fixed finite side

The variational tests give lower semicontinuity. At an exact purification
identity the complementary term is also lower semicontinuous, and the
sum is continuous because the marginal lives in a fixed matrix factor.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology Kosaki Set MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {Ω : H} {v : ℕ → H} {t : ℝ}

theorem Trial.continuous_joint (u : Trial A B) : Continuous u.joint := by
  unfold joint
  exact continuous_finsetSum _ fun i _ => (u.left i).continuous.comp (u.right i).continuous

theorem Trial.continuous_reference (u : Trial A B) : Continuous u.reference := by
  unfold reference
  apply continuous_finsetSum
  intro i _
  exact TensorProduct.continuous_tmul.comp
    ((star (u.left i)).continuous.prodMk (star (u.right i)).continuous)

theorem Trial.continuous_objective (u : Trial A B) (t : ℝ) :
    Continuous (fun v => u.objective v t) :=
  (continuous_const.mul (Complex.continuous_re.comp (continuous_id.inner u.continuous_joint))).sub
    ((continuous_const.mul (u.continuous_joint.norm.pow 2)).add (u.continuous_reference.norm.pow 2))

theorem resolvent_liminf (A B : VonNeumannAlgebra H) (hv : Tendsto v atTop (𝓝 Ω))
    (hn : ∀ n, ‖v n‖ = 1) (ht : 0 < t) :
    resolvent Ω A B t ≤ liminf (fun n => resolvent (v n) A B t) atTop := by
  apply ciSup_le
  intro u
  have hu := ((u.continuous_objective t).tendsto Ω).comp hv
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n => resolvent (v n) A B t) :=
    isBoundedUnder_of_eventually_le (.of_forall fun n => resolvent_upper (hn n) A B ht)
  exact hu.liminf_eq.symm.le.trans (liminf_le_liminf
    (Eventually.of_forall (fun n => u.le_resolvent (hn n) ht))
    hu.isBoundedUnder_ge hb.isCoboundedUnder_ge)

theorem Factor.mutual_lower (ha : Factor A) (hΩ : ‖Ω‖ = 1) (hab : Apart A B)
    (hv : Tendsto v atTop (𝓝 Ω)) (hn : ∀ n, ‖v n‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, mutualInfo Ω A B - ε ≤ mutualInfo (v n) A B := by
  have hs : TestSequence (fun n => resolvent (v n) A B) :=
    ⟨fun n => ha.integrable (hn n) hab, fun n _ ht => resolvent_lower (hn n) A B ht,
      fun n _ ht => resolvent_upper (hn n) A B ht⟩
  exact eventually_integral_ge_of_liminf hs.integrable (ha.integrable hΩ hab) hs.positive
    (hs.inner_integrand (fun _ ht => resolvent_liminf A B hv hn ht)) hε

theorem Factor.mutual_tendsto_of_pure (ha : Factor A) (hΩ : ‖Ω‖ = 1) (hab : Apart A B)
    (hv : Tendsto v atTop (𝓝 Ω)) (hn : ∀ n, ‖v n‖ = 1)
    (he : ∀ w : H, ‖w‖ = 1 → mutualInfo w A B + mutualInfo w A (cap B A) = 2 * factorEntropy w A) :
    Tendsto (fun n => mutualInfo (v n) A B) atTop (𝓝 (mutualInfo Ω A B)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    filter_upwards [ha.mutual_lower hΩ hab hv hn (half_pos (sub_pos.mpr hr))] with n h
    linarith only [h, hr]
  · intro r hr
    have h' := ha.mutual_lower hΩ (cap_apart B A).symm hv hn (half_pos (sub_pos.mpr hr))
    have ht := ((ha.entropy_continuous.tendsto Ω).comp hv).const_mul (2 : ℝ)
    have hc : 2 * factorEntropy Ω A < 2 * factorEntropy Ω A +
        (r - mutualInfo Ω A B) / 2 := lt_add_of_pos_right _ (half_pos (sub_pos.mpr hr))
    filter_upwards [h', ht.eventually_lt_const hc] with n h₁ h₂
    simp only [Function.comp_apply] at h₂
    linarith only [h₁, h₂, he Ω hΩ, he (v n) (hn n)]

end UniqueCFT.Entropy.PulseWord.Algebra
end
