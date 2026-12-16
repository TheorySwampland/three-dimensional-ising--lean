module

public import UniqueCFT.Entropy.Curve.Conserve
public import UniqueCFT.Entropy.Pulse.Hull
public import UniqueCFT.Entropy.Isolated.Open
import Mathlib.Tactic.Linarith

/-! Passing from bounded truncations to an unbounded observation.
The uniform lattice error implies finiteness of the limiting charge,
even though convergence of the truncation charges is only known in
the extended nonnegative reals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric Filter TopologicalSpace PulseWord.Algebra
open scoped Topology ENNReal

theorem Converges.of_truncation {f : ℕ → ℝ} {F : ℕ → ℕ → ℝ} {a : ℝ≥0∞} {b : ℕ → ℝ≥0∞}
    (hb : Tendsto b atTop (𝓝 a)) (hc : ∀ᶠ j in atTop, Converges (F j) (b j))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, f n - F j n ∈ Icc 0 ε) :
    Converges f a := by
  obtain ⟨k,hk,hk'⟩ := (hc.and (he 1 zero_lt_one)).exists
  have ha : a ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (b k).toReal + 1))
      (le_of_tendsto hb ?_)
    filter_upwards [hc,he 1 zero_lt_one] with j hj hj'
    apply (ENNReal.ofReal_toReal hj.1).symm.trans_le
    apply ENNReal.ofReal_le_ofReal
    apply le_of_tendsto_of_tendsto hj.2 (hk.2.add_const 1)
    filter_upwards [hj',hk'] with n hn hn'
    linarith only [hn.1,hn'.2]
  refine ⟨ha,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨j,hj,he',hx'⟩ := (hc.and ((he 1 zero_lt_one).and
      (((ENNReal.tendsto_toReal ha).comp hb).eventually_const_lt hx))).exists
    filter_upwards [he',hj.2.eventually_const_lt hx'] with n hn hn'
    exact hn'.trans_le (sub_nonneg.mp hn.1)
  intro x hx
  let δ := (x - a.toReal)/3
  have hd : 0 < δ := div_pos (sub_pos.mpr hx) (by norm_num)
  obtain ⟨j,hj,he',hx'⟩ := (hc.and ((he δ hd).and
    (((ENNReal.tendsto_toReal ha).comp hb).eventually_lt_const (lt_add_of_pos_right _ hd)))).exists
  change (b j).toReal < a.toReal + δ at hx'
  filter_upwards [he',hj.2.eventually_lt_const (lt_add_of_pos_right _ hd)] with n hn hn'
  unfold δ at hn hn' hx'
  linarith only [hn.2,hn',hx']

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {P Q : VonNeumannAlgebra H}

theorem tendsto_charge_exterior (hr : Recovery Ω) (hm : PlanarLocal M)
    (hg : Isolated.OpenLimit M) (A : Set ℂ)
    (hpq : P ≤ Q) (hd : Apart Q (M (closure A)ᶜ)) :
    Tendsto (fun j : ℕ => chargeAt Ω P Q (M (ball 0 (j:ℝ) \ closure A))) atTop
      (𝓝 (chargeAt Ω P Q (M (closure A)ᶜ))) := by
  let U (j : ℕ) : Set ℂ := ball 0 (j:ℝ) \ closure A
  have hu : Monotone U :=
    fun _ _ h => sdiff_subset_sdiff_left (ball_subset_ball (Nat.cast_le.mpr h))
  have ho (j) : IsOpen (U j) := isOpen_ball.sdiff isClosed_closure
  have hs (j) : U j ⊆ (closure A)ᶜ := fun _ h => h.2
  have he : ⋃ j, U j = (closure A)ᶜ := by
    refine Subset.antisymm (iUnion_subset hs) ?_
    intro z hz
    obtain ⟨j,hj⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.mpr ⟨j,mem_ball_zero_iff.mpr hj,hz⟩
  have hh : M (closure A)ᶜ ≤ limitHull (fun j => M (U j)) := by
    rw [← he]
    exact hg U hu ho _ fun i => limitHull.eventual
      ((eventually_ge_atTop i).mono fun _ hij => hm.isotone (hu hij))
  exact limitHull.charge hh hr (fun j => hm.isotone (hs j))
    (fun j => hm.matrix _ (ho j) (isBounded_ball.subset sdiff_subset)) hpq hd

end UniqueCFT.Entropy.Sweep.Curve
end
