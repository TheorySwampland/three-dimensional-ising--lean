module

public import UniqueCFT.Lattice.Transfer.TwoSample
import Mathlib.Tactic.Positivity

/-!
# Two-sided insertion on the infinite critical lattice

At fixed observation scale, first select a common subsequence on the
bounded insertion block. Every pair of distant readings is then tested
against that same limiting representative.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Mixing Record QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical Topology Matrix.Norms.L2Operator

variable {A : Finset Site} {U V : Finset PlaneSite}
    {ν : CriticalState} {S : Site → Prop} {hs : U ⊆ V}
    {B : Matrix (Pattern U) (Pattern U) ℝ} {C K δ ε : ℝ}

theorem TwoSided.mono (h : TwoSided ν hs B A S C ‖B‖ δ) (hc : 0 ≤ C)
    (hk : ‖B‖ ≤ K) (he : δ ≤ ε) : TwoSided ν hs B A S C K ε := by
  obtain ⟨W,lw,bw,h⟩ := h
  refine ⟨W,lw,fun σ => (bw σ).trans (mul_le_mul_of_nonneg_left hk hc),?_⟩
  intro T H ht hh F G lf lg bf bg f g hf hg
  exact (h T H ht hh F G lf lg bf bg f g hf hg).trans
    (add_le_add (mul_le_mul_of_nonneg_right hk (add_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))) he)

theorem critical_two_sided (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ (q : Narrow.Power) {a s D : ℝ}, 0 < a → a ≤ s → 0 < D → 3 * (q.b : ℝ) * s ≤ D →
      ∀ (o : PlaneSite) (R : ℕ), b ≤ R →
      ∀ (U V : Finset PlaneSite) (huv : U ⊆ V),
      (∀ i ∈ U, latticeRadius (planeEmbed i - planeEmbed o) ≤ R) →
      (∀ i ∈ U, ∀ j ∈ U, a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) ≤ 3 * s) →
      (∀ i ∈ U, ∀ j : PlaneSite, j ∉ V →
        D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)) →
      ∀ B : Matrix (Pattern U) (Pattern U) ℝ,
      TwoSided ν huv B (nearCube o R) (upperOutside o R) C ‖B‖
        (2 * (q.C * (3 * s / D) ^ q.α) * ‖B‖) := by
  obtain ⟨b,C,hb,hc,h⟩ := ProxyCut.exists_bound ν
  refine ⟨b,C^2,hb,one_le_pow₀ hc,?_⟩
  intro q a s D ha has hd hsmall o R hR U V huv hu hs ht B
  let P (n : ℕ) (hn : V ⊆ planeBox n) : ProxyCut n U :=
    ⟨huv.trans hn, o, R, hb.trans hR, hu⟩
  let W n := if hn : V ⊆ planeBox n then localInsertion (P n hn) B else 0
  have hv : ∀ᶠ n in atTop, V ⊆ planeBox n :=
    tendsto_planeBox.eventually (eventually_ge_atTop V)
  have lw : ∀ᶠ n in atTop, SpinLocal (nearCube o R) (W n) := by
    filter_upwards [hv] with n hn
    simp only [W, dite_eq_left hn]
    exact localInsertion_local (P n hn) B
  have bw : ∀ᶠ n in atTop, ∀ σ, |W n σ| ≤ C^2 * ‖B‖ := by
    filter_upwards [hv] with n hn
    simp only [W, dite_eq_left hn]
    exact localInsertion_bound (P n hn) B (h _ hR)
  obtain ⟨w, φ, hφ, lw', bw', tw⟩ := local_subsequence lw bw
  refine ⟨w, lw', bw', ?_⟩
  intro T H hT hH F G lf lg _ bg f g bf bg'
  let f' := inputTable huv f
  let g' := inputTable huv g
  have h₁ := two_average_tendsto ν hφ.tendsto_atTop lf lg lw'
    (w := W ∘ φ) (hφ.tendsto_atTop.eventually lw) tw
  have h₂ := (planeAction_pair_tendsto ν Finset.disjoint_sdiff B f' g').comp hφ.tendsto_atTop
  have h₃ := ((freeError_tendsto ν lf (planeTest_local f')).add
    (freeError_tendsto ν lg (planeTest_local g'))).comp hφ.tendsto_atTop
  rw [← planeAction_input ν huv B g, ← planeTest_input huv f, ← planeTest_input huv g]
  refine le_of_tendsto_of_tendsto (h₁.sub h₂).abs ((h₃.const_mul ‖B‖).add_const _) ?_
  filter_upwards [hφ.tendsto_atTop.eventually hv] with n hn
  have he : V \ U ⊆ planeBox (φ n) \ U :=
    Finset.sdiff_subset_sdiff hn (Finset.Subset.refl U)
  have ht' (i) (hi : i ∈ U) (j) (hj : j ∈ (planeBox (φ n) \ U) \ (V \ U)) :
      D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) := by
    apply ht i hi j
    intro hjv
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mpr
      ⟨hjv, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2⟩)
  simp only [Function.comp_apply, W, dite_eq_left hn]
  exact insertion_truncated (P _ hn) B q ha has hd hsmall he hs ht' hT hH lf lg bg f' g'
    (fun _ _ => bf _) (fun _ _ => bg' _)

end UniqueCFT.Transfer
end
