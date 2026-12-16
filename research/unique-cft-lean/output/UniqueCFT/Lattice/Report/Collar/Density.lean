module

public import UniqueCFT.Lattice.Report.Collar.Convergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two-shell criterion for convergence of the entire microscopic
density. The tests have a positive buffer from the unseen spin records.
Only their finitely many probabilities have convergence hypotheses. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open Entropy.Transfer (Draw density DensityLimit)
open UniqueCFT.Transfer (Copies)
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : CriticalState}

/-- A fixed pair of finite alphabets at one target accuracy, with
possibly different implementations at every lattice scale. -/
structure Reading (Z : Copies μ ν) where
  U : Type
  V : Type
  [uf : Fintype U]
  [vf : Fintype V]
  left : ℕ → Instrument U
  right : ℕ → Instrument V
  stable : Stable ν Z left right

attribute [instance] Reading.uf Reading.vf

variable {Z : Copies μ ν} {S T : ℕ → Finset Site}

/-- Mean absolute error of finite averaged tests, before using the
uniform cross-ratio bound. -/
def Approximates (Z : Copies μ ν) (S T : ℕ → Finset Site) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ p : Reading Z, ∀ᶠ n in atTop,
    (p.left n).sites ⊆ S n ∧ (p.right n).sites ⊆ T n ∧
      error ν (p.left n) (p.right n) (S n) (T n) ≤ δ

/-- Strong convergence on the same independent-copy coupling. -/
theorem Approximates.limit (h : Approximates Z S T) {C : ℝ} (hc : 0 < C)
    (hcr : ∀ᶠ n in atTop, CrossRatioBound (pair ν.val (S n) (T n)) C) :
    ∃ K : Lp ℝ 2 μ, DensityLimit (Z.draw ν S T) C K := by
  let D := Z.draw ν S T
  let W := fun n => density (pair ν.val (S n) (T n))
  have hb : ∀ᶠ n in atTop, ∀ z, |Report.kernel ν (S n) (T n) z| ≤ C :=
    hcr.mono fun n hn => kernel_le_of_odds ν hn
  have hh : CauchySeq (fun n => (D n).lift (W n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨p, hp⟩ := h ((ε / 5)^2 / C) (by positivity)
    obtain ⟨v, hv, _⟩ := p.stable.projection_limit S T hb
      (hp.mono fun _ ht => ⟨ht.1, ht.2.1⟩)
    have ht : ∀ᶠ n in atTop, dist ((D n).lift (W n)) v < ε / 2 := by
      filter_upwards [hp, hb, Metric.tendsto_nhds.mp hv (ε / 5) (by positivity)]
        with n hn hbn hdist
      have hsq := (projected_dist_sq ν (p.left n) (p.right n) (D n)).trans
        ((squaredError_le ν (p.left n) (p.right n) hn.1 hn.2.1 hbn).trans
          (mul_le_mul_of_nonneg_left hn.2.2 hc.le))
      rw [mul_div_cancel₀ _ hc.ne'] at hsq
      exact (dist_triangle _ _ v).trans_lt
        ((add_lt_add_of_le_of_lt (le_of_sq_le_sq hsq (by positivity)) hdist).trans (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ht
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← add_halves ε]
    exact (dist_triangle_right _ _ v).trans_lt (add_lt_add (hN m hm) (hN n hn))
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete hh
  exact ⟨K, Draw.limit_of_strong D (fun _ => Entropy.Transfer.pair_nonneg ν.val)
    (fun _ => Entropy.Transfer.sum_pair ν.val _ _) hc.le hcr hK⟩

/-- Inside and outside observations are only tested against the two
records left after a buffer is removed on the observed side. -/
def Buffered (Z : Copies μ ν) (S T : ℕ → Finset Site) (k : ℕ) : Prop :=
  ∀ b N : ℕ, 1 ≤ b → 1 ≤ N → ∀ ε : ℝ, 0 < ε → ∃ p : Reading Z,
    ∀ᶠ n in atTop, ∃ (R r h s t : ℕ) (W : Finset Site),
      b ≤ R ∧ Shell k N R r h s t W ∧ S n = box (r+h) ∧ T n = W \ box s ∧
        (p.left n).sites ⊆ S n ∧ (p.right n).sites ⊆ T n ∧
        (p.left n).spinDefect ν (box r) (T n) +
          (p.right n).spinDefect ν (S n) (W \ box (s+t)) ≤ ε

variable {k : ℕ}

omit [IsProbabilityMeasure μ] in
theorem Buffered.approximates (h : Buffered Z S T k) : Approximates Z S T := by
  intro δ hd
  obtain ⟨b, N, hb, hN, hs⟩ := exists_shell_bound ν k (half_pos hd)
  obtain ⟨p, hp⟩ := h b N hb hN _ (half_pos hd)
  refine ⟨p, ?_⟩
  filter_upwards [hp] with n hn
  obtain ⟨R, r, u, s, t, W, hr, hw, he, hf, ha, hc, hsmall⟩ := hn
  refine ⟨ha, hc, ?_⟩
  rw [he] at ha hsmall ⊢
  rw [hf] at hc hsmall ⊢
  exact (hs R r u s t hr W hw _ _ ha hc).trans (by linarith only [hsmall])

/-- The complete two-end likelihood ratio is recovered, including its
normalization and two-sided almost-sure bounds. -/
theorem Buffered.density_limit (h : Buffered Z S T k) :
    ∃ (C : ℝ) (K : Lp ℝ 2 μ), 1 ≤ C ∧ DensityLimit (Z.draw ν S T) C K := by
  obtain ⟨b, C, hb, hC, hc⟩ := UniqueCFT.Transfer.exists_pair_odds ν (k+1) (by omega)
  obtain ⟨p, hp⟩ := h b 1 hb le_rfl 1 zero_lt_one
  have hcr : ∀ᶠ n in atTop, CrossRatioBound (pair ν.val (S n) (T n)) C := by
    filter_upwards [hp] with n hn
    obtain ⟨R, r, u, s, t, W, hr, hw, he, hf, _⟩ := hn
    rw [he, hf]
    apply hc 0 R hr
    · intro i hi
      have hx := mem_box_iff_latticeRadius_le.mp hi
      have hg := hw.gap
      have hd := hw.bound
      rw [sub_zero, Nat.succ_mul]
      omega
    · have hg := hw.gap
      exact apart_boxes (r := r+u) (s := s) (by omega) (Finset.Subset.refl _)
        (fun _ hx => (Finset.mem_sdiff.mp hx).2)
  obtain ⟨K, hK⟩ := h.approximates.limit (zero_lt_one.trans_le hC) hcr
  exact ⟨C, K, hC, hK⟩

end UniqueCFT.Report.Collar
end
