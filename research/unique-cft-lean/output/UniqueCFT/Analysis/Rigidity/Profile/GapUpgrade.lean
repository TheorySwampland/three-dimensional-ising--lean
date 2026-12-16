module

public import UniqueCFT.Analysis.Rigidity.Profile.PowerDescent
public import UniqueCFT.Analysis.Rigidity.Profile.GapDrift
public import UniqueCFT.Analysis.Rigidity.Profile.GapFurther
public import UniqueCFT.Analysis.Rigidity.Profile.Separation
import Mathlib.Tactic.Linarith

/-! Upgrade arbitrary high-order decay to a linear loss in the
difference order at every separated configuration. The position
exponent is independent of the derivative order and the collision
set is allowed to be unbounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {b : ℕ} {C : V ≃L[ℝ] V} {f : Grid ι → V}
    {δ : Gap ι} {c : ℝ}

theorem gap_mixed (hs : Stable δ c) (hn : ∀ x, 0 ≤ δ.val x) (hb : 2 ≤ b)
    (hd : ∃ P : ℕ, ∀ p, Control δ P p (drift b C f))
    (hf : PolynomialBound f) (hh : SeparatedHigh δ f) :
    ∃ Q : ℕ, ∀ l : List ι, Control δ Q l.length (diff l f) := by
  have hu : ∃ P : ℕ, ∀ p, AtPower (gapWeight δ c) P p (drift b C f) :=
    gap_drift hs hn hb hd hf
  obtain ⟨Q,hQ⟩ := (gap_stencil hs hn hb).upgrade hb hu (hh.weighted hs hn)
  refine ⟨Q,fun l => ?_⟩
  obtain ⟨K,hK,hf⟩ := hQ l
  refine ⟨K,hK,fun z hz => ?_⟩
  rw [le_div_iff₀' (pow_pos (zero_lt_one.trans_le hz) _)]
  have he : δ.val (realPoint z) ≤ gapWeight δ c z := by
    unfold gapWeight
    linarith only [hs.1]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn _) he _) (norm_nonneg _)).trans (hf z)

theorem gap_pure (hs : Stable δ c) (hn : ∀ x, 0 ≤ δ.val x) (hb : 2 ≤ b)
    (hd : ∃ P : ℕ, ∀ p, Control δ P p (drift b C f))
    (hf : PolynomialBound f) (hh : SeparatedHigh δ f) :
    ∃ Q : ℕ, ∀ p i, Control δ Q p (diff (List.replicate p i) f) := by
  obtain ⟨Q,hQ⟩ := gap_mixed hs hn hb hd hf hh
  exact ⟨Q,fun p i => by simpa only [List.length_replicate] using hQ (List.replicate p i)⟩

theorem gap_scheme (hs : Stable δ c) (hn : ∀ x, 0 ≤ δ.val x) (hb : 2 ≤ b)
    (hd : ∃ P : ℕ, ∀ p, Control δ P p (drift b C f))
    (hf : PolynomialBound f) (hh : SeparatedHigh δ f) :
    Scheme b δ C f := ⟨hb,hd,gap_pure hs hn hb hd hf hh⟩

theorem separation_scheme [Nontrivial ι] {F : Grid (ι × Fin 3) → V} (hb : 2 ≤ b)
    (hd : ∃ P : ℕ, ∀ p, Control (separation ι) P p (drift b C F))
    (hf : PolynomialBound F) (hh : SeparatedHigh (separation ι) F) :
    Scheme b (separation ι) C F :=
  gap_scheme (separation_stable ι) (fun _ => le_separation_iff.mpr
    (fun _ _ _ => dist_nonneg)) hb hd hf hh

end UniqueCFT.Rigidity.Profile
end
