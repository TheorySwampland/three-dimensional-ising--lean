module

public import UniqueCFT.Lattice.Mixing.Double
public import UniqueCFT.Lattice.Mirror.Relative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two separated even readings with a mirror-odd first reading. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack IsingI.BoxHit
open Filter

private lemma average_antisymmetric {V : Type*} [Fintype V] (J : V → V → ℝ)
    (e : (V → Bool) ≃ (V → Bool)) (F : (V → Bool) → ℝ)
    (hm : ∀ σ, DSS.mass J 0 (e σ) = DSS.mass J 0 σ)
    (ho : ∀ σ, F (e σ) = -F σ) : DSS.average J 0 F = 0 := by
  classical
  have hsum := Equiv.sum_comp e (fun σ => DSS.mass J 0 σ * F σ)
  simp only [hm, ho, mul_neg, Finset.sum_neg_distrib] at hsum
  have hz : (∑ σ, DSS.mass J 0 σ * F σ) = 0 := by linarith only [hsum]
  rw [DSS.average, hz, zero_div]

lemma average_mirror_odd_of_splits {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (M : RandomCurrent.FoldedGraph V E) (hm : Mirror.Splits M)
    (F : (V → Bool) → ℝ) (ho : ∀ σ, F (σ ∘ M.flip) = -F σ) :
    DSS.average (coupling M.full) 0 F = 0 :=
  average_antisymmetric (coupling M.full) (Mirror.reflectSpin M) F (Mirror.mass_reflect M hm) ho

lemma average_mirror_odd (N : ℕ) (i : Fin 3) (F : (↥(box N) → Bool) → ℝ)
    (ho : ∀ σ, F (σ ∘ (foldedBox N i).flip) = -F σ) :
    DSS.average (coupling (graph (box N))) 0 F = 0 :=
  average_mirror_odd_of_splits (foldedBox N i) (Mirror.splits_foldedBox N i) F ho

/-- The second even reading contributes an independent density ratio in
addition to the full mirror-odd gain at the first end. -/
theorem exists_double_even_odd_relative (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ (p : Site) (r l R : ℕ), 0 < r → 0 < l →
      b * r ≤ R → b * l ≤ R → 2 * R ≤ latticeRadius p →
      ∀ i : Fin 3, ∀ᶠ N : ℕ in atTop,
      let J := coupling (graph (box N))
      ∀ F H : (↥(box N) → Bool) → ℝ, SpinLocal (inside (box N) 0 r) F →
        SpinLocal (inside (box N) p l) H →
        (∀ σ, F (σ ∘ (foldedBox N i).flip) = -F σ) →
        (∀ σ, F (fun x => !σ x) = F σ) → (∀ σ, H (fun x => !σ x) = H σ) →
        |DSS.average J 0 (fun σ => F σ * H σ)| ≤
          C * ((r : ℝ) / R) * (density ν R / density ν r) * (density ν R / density ν l) *
            DSS.average J 0 (fun σ => |F σ|) * DSS.average J 0 (fun σ => |H σ|) := by
  obtain ⟨a, A, ha, hA, he⟩ := exists_even_relative ν
  obtain ⟨b, B, hb, hB, hm⟩ := Mirror.exists_even_odd_relative ν
  refine ⟨max a b, B * A, ha.trans (le_max_left _ _), mul_pos hB hA, ?_⟩
  intro p r l R hr hl hR hL hsep i
  have hR' := (Nat.mul_le_mul_right r (le_max_right a b)).trans hR
  have hL' := (Nat.mul_le_mul_right l (le_max_left a b)).trans hL
  have hrR := (Nat.le_mul_of_pos_left r (by omega : 0 < b)).trans hR'
  have hlR := (Nat.le_mul_of_pos_left l (by omega : 0 < a)).trans hL'
  have hs : R + R ≤ latticeRadius (p - 0) := by simpa [two_mul] using hsep
  filter_upwards [hm r R hr hR' i] with N hN
  intro J F H lf lh ho ef eh
  have hz := average_mirror_odd N i F ho
  have hpair := covariance_double_of_one (box N) 0 p R R hs F H
    (lf.mono (inside_mono _ _ _ hrR)) (lh.mono (inside_mono _ _ _ hlR))
    (A := B * ((r : ℝ) / R) * (density ν R / density ν r))
    (fun G hg => by
      dsimp only
      rw [hz, zero_mul, sub_zero]
      exact hN F G lf hg ho ef)
    (fun G hg => he (box N) p l R hl hL' H G lh hg eh)
  dsimp only at hpair
  rw [hz, zero_mul, sub_zero] at hpair
  exact hpair.trans_eq (by dsimp only [J]; ring)

end UniqueCFT.Mixing

end
