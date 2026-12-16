module

public import UniqueCFT.Lattice.Observation.Hit
public import UniqueCFT.Lattice.Mixing.Test
public import UniqueCFT.Analysis.OddsExtreme
import Mathlib.Tactic.Ring

/-!
A finite cross-ratio bound between a terminal region and the observation
region bounds the log likelihood ratio pointwise, even for arbitrarily
large Gaussian data. Normalizing the two pinned rows costs nothing.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

open Mixing Observation

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {h : V → ℝ}
  {x : V} {S T : Finset V} {C : ℝ}

theorem pinned_test_crossRatio (hx : x ∈ S) (hb : CrossRatioBound (blockWeight J h S T) C)
    {A : Type*} (F : A → (V → Bool) → ℝ) (hl : ∀ a, SpinLocal T (F a))
    (hn : ∀ a σ, 0 ≤ F a σ) :
    CrossRatioBound (fun b a => ∑ σ, pinnedLaw J h x b σ * F a σ) C := by
  let K (b : Bool) (u : ↥S → Bool) : ℝ := if u ⟨x, hx⟩ = b then 1 else 0
  let L (a : A) (v : ↥T → Bool) := F a (extendSpin T v)
  have hk (b u) : 0 ≤ K b u := by unfold K; split <;> norm_num
  have hd := (hb.mapRight L (fun a _ => hn a _)).mapLeft K hk
  have he (b : Bool) (a : A) :
      (∑ u, K b u * ∑ v, L a v * blockWeight J h S T u v) =
        ∑ σ, pinMass J h x b σ * F a σ := by
    calc
      _ = ∑ u, ∑ v, blockWeight J h S T u v * (K b u * L a v) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        convert blockWeight_test J h S T (fun u v => K b u * L a v) using 1
        · congr! 4
        simp only [K, L, (hl a).factor, pinMass, ite_mul, mul_ite, mul_zero, one_mul, zero_mul]
        congr! 3
  have hm : CrossRatioBound (fun b a => ∑ σ, pinMass J h x b σ * F a σ) C := by
    simp_rw [← he]
    exact hd
  have ht := hm.reweight (fun b => (pinPart J h x b)⁻¹) (fun _ => 1)
    (fun b => inv_nonneg.mpr (pinPart_pos J h x b).le) (fun _ => zero_le_one)
  simpa only [pinnedLaw, div_eq_inv_mul, mul_assoc, Finset.mul_sum, mul_one] using ht

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pinned_logRatio_le (hx : x ∈ S) (hb : CrossRatioBound (blockWeight J h S T) C)
    (hC : 0 < C) {r : ι → V} (hr : ∀ i, r i ∈ T) (w : ι → E) (y : E) :
    |Signal.logRatio (pinnedLaw J h x true) (pinnedLaw J h x false)
      (Signal.linear w (Gibbs.spin r)) (Signal.linear w (Gibbs.spin r)) y| ≤ Real.log C := by
  let X := Signal.linear w (Gibbs.spin r)
  let F (a : Bool) (σ : V → Bool) := if a then Gaussian.kernel (X σ) y else 1
  have hl (a : Bool) : SpinLocal T (F a) := by
    intro σ τ he
    have hX : X σ = X τ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Gibbs.spin, he _ (hr i)]
    simp only [F, hX]
  have hn (a σ) : 0 ≤ F a σ := by
    cases a
    · exact zero_le_one
    · exact (Gaussian.kernel_pos _ _).le
  have ht := pinned_test_crossRatio hx hb F hl hn
  have hp (b a : Bool) : 0 < ∑ σ, pinnedLaw J h x b σ * F a σ := by
    cases a
    · simp [F, pinnedLaw_sum]
    · exact Mixture.density_pos _ X (pinnedLaw_nonneg J h x b) (pinnedLaw_sum J h x b) y
  have hlog := ht.abs_log hp hC true false true false
  simpa only [F, Bool.false_eq_true, ↓reduceIte, mul_one, pinnedLaw_sum, Real.log_one,
    add_zero, sub_zero, Signal.logRatio, Mixture.density, X] using hlog

end UniqueCFT.Erasure
end
