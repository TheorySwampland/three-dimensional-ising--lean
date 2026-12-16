module

public import UniqueCFT.Conformal.Modular.Table.Recovery
import Mathlib.Tactic.Linarith

/-! One approximation index for all four corners. At every stage the
left pair is nested, and the right pair is obtained by adjoining the
same finite commuting probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Filter Entropy.PulseWord.Algebra
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {P Q X : VonNeumannAlgebra H}

/-- A simultaneous sequence of three factors and their two joins. -/
structure Exhaustion (Ω : H) (P Q X : VonNeumannAlgebra H) where
  p : ℕ → VonNeumannAlgebra H
  q : ℕ → VonNeumannAlgebra H
  x : ℕ → VonNeumannAlgebra H
  small : Matrices atTop p P
  probe : Matrices atTop x X
  large : ∀ n, Factor (q n)
  nested : ∀ n, p n ≤ q n
  subset : ∀ n, q n ≤ Q
  apart : Apart Q X
  upper : localSpace Q Ω ≤ innerLimit (fun n => localSpace (q n) Ω) atTop
  joined : localSpace (join Q X) Ω ≤
    innerLimit (fun n => localSpace (join (q n) (x n)) Ω) atTop
  lower : ∀ n, mutualInfo Ω (x n) P ≤ mutualInfo Ω (x n) (p n) + 1 / ((n : ℝ) + 1)

namespace Exhaustion

variable (e : Exhaustion Ω P Q X)

theorem separated (n : ℕ) : Apart (e.q n) (e.x n) := e.apart.mono (e.subset n) (e.probe.subset n)

def gain (n : ℕ) :=
  mutualInfo Ω (e.q n) (e.x n) - mutualInfo Ω (e.p n) (e.x n)

theorem gain_le (hΩ : ‖Ω‖ = 1) {C : ℝ} (hC : 0 ≤ C)
    (h : chargeAt Ω P Q X ≤ ENNReal.ofReal C) (n : ℕ) :
    e.gain n ≤ C + 1 / ((n : ℝ) + 1) := by
  have h₁ : mutualInfo Ω (e.x n) Q - mutualInfo Ω (e.x n) P ≤ C :=
    (ENNReal.ofReal_le_ofReal_iff hC).mp
      ((change_le (e.probe.factor n) (e.probe.subset n) Ω P Q).trans h)
  have h₂ := (e.probe.factor n).mutual_mono hΩ (e.subset n)
    (e.apart.symm.mono (e.probe.subset n) le_rfl)
  rw [gain, mutual_swap hΩ (e.separated n),
    mutual_swap hΩ ((e.separated n).mono (e.nested n) le_rfl)]
  linarith only [h₁, h₂, e.lower n]

theorem gain_eventually (hΩ : ‖Ω‖ = 1) {C : ℝ} (hC : 0 ≤ C)
    (h : chargeAt Ω P Q X ≤ ENNReal.ofReal C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, e.gain n ≤ C + ε := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε] with n hn
  exact (e.gain_le hΩ hC h n).trans (add_le_add le_rfl hn)

end Exhaustion

/-- Choosing the small matrices after the probe enforces the entropy
bound. The subsequent diagonal only changes the large matrices, and
therefore keeps this bound intact. -/
theorem exists_exhaustion [TopologicalSpace.SeparableSpace H]
    (v : Vacuum Ω) (hpq : P ≤ Q) (hap : Apart Q X) (hp : Interior Ω P)
    (hq : Approximable Q) (hx : Approximable X) (hc : Cyclic Q.commutant Ω) :
    Nonempty (Exhaustion Ω P Q X) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨p, hpm, hr, hl⟩ := lower_matrix v.unit hp.matrix hx (hap.mono hpq le_rfl)
  choose r he using hr
  choose q hqm hqsub using fun m => upper_matrix v hpq hq hc hp (r m)
  let S (i : Bool) := localSpace (if i then join Q X else Q) Ω
  let T (i : Bool) (m : ℕ) := localSpace (if i then join Q (x m) else Q) Ω
  let U (i : Bool) (m k : ℕ) := localSpace (if i then join (q m k) (x m) else q m k) Ω
  have ht (i : Bool) : S i ≤ innerLimit (T i) atTop := by
    cases i
    · exact fun _ h => innerLimit_of_eventually (Eventually.of_forall fun _ => h)
    · exact real_inner (hx.adjoin Q Ω)
  have hu (i : Bool) (m : ℕ) : T i m ≤ innerLimit (U i m) atTop := by
    cases i
    · exact real_inner ((hqm m).inner Ω)
    · exact real_inner ((hqm m).join_inner (constant_matrix (hx.factor m)) Ω)
  obtain ⟨k, hk⟩ := diagonal ht hu
  exact ⟨⟨p, fun m => q m (k m), x, hpm, hx, fun m => (hqm m).factor _,
    fun m => (he m).trans_le (hqsub m (k m)), fun m => (hqm m).subset _, hap,
    hk false, hk true, hl⟩⟩

end UniqueCFT.Modular.Table
end
