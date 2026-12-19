module

public import UniqueCFT.Lattice.Transfer.LocalProxy
public import UniqueCFT.Lattice.Transfer.Family
public import UniqueCFT.Lattice.Transfer.DiskLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import IsingI.Auxiliary

/-! A local magnetic report with all its signal sites strictly inside
the Gibbs separating shell. The signal and the shell must remain
distinct when two reports serve a joint test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Sensor

open MeasureTheory Filter Metric UniqueCFT UniqueCFT.Entropy
open UniqueCFT.Transfer UniqueCFT.Entropy.Transfer UniqueCFT.Mixing
open UniqueCFT.Coupling (localField localField_le law limit_law)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology RealInnerProductSpace

open UniqueCFT.Sharp

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- A report retains the full joint spin pattern on A and reads a finite
set of interior sites I. Its limit uses only the indicated bulk region. -/
structure InteriorReport (Z : Realization ν p a μ) (V : Set Position)
    (A : ℕ → Finset Site) (o : ℕ → Site) (R : ℕ → ℕ) (δ : ℝ) where
  κ : Type
  [finite : Fintype κ]
  I : ℕ → Finset Site
  S : ℕ → SpinConfiguration → EuclideanSpace ℝ κ
  X : Coupling.Space → EuclideanSpace ℝ κ
  capture : ∀ n, A n ⊆ I n
  read : ∀ n, Reads (I n) (S n)
  measurable : Measurable[(localField V).comap Prod.fst] X
  converges : ∀ᵐ ω ∂law μ, Tendsto (fun n => S n (Z.spin n ω)) atTop (𝓝 (X ω))
  reports : ∀ᶠ n in atTop, (∀ i ∈ I n, latticeRadius (i - o n) < R n) ∧
    ReportGap ν (I n ∪ Transfer.shell (o n) (R n)) (A n) (Transfer.shell (o n) (R n)) (S n) δ

attribute [instance] InteriorReport.finite

theorem exists_report (Z : Realization ν p a μ) {V : Set Position}
    {A : ℕ → Finset Site} {o : ℕ → Site} {r R : ℕ → ℕ} {z : Position} {x y δ : ℝ}
    (hv : ∀ w, x < dist w z → dist w z < y → w ∈ V)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hx : 0 ≤ x) (hy : x < y)
    (hr : Tendsto (fun n => a n * (r n : ℝ)) atTop (𝓝 x))
    (hR : Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 y))
    (hi : ∀ᶠ n in atTop, ∀ i ∈ A n, latticeRadius (i - o n) ≤ r n)
    (hδ : 0 < δ) : Nonempty (InteriorReport Z V A o R δ) := by
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ Z.limit
  obtain ⟨M, h, hh, U, hM, hq, hint, hs⟩ :=
    Report.Collar.exists_interior_gap ν Z.limit.1 ho hx hy hr hR hδ
  choose F hf ht using fun k : ↥U => Z.windows V h hh hq k.val
    ((hint k).trans (fun w h => hv w h.1 h.2))
  let I n := A n ∪ sensed U (a n) h
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hℓ : Tendsto (fun n => a n * ((R n : ℝ) / M)) atTop (𝓝 (y / M)) := by
    simp_rw [← mul_div_assoc]
    exact hR.div_const _
  refine ⟨⟨↥U, I, (fun n => tileSignal ν U (Z.limit.1.1 n) hh ((R n : ℝ) / M)),
    limitSignal K (y / M) (fun _ => h ^ 3) F, fun _ => Finset.subset_union_left,
    (fun n => (reads_tileSignal ν U (Z.limit.1.1 n) hh _).mono Finset.subset_union_right),
    ?_, tile_signal_tendsto Z.limit hK hh (div_pos (hx.trans_lt hy) hm) hℓ ht, ?_⟩⟩
  · let _ : MeasurableSpace Coupling.Space := (localField V).comap Prod.fst
    exact measurable_limitSignal _ _ _ hf
  filter_upwards [hs, hi, hr.eventually_lt hR hy] with n hn h₁ h₂
  have hlt : r n < R n :=
    Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ (Z.limit.1.1 n)).mp h₂)
  refine ⟨fun i hi => ?_, hn.2 _ _ _ h₁ (fun _ hj => (mem_shell.mp hj).ge)
    (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right
    (Finset.subset_union_right.trans Finset.subset_union_left)⟩
  rcases Finset.mem_union.mp hi with ha | hb
  · exact (h₁ i ha).trans_lt hlt
  · exact (hn.1 i hb).2

end StressTensor.IsingIII.EvenPair.Sensor
end
