module

public import UniqueCFT.Lattice.Transfer.TwoEnds
public import UniqueCFT.Lattice.Transfer.TileWindow
public import UniqueCFT.Lattice.Report.Collar.Annulus
import Mathlib.Tactic.Positivity

/-!
# Realizing the two oriented sensors on the magnetic coupling
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Kosaki QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sharp Narrow.Germ
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {P : Measure Ω} {Z : Ω → Ξ}
    {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {σ : ℕ → Ω → SpinConfiguration}
    {A H : ℕ → Finset Site} {o : ℕ → Site} {r R : ℕ → ℕ} {z : Position} {x y ε : ℝ}

def Sensor.symm (s : Sensor ν σ P Z A H ε) : Sensor ν σ P Z H A ε where
  κ := s.κ
  K := s.K
  S := s.S
  X := s.X
  localSignal := s.localSignal
  measurable := s.measurable
  converges := s.converges
  reports := s.reports.mono fun _ h => ⟨h.2.1, h.1, h.2.2.symm⟩

theorem exists_sensor (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (hw : TileWindows ν p a σ P (MeasurableSpace.comap Z mΞ) Set.univ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hx : 0 ≤ x) (hy : x < y)
    (hr : Tendsto (fun n => a n * (r n : ℝ)) atTop (𝓝 x))
    (hR : Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 y))
    (hi : ∀ᶠ n in atTop, ∀ i ∈ A n, latticeRadius (i - o n) ≤ r n)
    (he : ∀ᶠ n in atTop, ∀ j ∈ H n, R n ≤ latticeRadius (j - o n))
    (hε : 0 < ε) : Nonempty (Sensor ν σ P Z A H ε) := by
  obtain ⟨M, h, hh, U, hM, hq, hs⟩ :=
    Report.Collar.exists_annulus_gap ν hμ.1 ho hx hy hr hR hε
  choose F hf ht using fun k : ↥U => hw h hh hq k.val (Set.subset_univ _)
  let J n := A n ∪ H n ∪ sensed U (a n) h
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hℓ : Tendsto (fun n => a n * ((R n : ℝ) / M)) atTop (𝓝 (y / M)) := by
    simp_rw [← mul_div_assoc]
    exact hR.div_const _
  refine ⟨⟨↥U, J, (fun n => tileSignal ν U (hμ.1.1 n) hh ((R n : ℝ) / M)),
    limitSignal K (y / M) (fun _ => h ^ 3) F,
    (fun n => (reads_tileSignal ν U (hμ.1.1 n) hh _).mono Finset.subset_union_right),
    ?_, tile_signal_tendsto hμ hK hh (div_pos (hx.trans_lt hy) hm) hℓ ht, ?_⟩⟩
  · let _ := MeasurableSpace.comap Z mΞ
    exact measurable_limitSignal _ _ _ hf
  filter_upwards [hs, hi, he] with n hn h₁ h₂
  have hu : A n ⊆ J n := Finset.subset_union_left.trans Finset.subset_union_left
  have hv : H n ⊆ J n := Finset.subset_union_right.trans Finset.subset_union_left
  exact ⟨hu, hv, hn.2 _ _ _ h₁ h₂ hu hv Finset.subset_union_right⟩

end UniqueCFT.Transfer
end
