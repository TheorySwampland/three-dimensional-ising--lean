module

public import UniqueCFT.Lattice.Fusion.Tolerance
public import UniqueCFT.Lattice.Fusion.GhostLimit
public import UniqueCFT.Lattice.SignedPivot.Leg

/-! The two finite-volume endpoint legs, with uniform control of their
distance from the corresponding one-sided infinite-volume readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D (NormalizationTest RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit hiding RealTest
open IsingI.BoxHit (density density_pos)
open Mixing Filter
open scoped Topology

variable {ν : CriticalState} {n m D N L : ℕ} {C K η δ τ : ℝ} {f g : RealTest}

def twoProbe (ν : CriticalState) (p : NormalizationTest) (hf : WindowTest 2 3 f)
    (hg : WindowTest (1/2) 1 g) (n m L : ℕ) :=
  ghost (Grid.graph (box L)) (boxDose ν p n f L) (boxDose ν p m g L)
    (boxDose_nonneg ν p hf n L) (boxDose_nonneg ν p hg m L)

def innerBox (ν : CriticalState) (p : NormalizationTest) (hf : WindowTest 2 3 f)
    (hg : WindowTest (1/2) 1 g) (n m L : ℕ) (z : Site) :=
  Real.sqrt (density ν n) * (twoProbe ν p hf hg n m L).corr Finset.univ
    (.inr false) (.inl (atSite L z)) / spinCorrelation ν z

def outerBox (ν : CriticalState) (p : NormalizationTest) (hf : WindowTest 2 3 f)
    (hg : WindowTest (1/2) 1 g) (n m L : ℕ) (z : Site) :=
  (twoProbe ν p hf hg n m L).corr Finset.univ (.inl (atSite L z)) (.inr true) /
    Real.sqrt (density ν m)

def middleBox (ν : CriticalState) (p : NormalizationTest) (hf : WindowTest 2 3 f)
    (hg : WindowTest (1/2) 1 g) (n m L : ℕ) (z w : Site) :=
  (twoProbe ν p hf hg n m L).corr Finset.univ (.inl (atSite L z)) (.inl (atSite L w)) /
    spinCorrelation ν w

/-- Pointwise comparisons at all sampled sites, valid at a common volume cutoff. -/
structure EndControl (S : Fin N → Finset Site) (A B U : Site → ℝ) (v K τ : ℝ)
    (L : ℕ) : Prop where
  site : ∀ i z, z ∈ S i → z ∈ box L
  left : ∀ i z, z ∈ S i → 0 ≤ A z ∧ A z ≤ K
  right : ∀ i z, z ∈ S i → 0 ≤ B z ∧ B z ≤ K
  split : Separated S A B U v K τ

theorem LegBounds.ends (l : LegBounds ν n m D N C η) (p : NormalizationTest)
    (hf : WindowTest 2 3 f) (hg : WindowTest (1/2) 1 g) (h : Tolerance C K η δ τ)
    (hN : 0 < N)
    (hs : ∀ L, ∑ x, boxDose ν p n f L x ≤ C / Real.sqrt (density ν n))
    (ht : ∀ L, ∑ y, boxDose ν p m g L y ≤ C / Real.sqrt (density ν m))
    (ho : ∀ i : Fin N, ∀ z ∈ evenShell (shellRadius n D i),
      |sinhLeg ν p m g z / Real.sqrt (density ν m) - sinhLeg ν p m g 0 /
        Real.sqrt (density ν m)| ≤ C * η) :
    ∀ᶠ L : ℕ in atTop, EndControl (shellFamily n D N) (innerBox ν p hf hg n m L)
      (outerBox ν p hf hg n m L) (innerReading ν p n f) (outerReading ν p m g) K τ L := by
  let S := shellFamily n D N
  let A (r) := innerBox ν p hf hg n m r
  let B (r) := outerBox ν p hf hg n m r
  let U := innerReading ν p n f
  let v := outerReading ν p m g
  have he : η ≤ 1 := h.small.trans (by norm_num)
  have hx : ∀ᶠ L : ℕ in atTop, ∀ i : Fin N, ∀ z ∈ S i,
      z ∈ box L ∧ (0 ≤ A L z ∧ A L z ≤ K) ∧ (0 ≤ B L z ∧ B L z ≤ K) ∧
      |U z| ≤ K ∧ |v| ≤ K ∧ |A L z - U z| ≤ τ ∧ |B L z - v| ≤ τ := by
    apply eventually_all.mpr
    intro i
    apply (eventually_all_finset _).mpr
    intro z hz
    have ha := ((tendsto_ghost_inner ν p hf l.inner_pos z).const_mul
      (Real.sqrt (density ν n))).div_const (spinCorrelation ν z)
    have hb := (tendsto_ghost_outer ν p hg l.outer_pos z).div_const (Real.sqrt (density ν m))
    filter_upwards [eventually_atSite z, Metric.tendsto_nhds.mp ha η h.positive,
      Metric.tendsto_nhds.mp hb η h.positive] with L hzL hu hv
    rw [Real.dist_eq] at hu hv
    exact ⟨hzL, h.ends (l.left p hf hg h.size he (hs L) (ht L) i z hz hzL)
      (l.right p hf hg h.size he (hs L) (ht L) i z hz hzL) hu.le hv.le (ho i z hz)⟩
  filter_upwards [hx] with L hL
  have i : Fin N := ⟨0, hN⟩
  obtain ⟨z, hz⟩ := l.nonempty i
  exact ⟨fun i z hz => (hL i z hz).1, fun i z hz => (hL i z hz).2.1,
    fun i z hz => (hL i z hz).2.2.1, fun i z hz => (hL i z hz).2.2.2.2.2.1,
    fun i z hz => (hL i z hz).2.2.2.2.2.2, fun i z hz => (hL i z hz).2.2.2.1,
    (hL i z hz).2.2.2.2.1⟩

end UniqueCFT.Fusion

end
