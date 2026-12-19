module

public import StressTensor.IsingIII.EvenPair.Basic
public import UniqueCFT.Conformal.Domain.PlanarNet
public import UniqueCFT.Lattice.Planar.Curve
public import UniqueCFT.Lattice.Planar.Dual

/-! The plane net in the original magnetic Hilbert space. Commutation
with sufficiently small disks off a compact set gives membership in
every open enlargement, including disconnected ones. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Metric Set UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Entropy.Planar UniqueCFT.Entropy.PulseWord.Algebra
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (D : Records (Probe.law μ p))

/-- Transport the actual local records to the original magnetic units. -/
def planeNet (U : Set ℂ) : VonNeumannAlgebra (GNS.space R) :=
  represent (M.identification hμ).symm (D.net U)

theorem planeNet_mono : Monotone (planeNet M hμ D) :=
  (represent_mono (M.identification hμ).symm).comp D.isotone

variable {U V K : Set ℂ} {B : GNS.space R →L[ℂ] GNS.space R}

theorem planeNet_local (hd : Disjoint U V) :
    planeNet M hμ D U ≤ (planeNet M hμ D V).commutant :=
  represent_apart (M.identification hμ).symm ((D.local_of_limit (ν := ν) hμ).locality hd)

/-- Small disks at every point suffice, with no uniform radius. -/
theorem planeNet_generate {T : VonNeumannAlgebra (GNS.space R)}
    (h : ∀ q ∈ U, ∃ t : ℝ, 0 < t ∧ planeNet M hμ D (ball q t) ≤ T) :
    planeNet M hμ D U ≤ T := by
  apply (represent_le (M.identification hμ).symm).mpr
  apply D.net_le_of_curve (Coupling.locallyGenerated (ν := ν) hμ) Narrow.CurveCover.empty
  intro q hq
  obtain ⟨t, ht, hh⟩ := h q hq.1
  exact ⟨t, ht, (represent_le (M.identification hμ).symm).mp hh⟩

theorem planeNet_commutant
    (h : ∀ q ∈ U, ∃ t : ℝ, 0 < t ∧ B ∈ (planeNet M hμ D (ball q t)).commutant) :
    B ∈ (planeNet M hμ D U).commutant := by
  let S : Set ℂ → Operators (GNS.space R) := fun _ => {B}
  have ha : Apart (planeNet M hμ D U) (algebra S ∅) := by
    apply planeNet_generate
    intro q hq
    obtain ⟨t, ht, hb⟩ := h q hq
    refine ⟨t, ht, Apart.symm (algebra_le.mpr ?_)⟩
    intro x hx
    rw [show x = B from hx]
    exact hb
  exact ha.symm (mem_algebra (S := S) (A := ∅) (mem_singleton B))

/-- Exterior commutation localizes an operator in each open enlargement. -/
theorem planeNet_dual (hk : IsCompact K) (hu : IsOpen U) (hne : U.Nonempty) (hs : K ⊆ U)
    (hB : ∀ q ∉ K, ∃ t : ℝ, 0 < t ∧ B ∈ (planeNet M hμ D (ball q t)).commutant) :
    B ∈ planeNet M hμ D U := by
  obtain ⟨i, hi, hcore⟩ := Patch.covers_compact hu hne hs hk
  have he : (D.net Kᶜ).commutant ≤ D.net U := by
    have hd := D.dual (ν := ν) hμ i (A := K) (by rwa [hk.isClosed.closure_eq])
    rw [hk.isClosed.closure_eq] at hd
    exact hd.trans (D.system.stage_le (i := i) hi)
  have hb := planeNet_commutant M hμ D (U := Kᶜ) hB
  rw [planeNet, represent_commutant] at hb
  exact represent_mono (M.identification hμ).symm he hb

theorem planeNet_two_disks {z w : ℂ} {r s r' s' : ℝ} (hr : 0 < r')
    (hr' : r < r') (hs' : s < s')
    (hB : ∀ q ∉ closedBall z r ∪ closedBall w s,
      ∃ t : ℝ, 0 < t ∧ B ∈ (planeNet M hμ D (ball q t)).commutant) :
    B ∈ planeNet M hμ D (ball z r' ∪ ball w s') :=
  planeNet_dual M hμ D ((isCompact_closedBall z r).union (isCompact_closedBall w s))
    (isOpen_ball.union isOpen_ball) ⟨z, Or.inl (mem_ball_self hr)⟩
    (union_subset_union (closedBall_subset_ball hr') (closedBall_subset_ball hs')) hB

end StressTensor.IsingIII.EvenPair
end
