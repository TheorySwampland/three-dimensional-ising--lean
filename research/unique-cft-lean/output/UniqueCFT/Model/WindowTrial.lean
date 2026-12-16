module

public import UniqueCFT.Model.PhysicalPlane
public import UniqueCFT.Lattice.ContactTransfer.Represent
public import UniqueCFT.Lattice.ContactTransfer.PhysicalLimit

/-! Both variational comparisons on the Wightman vacuum space. The mesh
of the realization may be an extraction of the mesh used to construct
the magnetic plane. The plane law and the vacuum are fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Planar StripWindow ContactTransfer Filter Real
open Coupling (globalGerm)
open GNS.Spectrum
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a b N : ℕ → ℝ}
    {R : WightmanFamily 2}

namespace GNS

variable (h : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

/-- The strip and contact readings use exactly the same sequence of
lattice windows, with a common plane algebra on every open region. -/
theorem window_trials_of_limit (hb : IsSubsequentialScalingLimit ν p b μ) (D : Records μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, b n = (N n)⁻¹) :
    Trials (vacuum R) (magneticPlane h hR) N ∧
    WindowTrials (vacuum R) (magneticPlane h hR) N := by
  let e := (Wick.identification h hR).symm
  have he : e (Planar.vacuum globalGerm μ.toMeasure) = vacuum R := by
    rw [← Wick.identification_vacuum h hR]
    exact LinearIsometryEquiv.symm_apply_apply _ _
  have hm (U : Set ℂ) (hu : IsOpen U) : magneticPlane h hR U = represent e (D.net U) := by
    rw [magneticPlane_eq h hR D, Function.comp_apply, D.openNet_eq hu]
  exact ⟨(StripWindow.physical_trials (ν := ν) D hb hN ha).transport e he hm,
    (ContactTransfer.physical_trials (ν := ν) D hb hN ha).transport e he hm⟩

theorem window_trials (x : UniqueCFT.Transfer.Realization ν p b μ) (D : Records μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, b n = (N n)⁻¹) :
    Trials (vacuum R) (magneticPlane h hR) N ∧
    WindowTrials (vacuum R) (magneticPlane h hR) N :=
  window_trials_of_limit h hR x.limit D hN ha

/-- Coherent extraction of real comparison words for each subsequence
suffices for claims on the entire original mesh. -/
theorem full_window_trials (hN : Tendsto N atTop atTop)
    (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹) :
    Trials (vacuum R) (magneticPlane h hR) N ∧
    WindowTrials (vacuum R) (magneticPlane h hR) N :=
  window_trials_of_limit h hR h (canonical (ν := ν) h) hN ha

/-- Use the coordinate order of the reconstructed spacetime net. -/
theorem physical_window_trials (hb : IsSubsequentialScalingLimit ν p b μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, b n = (N n)⁻¹) :
    Trials (vacuum R) (physicalPlane h hR) N ∧
    WindowTrials (vacuum R) (physicalPlane h hR) N := by
  let D := canonical (ν := ν) h
  let e := Wick.orientedPlane h hR
  have he := Wick.orientedPlane_vacuum h hR
  have hm (U : Set ℂ) (hu : IsOpen U) : physicalPlane h hR U = represent e (D.net U) := by
    rw [physicalPlane_eq h hR D, Function.comp_apply, D.openNet_eq hu]
  exact ⟨(StripWindow.physical_trials (ν := ν) D hb hN ha).transport e he hm,
    (ContactTransfer.physical_trials (ν := ν) D hb hN ha).transport e he hm⟩

end GNS

variable {t : ℕ → ℝ} {α y z : ℝ}

theorem BalancedTangent.window_trials (h : BalancedTangent ν p α t μ y z)
    (hR : IsWightmanReconstruction μ R) {k : ℕ → ℕ} (hk : StrictMono k) :
    Trials (GNS.vacuum R) (GNS.magneticPlane h.field hR) (fun j => exp (t (k j))) ∧
    WindowTrials (GNS.vacuum R) (GNS.magneticPlane h.field hR) (fun j => exp (t (k j))) :=
  GNS.window_trials_of_limit h.field hR (h.extract hk).field (canonical (ν := ν) h.field)
    (tendsto_exp_atTop.comp (h.late.comp hk.tendsto_atTop))
    (Eventually.of_forall fun j => Real.exp_neg (t (k j)))

theorem BalancedTangent.full_window_trials (h : BalancedTangent ν p α t μ y z)
    (hR : IsWightmanReconstruction μ R) :
    Trials (GNS.vacuum R) (GNS.magneticPlane h.field hR) (fun j => exp (t j)) ∧
    WindowTrials (GNS.vacuum R) (GNS.magneticPlane h.field hR) (fun j => exp (t j)) :=
  GNS.full_window_trials h.field hR (tendsto_exp_atTop.comp h.late)
    (Eventually.of_forall fun j => Real.exp_neg (t j))

theorem BalancedTangent.physical_window_trials (h : BalancedTangent ν p α t μ y z)
    (hR : IsWightmanReconstruction μ R) :
    Trials (GNS.vacuum R) (GNS.physicalPlane h.field hR) (fun j => exp (t j)) ∧
    WindowTrials (GNS.vacuum R) (GNS.physicalPlane h.field hR) (fun j => exp (t j)) :=
  GNS.physical_window_trials h.field hR h.field (tendsto_exp_atTop.comp h.late)
    (Eventually.of_forall fun j => Real.exp_neg (t j))

theorem BalancedTangent.physical_window_trials_extract (h : BalancedTangent ν p α t μ y z)
    (hR : IsWightmanReconstruction μ R) {k : ℕ → ℕ} (hk : StrictMono k) :
    Trials (GNS.vacuum R) (GNS.physicalPlane h.field hR) (fun j => exp (t (k j))) ∧
    WindowTrials (GNS.vacuum R) (GNS.physicalPlane h.field hR) (fun j => exp (t (k j))) :=
  GNS.physical_window_trials h.field hR (h.extract hk).field
    (tendsto_exp_atTop.comp (h.late.comp hk.tendsto_atTop))
    (Eventually.of_forall fun j => Real.exp_neg (t (k j)))

end UniqueCFT
end
