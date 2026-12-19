module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Box.Basic
public import UniqueCFT.Conformal.Radial.LineGeometry

/-! # Total point measurements after time reflection and damping -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered vector total_open)
open StressTensor.IsingIII.RadialSpin.Intrinsic (box_time box_nonempty isOpen_box box_strictMono)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n : ℕ}

/-- Reflect a negative-time exterior configuration and remove the
unit interval used to damp the point at the origin. -/
def reflectShift (n : ℕ) : Config 2 n ≃ₜ Config 2 n :=
  Homeomorph.piCongrRight fun _ : Fin n =>
    Wick.timeMirror.motion.trans (Homeomorph.subRight (Radial.axis 0))

theorem reflectShift_apply (Y : Config 2 n) (k : Fin n) :
    reflectShift n Y k = Wick.timeMirror.motion (Y k) - Radial.axis 0 := rfl

theorem reflectShift_time (Y : Config 2 n) (k : Fin n) :
    reflectShift n Y k 0 = -(Y k 0) - 1 := by
  simp [reflectShift_apply, Wick.timeMirror_apply,
    QFTInfra.OsterwalderSchraderAxiom.timeReflection, Radial.axis]

theorem ordered_reflectShift {Y : Config 2 n} (hy : StrictMono fun k => -(Y k 0))
    (ht : ∀ k, 2 < -(Y k 0)) : Ordered (reflectShift n Y) := by
  constructor
  · intro i
    rw [reflectShift_time, sub_pos]
    exact lt_trans one_lt_two (ht i)
  intro i j hij
  simp only [reflectShift_time, sub_lt_sub_iff_right]
  exact hy hij

variable (h : IsMagneticCFTLimit ν z μ R Δ)

/-- Totality of the exact point words used in radial detection,
including the degree-zero word. -/
theorem exterior_total :
    Wick.Total (fun u : Σ n, RadialSpin.Intrinsic.box n =>
      vector h (reflectShift u.1 u.2.val)) := by
  let A (n : ℕ) := reflectShift n '' RadialSpin.Intrinsic.box n
  have ht := total_open h A (fun n => (reflectShift n).isOpenMap _ (isOpen_box n))
    (fun n => (box_nonempty n).image _) (by
      rintro n _ ⟨Y, hY, rfl⟩
      exact ordered_reflectShift (box_strictMono hY) (box_time hY))
  apply Dense.mono _ ht
  apply Submodule.span_mono
  rintro _ ⟨⟨n, X, Y, hY, hX⟩, rfl⟩
  subst X
  exact ⟨⟨n, Y, hY⟩, rfl⟩

abbrev Points (R : WightmanFamily 2) := Fin 3 → Fin 3 → GNS.space R

def Detects (S T : Points R) (c : ℂ) : Prop :=
  ∀ i j : Fin 3, ∀ n : ℕ, ∀ Y ∈ RadialSpin.Intrinsic.box n,
    ⟪vector h (fun k => Wick.timeMirror.motion (Y k) - Radial.axis 0), S i j⟫_ℂ =
      c * ⟪vector h (fun k => Wick.timeMirror.motion (Y k) - Radial.axis 0), T i j⟫_ℂ

variable {h} {S T : Points R} {c : ℂ}

theorem Detects.eq (hd : Detects h S T c) (i j : Fin 3) : S i j = c • T i j := by
  let x := S i j - c • T i j
  suffices hx : ∀ y : GNS.space R, ⟪y, x⟫_ℂ = 0 from
    sub_eq_zero.mp (inner_self_eq_zero.mp (hx x))
  refine (exterior_total h).induction (P := fun y => ⟪y, x⟫_ℂ = 0)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
    (inner_zero_left _) (fun _ _ hu hv => by rw [inner_add_left, hu, hv, zero_add])
    (fun _ _ hu => by rw [inner_smul_left, hu, mul_zero])
  rintro ⟨n, Y, hY⟩
  dsimp only [x]
  rw [inner_sub_right, inner_smul_right, sub_eq_zero]
  exact hd i j n Y hY

theorem detects_iff :
    Detects h S T c ↔ ∀ i j, S i j = c • T i j := by
  refine ⟨Detects.eq, ?_⟩
  intro e i j n Y _
  rw [e, inner_smul_right]

/-- Unique detection necessarily detects a nonzero reference component. -/
theorem detects_nonzero (hd : ∃! c, Detects h S T c) : ∃ i j, T i j ≠ 0 := by
  by_contra! hz
  obtain ⟨c, hc, hu⟩ := hd
  have he (a : ℂ) : Detects h S T a := by
    apply detects_iff.mpr
    intro i j
    rw [hc.eq, hz, smul_zero, smul_zero]
  exact zero_ne_one ((hu 0 (he 0)).trans (hu 1 (he 1)).symm)

end StressTensor.IsingIII.FieldIdentity
