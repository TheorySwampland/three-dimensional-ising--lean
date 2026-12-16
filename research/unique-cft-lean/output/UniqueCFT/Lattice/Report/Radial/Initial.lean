module

public import UniqueCFT.Lattice.Report.Radial.Map
public import IsingI.Compose
import NonzeroQFT.Magnetization
import Mathlib.Tactic.FieldSimp

/-! A reset at width s observes the same field in cells separated by
integer physical offsets. Thus its finite observation table is an
exact continuous reading of the normalized magnetization law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rawMagnetization_apply_eq_tsum)
open scoped Topology Classical

namespace Sensor

variable {A : Type} [Fintype A] (F : Sensor A)

def translatedArray (S : Finset Site) : Sensor (↥S → A) where
  read ω := Law.array fun i : ↥S =>
    F.read (ω.comp (SchwartzMap.compSubConstCLM ℝ (latticePoint 1 i.val)))
  continuous y := continuous_finsetProd _ fun i _ =>
    (F.continuous (y i)).comp (IsingI.continuous_comp_right _)

end Sensor

namespace Radial

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} {i : P.menu.I}

theorem lattice_move (hs : 0 < s) (z j : Site) :
    latticePoint (s:ℝ)⁻¹ (j + s • z) - latticePoint 1 z = latticePoint (s:ℝ)⁻¹ j := by
  funext d
  simp only [Pi.sub_apply,latticePoint,Pi.add_apply,Pi.smul_apply,Int.cast_add,one_mul]
  simp only [nsmul_eq_mul,
    Int.cast_mul,Int.cast_natCast]
  have := Nat.cast_pos (α := ℝ) |>.mpr hs
  field_simp
  ring

theorem move_field (ν : CriticalState) (p : NormalizationTest) (hs : 0 < s)
    (σ : SpinConfiguration) (z : Site) :
    normalizedMagnetization ν p (s:ℝ)⁻¹ (fun j => σ (j+s • z)) =
      (normalizedMagnetization ν p (s:ℝ)⁻¹ σ).comp
        (SchwartzMap.compSubConstCLM ℝ (latticePoint 1 z)) := by
  ext f
  let b := (s:ℝ)⁻¹
  let g := SchwartzMap.compSubConstCLM ℝ (latticePoint 1 z) f
  change (normalization ν p b)⁻¹ * rawMagnetization b (fun j => σ (j+s • z)) f =
    (normalization ν p b)⁻¹ * rawMagnetization b σ g
  have hb : 0 < b := by unfold b; positivity
  have ht (τ : SpinConfiguration) (u : RealTest) : rawMagnetization b τ u =
      ∑' j, b^3 * spinValue τ j * u (latticePoint b j) := rawMagnetization_apply_eq_tsum hb τ u
  rw [ht,ht]
  apply congrArg ((normalization ν p b)⁻¹ * ·)
  rw [← (Equiv.addRight (s • z)).tsum_eq (fun j => b^3 * spinValue σ j * g (latticePoint b j))]
  refine tsum_congr fun j => ?_
  change _ = b^3 * spinValue σ (j+s • z) * g (latticePoint b (j+s • z))
  unfold g b
  rw [SchwartzMap.compSubConstCLM_apply,lattice_move hs]
  rfl

theorem initial_kernel (hi : P.applicable s i) (σ : SpinConfiguration) (z : Site) :
    (((Allowed.initial hi).copies z).kernel σ) = (P.menu.rule i).sensor.read
      ((normalizedMagnetization ν p (s:ℝ)⁻¹ σ).comp
        (SchwartzMap.compSubConstCLM ℝ (latticePoint 1 z))) := by
  rw [← move_field ν p hi.1]
  exact (P.menu.rule i).sensor.rule_eq ν p hi.2.2.1.1 _

theorem initial_law (hi : P.applicable s i) (S : Finset Site) :
    (Instrument.array (fun j : ↥S => (Allowed.initial hi).copies j.val)).law ν.val =
      ((P.menu.rule i).sensor.translatedArray S).law (normalizedFieldLaw ν p (s:ℝ)⁻¹) := by
  apply Sensor.law_of_kernel _ _ _ _ (inv_pos.mpr (Nat.cast_pos.mpr hi.1))
  intro σ
  exact congrArg Law.array (funext fun j : ↥S => initial_kernel hi σ j.val)

def record (P : Protocol ν p) (i : P.menu.I) (μ : FieldLaw) (S : Finset Site)
    (x : Site → P.menu.A) :=
  Real.log ((((P.menu.rule i).sensor.translatedArray S).law μ).mass (S.restrict x))

theorem initial_record (hi : P.applicable s i) (S : Finset Site) (x : Site → P.menu.A) :
    (Allowed.initial hi).logRecord S x = record P i (normalizedFieldLaw ν p (s:ℝ)⁻¹) S x := by
  rw [record,← initial_law hi]
  apply congrArg Real.log
  apply integral_congr_ae
  exact .of_forall fun σ => (Finset.prod_coe_sort S
    (fun j => (((Allowed.initial hi).copies j).kernel σ).mass (x j))).symm

theorem continuous_record (P : Protocol ν p) (i : P.menu.I)
    (S : Finset Site) (x : Site → P.menu.A) :
    Continuous (fun μ => record P i μ S x) :=
  (Sensor.continuous_mass _ _).log fun _ => (Law.positive _ _).ne'

end Radial
end UniqueCFT.Report
end
