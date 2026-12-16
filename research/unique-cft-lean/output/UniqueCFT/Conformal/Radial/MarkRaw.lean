module

public import UniqueCFT.Conformal.Radial.MarkGrid
public import UniqueCFT.Conformal.Radial.CubicScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The unobserved two-mark kernel at level three on the actual
sphere. The unit-radius representatives give an exact formula once
their centers are separated by two, before the mesh limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open Coupling Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Rigidity.Profile (cell field field_eq_of_tendsto base_pos)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {u v : Space μ} {x : Points} {b : ℕ}

def raw (u v : Space μ) (z : Grid) : ℝ :=
  ⟪shiftLp hμ (latticePoint 1 (mark z 0)) u.val,
    shiftLp hμ (latticePoint 1 (mark z 1)) v.val⟫

def scaled (b : ℕ) (f : Grid → ℝ) : Rigidity.Profile.Data Label ℝ :=
  fun n z => ((b:ℝ)^n)^6 * f z

def value (u v : Space μ) (x : Points) : ℝ := ⟪u,v⟫ / (gap x)^6

theorem raw_eq (hu : Primary hμ hcf.1 3 u) (hv : Mode hcf.1 3 v)
    (he : Even hμ v) (hc : CubicInvariant hμ v) {z : Grid} (hz : 2 ≤ distance z) :
    raw hμ u v z = ⟪u,v⟫ / (distance z)^6 := by
  have hs : 1 ≤ distance z / 2 := by linarith
  have h := cubic_two hμ hcf hu hv le_rfl he hc one_pos one_pos
    (x := latticePoint 1 (mark z 0)) (y := latticePoint 1 (mark z 1)) hs hs
  simp only [place_apply,Real.log_one,neg_zero,move_zero,one_mul,Real.one_rpow] at h
  rw [raw,h]
  change (distance z)^((-2:ℝ)*3) * ⟪u,v⟫ = _
  rw [show (-2:ℝ)*3 = -((6:ℕ):ℝ) by norm_num,Real.rpow_neg (by linarith),
    Real.rpow_natCast,div_eq_inv_mul]

theorem raw_limit (hu : Primary hμ hcf.1 3 u) (hv : Mode hcf.1 3 v)
    (he : Even hμ v) (hc : CubicInvariant hμ v) (hb : 2 ≤ b)
    (hx : point x 1 ≠ point x 0) :
    Tendsto (fun n => scaled b (raw hμ u v) n (cell b n x)) atTop (𝓝 (value u v x)) := by
  have hd := pow_pos (gap_pos hx) 6
  have ht := (tendsto_const_nhds (x := ⟪u,v⟫)).div ((gap_limit hb x).pow 6) hd.ne'
  refine ht.congr' ?_
  filter_upwards [(distance_limit hb hx).eventually (eventually_ge_atTop 2)] with n hn
  have hp := pow_pos (base_pos hb) n
  have hg : 0 < distance (cell b n x) := by linarith only [hn]
  rw [Pi.div_apply,scaled,raw_eq hμ hcf hu hv he hc hn]
  field_simp

theorem raw_kernel (hu : Primary hμ hcf.1 3 u) (hv : Mode hcf.1 3 v)
    (he : Even hμ v) (hc : CubicInvariant hμ v) (hb : 2 ≤ b)
    (hx : point x 1 ≠ point x 0) :
    field b (scaled b (raw hμ u v)) [] x = value u v x :=
  field_eq_of_tendsto (raw_limit hμ hcf hu hv he hc hb hx)

end UniqueCFT.Radial.Mark
end
