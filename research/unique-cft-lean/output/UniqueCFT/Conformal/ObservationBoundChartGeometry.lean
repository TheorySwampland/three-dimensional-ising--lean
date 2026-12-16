module

public import UniqueCFT.Conformal.ObservationBoundGrid
public import UniqueCFT.Observation.MaskSpaceJoint
public import UniqueCFT.Observation.MaskMirrorBound

/-! Local chart geometry at the five parameters used by the observation:
zero, the two recentered parameters, and the two signed linearizations.
The profiles are evaluated in physical coordinates, so the local chart
parameter is divided by the cell width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)

/-- The constraints used below are uniform over the whole dyadic grid. -/
structure ChartBounds : Prop where
  thin : 4 * G.M ≤ G.N
  small : s.h * s.L ≤ 1/8

abbrev CellIndex := ↥(grid G.N G.K)

def centerAt (c : G.CellIndex) : Point 2 := center (Tiling.width G.N c.val.1) c.val.2

def chartWidth (c : G.CellIndex) : ℝ := Tiling.width G.N c.val.1

def chartWindow (c : G.CellIndex) := cellWindow G.N G.M c

/-- The five parameters in physical coordinates. -/
def chartParameter (c : G.CellIndex) : Fin 5 → Point 2 :=
  let b := timeParameter s.h
  ![0, specialMap (G.centerAt c) b, specialMap (G.centerAt c) (-b), b, -b]

theorem chartWidth_pos (c : G.CellIndex) : 0 < G.chartWidth c :=
  width_pos G.N_pos _

theorem centerAt_le (c : G.CellIndex) : ‖G.centerAt c‖ ≤ s.L := by
  have hc := center_mem_cube G.N_pos c
  rw [← G.radius]
  have hh := Metric.mem_closedBall.mp (cube_subset_closedBall _ (by positivity) hc)
  rw [dist_zero_right] at hh
  exact hh

theorem chartParameter_exact (c : G.CellIndex) :
    G.chartWidth c • G.chartParameter c 1 = gridParameter G.N c (timeParameter s.h) ∧
    G.chartWidth c • G.chartParameter c 2 = gridParameter G.N c (-timeParameter s.h) :=
  ⟨rfl, rfl⟩

theorem chartParameter_signed (c : G.CellIndex) :
    G.chartWidth c • G.chartParameter c 3 = signedParameter G.N c (timeParameter s.h) ∧
    G.chartWidth c • G.chartParameter c 4 = signedParameter G.N c (-timeParameter s.h) :=
  ⟨rfl, rfl⟩

namespace ChartBounds

variable {G : AlignedGrid ν p μ Δ f s} (hg : G.ChartBounds)
include hg

theorem width_M_le (c : G.CellIndex) : 4 * (G.M * G.chartWidth c) ≤ s.L := by
  have hk := (mem_grid.mp c.property).1
  have hpow : layerRadius (c.val.1 - 1) ≤ s.L := by
    rw [← G.radius]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hn : 4 * s.M ≤ s.N := by
    rw [G.width, G.mesh]
    exact_mod_cast hg.thin
  rw [chartWidth, width_eq_scale G.mesh, ← G.width, ← mul_assoc, ← mul_div_assoc,
    div_le_iff₀ s.N_pos, mul_comm s.L]
  exact mul_le_mul hn hpow (by unfold layerRadius; positivity) s.N_pos.le

private theorem exact_sq (c : G.CellIndex) {b : Point 2} (hb : sqLength b = s.h ^ 2) :
    sqLength (specialMap (G.centerAt c) b) ≤ (2 * s.h) ^ 2 := by
  have hd : 1 / 2 ≤ specialDenom (G.centerAt c) b := by
    rw [specialDenom_comm]
    exact center_denom_lower G.mesh G.radius hg.small hb c
  rw [sqLength_specialMap (by linarith : 0 < specialDenom (G.centerAt c) b), hb]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hd).trans (by nlinarith [sq_nonneg s.h])

theorem chartParameter_sq (c : G.CellIndex) (j : Fin 5) :
    sqLength (G.chartParameter c j) ≤ (2 * s.h) ^ 2 := by
  have hb := timeParameter_sq s.h
  have hn : sqLength (-(timeParameter s.h)) = s.h ^ 2 := by
    rw [← hb, sqLength, sqLength, neg_dotProduct, dotProduct_neg, neg_neg]
  fin_cases j
  · change sqLength 0 ≤ _
    simp [sqLength, sq_nonneg]
  · exact hg.exact_sq c hb
  · exact hg.exact_sq c hn
  · change sqLength (timeParameter s.h) ≤ _
    rw [hb]
    nlinarith [sq_nonneg s.h]
  · change sqLength (-timeParameter s.h) ≤ _
    rw [hn]
    nlinarith [sq_nonneg s.h]

theorem regular (c : G.CellIndex) (j : Fin 5) {x : Point 2} (hx : x ∈ G.chartWindow c) :
    1/2 ≤ centeredDenom (G.centerAt c) (G.chartParameter c j) x ∧
      ‖centeredMap (G.centerAt c) (G.chartParameter c j) x‖ ≤ 3 * s.L := by
  let w := G.M * G.chartWidth c
  let b := G.chartParameter c j
  let v := x - G.centerAt c
  have hw : 0 ≤ w := mul_nonneg (by positivity) (G.chartWidth_pos c).le
  have hwidth : 4 * w ≤ s.L := hg.width_M_le c
  have hsq : sqLength v ≤ 3 * w ^ 2 := sqLength_le_three (fun i => hx i)
  have hl := hg.chartParameter_sq c j
  have hb : QuantumFieldTheory.radius b ≤ 2 * s.h := by
    have := s.hh
    apply le_of_sq_le_sq _ (by positivity)
    rw [radius_sq]
    exact hl
  have hpos : 0 ≤ QuantumFieldTheory.radius b := Real.sqrt_nonneg _
  have hsmall : QuantumFieldTheory.radius b * w ≤ 1/8 := by
    refine le_trans (mul_le_mul_of_nonneg_right hb hw) ?_
    linarith only [hg.small, mul_le_mul_of_nonneg_left hwidth s.hh.le]
  have hd := specialDenom_lower hpos hw hsmall (radius_sq b).symm hsq
  refine ⟨hd, (norm_add_le (G.centerAt c) (specialMap b v)).trans ?_⟩
  have hbound : ‖specialMap b v‖ ≤ 3 * w := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    refine (coord_sq_le _ i).trans ?_
    rw [sqLength_specialMap (by linarith : 0 < specialDenom b v)]
    exact (div_le_div₀ (by positivity) hsq (by norm_num) hd).trans (by nlinarith [sq_nonneg w])
  linarith only [G.centerAt_le c, hwidth, hw, hbound]

theorem covers (n : ℕ) (c : G.CellIndex) (j : Fin 5) {x : Point 2}
    (hx : x ∈ G.chartWindow c) :
    (G.sampler n).site (centeredMap (G.centerAt c) (G.chartParameter c j) x) ∈ G.sites n :=
  G.cover n _ (hg.regular c j hx).2

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
