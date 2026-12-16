module

public import UniqueCFT.Model.Report.Projection.Fine
public import UniqueCFT.Model.Report.Projection.Functional
public import UniqueCFT.Lattice.Report.Projection.Terminal
public import UniqueCFT.Lattice.Report.Insertion.Power
public import UniqueCFT.Lattice.Report.Insertion.EvenLayer
public import UniqueCFT.Conformal.Radial.Weighted
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! The finite physical packet formula for a single layer. The
geometric cutoff is uniform over all fine origins in the block.
Every contribution below the cutoff is an insertion of the same
magnetic reading at the corresponding mesh point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Coupling Lift Null
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial (Ambient inside packetRadius localSpace LocalFunctional place place_fine)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical Topology

set_option synthInstance.maxHeartbeats 100000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n m : ℕ} {w : Radial.Weight} {a : P.menu.A} {D : Radial.Step P n w a}
    {u : Radial.Space P.menu.A} {Δ : ℝ} {K : Kernel P.menu.A} {mesh : ℕ → ℝ}
    {f : (Site → P.menu.A) → ℝ} {C R : ℝ}

theorem near_shift (m : ℕ) (j : Site) :
    Near (move j (box m)) (latticePoint 1 j) m := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  have he : latticePoint 1 (j+i) - latticePoint 1 j = latticePoint 1 i := by
    ext k
    simp [latticePoint]
  rw [dist_eq_norm,he,Annulus.physical_norm zero_lt_one,one_mul]
  exact (Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp hi)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem readField_local (μ : FieldLaw) (hL : Local K R) (hR : R < 1/2)
    (a : P.menu.A) (m : ℕ) (f : (Site → P.menu.A) → ℝ) :
    readField μ hL a (box m) f ∈ localSpace μ (inside (packetRadius m)) := by
  have hs (i : Site) (hi : i ∈ box m) :
      Metric.ball (latticePoint 1 i) R ⊆ inside (packetRadius m) := by
    intro x hx
    have hn : ‖latticePoint 1 i‖ ≤ (m:ℝ) := by
      rw [Annulus.physical_norm zero_lt_one,one_mul]
      exact Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp hi)
    have hb : ‖x‖ ≤ (m:ℝ)+1 := by
      rw [Metric.mem_ball,dist_eq_norm] at hx
      exact (norm_le_norm_sub_add x (latticePoint 1 i)).trans
        (by linarith only [hn,hx,hR])
    have hu : radius x ≤ 2 * ‖x‖ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      calc
        _ ≤ ∑ _i : Fin 3, ‖x‖^2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs,← Real.norm_eq_abs]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x j) _
        _ ≤ _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
          linarith only [sq_nonneg ‖x‖]
    change radius x < 10*((m:ℝ)+1)
    linarith only [hu,hb,Nat.cast_nonneg (α := ℝ) m]
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((reading_local hL a f hs).aestronglyMeasurable.congr (readField_ae μ hL a _ f).symm)

theorem readField_bound (μ : FieldLaw) (hL : Local K R) (a : P.menu.A) (m : ℕ)
    (hc : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    ‖readField μ hL a (box m) f‖ ≤ C := by
  have he : ∀ᵐ X ∂μ.toMeasure, ‖readField μ hL a (box m) f X‖ ≤ C := by
    filter_upwards [readField_ae μ hL a (box m) f] with X hX
    rw [Real.norm_eq_abs,hX]
    exact reading_bound K a _ hb X
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hc he

theorem packet_cutoff (hn : 1 < n) : ∀ᶠ k : ℕ in atTop,
    ∀ m < Nat.sqrt (n^(k+1)), (m:ℝ)/(n:ℝ)^k ≤ 1/2 := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hn).eventually_ge_atTop (4*n)]
    with k hk m hm
  have hu : (2*m)^2 ≤ (n^k)^2 := by
    calc
      _ = 4*m^2 := by ring
      _ ≤ 4*n^(k+1) := Nat.mul_le_mul_left _ (Nat.le_sqrt'.mp hm.le)
      _ = 4*n*n^k := by ring
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ hk
  have he : 2*m ≤ n^k := by simpa only [Nat.sqrt_eq'] using Nat.le_sqrt'.mpr hu
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  rw [div_le_div_iff₀ (pow_pos hp _) (by norm_num),one_mul,mul_comm]
  exact_mod_cast he

variable (h : Chain D u μ Δ K)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hL : Local K R)

theorem packet_term (hf : Reads (box m) f) (k : ℕ) (hk : (m:ℝ)/(n:ℝ)^k ≤ 1/2)
    (j : Site) :
    observe h.fixed w a (bracket w a (((D.reverse u)^[k+1]) (f ∘ shift j))) =
      value h.fixed w a (place hμ h.scale (latticePoint ((n^(k+1):ℕ):ℝ)⁻¹ j)
        ((n^(k+1):ℕ):ℝ)⁻¹ (readField μ hL a (box m) f)) := by
  have hh : Reads (move j (box m)) (f ∘ shift j) :=
    fun x y he => hf _ _ (fun _ hi => he _ (Finset.mem_image_of_mem _ hi))
  refine h.terminal hh (near_shift m j) (Nat.cast_nonneg _) k hk ?_
  refine (place_fine hμ h.scale D.positive (k+1) j _).trans ?_
  have hp := (shift_preserving hμ (latticePoint 1 j)).comp
    ((fine_preserving h.scale D.positive).iterate (k+1))
  filter_upwards [hp.quasiMeasurePreserving.ae_eq_comp
    (readField_ae μ hL a (box m) f)] with X hX
  rw [reading_shift]
  exact hX

theorem packet_layer (hu : u ∈ D.inputs) (ho : Odd n)
    (hf : Reads (box m) f) (he : ∀ y, f (P.menu.flip ∘ y) = f y)
    (hc : 0 ≤ C) (hb : ∀ y, |f y| ≤ C) (k : ℕ) (hk : (m:ℝ)/(n:ℝ)^k ≤ 1/2) :
    observe h.fixed w a ((D.evenFixedPart u ^ (k+1)) (bracket w a f)) =
      ∑ j : Response.Block.Index (n^(k+1)),
        value h.fixed w a (place hμ h.scale (latticePoint ((n^(k+1):ℕ):ℝ)⁻¹ j.val)
          ((n^(k+1):ℕ):ℝ)⁻¹ (readField μ hL a (box m) f)) := by
  rw [h.transfer.even_power hu ho (hf.cube_decay hc hb w) w.cube_decay he,map_sum]
  exact Finset.sum_congr rfl fun j _ => packet_term h hμ hL hf k hk j.val

end UniqueCFT.Report.Projection
end
