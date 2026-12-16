module

public import UniqueCFT.Lattice.Report.Arc.Far.Remainder
public import UniqueCFT.Lattice.Report.Arc.EdgeLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rapidly invisible part of the first marked factor has no
effect on an annular estimate, even before pairing opposite offsets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial Resampling Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped TensorProduct Classical

variable {n m : ℕ} {f g : Site → ℝ}

theorem BandDecay.of_power (hn : 2 ≤ n) {C : ℝ}
    (hb : ∀ u : Site, (1+(latticeRadius u:ℝ))^(m+1) * |f u| ≤ C) :
    BandDecay n m f := by
  intro ε hε
  filter_upwards [scale_large hn (2^(m+1) * C / ε)] with j hj
  intro z hz _
  rw [real_norm] at hz
  have hp := scale_pos hn j
  have he : (n:ℝ)^j ≤ 2*(1+(latticeRadius z:ℝ)) := by linarith only [hz]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ((n:ℝ)^j)^(m+1) * |f z| := by rw [pow_succ,mul_right_comm]
    _ ≤ (2*(1+(latticeRadius z:ℝ)))^(m+1) * |f z| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le he _) (abs_nonneg _)
    _ ≤ 2^(m+1)*C := by rw [mul_pow,mul_assoc]; exact mul_le_mul_of_nonneg_left (hb z) (by positivity)
    _ ≤ ε*(n:ℝ)^j := (div_le_iff₀' hε).mp hj

theorem BandDecay.add (hf : BandDecay n m f) (hg : BandDecay n m g) :
    BandDecay n m (fun z => f z + g z) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε),hg _ (half_pos hε)] with j h₁ h₂
  intro z hz hz'
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact (add_le_add (h₁ z hz hz') (h₂ z hz hz')).trans_eq (add_halves _)

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] {b : Null.Base B} {w : Weight} {a : Y}
    {q : B ⊗[ℝ] Space Y} {L : Local B Y →ₗ[B] Mark B H}

theorem Far.finite_extended {V : Local B Y} (h : V ∈ extended b w a q) (d p : ℕ) :
    Far.FiniteOrder d p (fun k => project b w a q k V) := by
  intro l
  obtain ⟨C,hC,he⟩ := h l d p
  refine ⟨C,hC,fun k => ?_⟩
  have hp : 0 < (1+(k:ℝ))^d := by positivity
  apply (le_div_iff₀' hp).mp
  exact gauge_le _ _ (div_nonneg hC hp.le) fun z => (le_div_iff₀' hp).mpr (he k z)

theorem Far.invisible_left (hn : 2 ≤ n)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    {V : Local B Y} (h : V ∈ extended b w a q) (l : Mark B H →ₗ[ℝ] ℝ)
    (J : Local B Y) (m : ℕ) : BandDecay n m (sample L l V J) := by
  obtain ⟨d,p,he⟩ := remainder_left hL hz hq l (m+1)
  obtain ⟨_,_,hb⟩ := he J V (finite_extended h d p)
  exact BandDecay.of_power hn hb

theorem SpatialBound.congr (hn : 2 ≤ n)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    {J J' : Local B Y} {ℓ : Local B Y →ₗ[B] B} {φ ψ : Y → Y}
    (hj : J' - J ∈ extended b w a q) (h : SpatialBound n L J ℓ φ ψ) :
    SpatialBound n L J' ℓ φ ψ := by
  intro l Z he hs
  have hi := Far.invisible_left hn hL hz hq hj l Z
  have hy (m : ℕ) (hm : BandDecay n m (sample L l J Z)) :
      BandDecay n m (sample L l J' Z) := by
    change BandDecay n m (fun z => sample L l J' Z z)
    simpa only [sample,pairAt,map_sub,LinearMap.sub_apply,sub_add_cancel] using (hi m).add hm
  exact ⟨hy _ (h l Z he hs).1,fun h' => hy _ ((h l Z he hs).2 h')⟩

end UniqueCFT.Report.Arc
end
