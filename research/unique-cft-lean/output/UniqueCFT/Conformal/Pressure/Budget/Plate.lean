module

public import UniqueCFT.Conformal.Pressure.Budget.Frame
public import UniqueCFT.Geometry.Pulse.Short.Inside
public import UniqueCFT.Geometry.Pulse.Short.Flatten
import Mathlib.Tactic.FieldSimp

/-! A single flat plate at physical width ρ works for every permitted
height and shear. Its price is paid after the change of frame. The
bounded-background comparison is applied only in the original frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra
open UniqueCFT.Modular.Inclusion MeasureTheory Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {a L ρ s x C : ℝ} {i : Rails a L}

structure Plate (G : Ground H) (ρ C : ℝ) where
  radius : ℝ
  positive : 0 < radius
  d : FlatBudget G (Icc (-radius) radius)
  price : d.rate ≤ C / ρ^2

namespace Plate

variable (q : Plate G ρ C) (p : Platform i 128 ρ s x)

def compares : Prop :=
  ∀ f, Direction f → HasCompactSupport f → (∀ y, f y ≠ 0 → |y| ≤ q.radius) →
    (∀ y, f y ≤ q.d.height) → p.F '' (i.lower ∪ tails a L) ⊆ region (p.h+f) →
    q.d.Covers (p.F '' (i.lower ∪ tails a L)) p.h f

def interval {x : ℝ} := {y : ℝ | |y-x| < min q.radius (Short.width 128 * ρ)}

theorem interval_open : IsOpen (q.interval (x := x)) :=
  isOpen_lt (continuous_id.sub continuous_const).abs continuous_const

theorem interval_mem (hρ : 0 < ρ) : x ∈ q.interval (x := x) := by
  change |x-x| < _
  rw [sub_self,abs_zero]
  exact lt_min q.positive (mul_pos (Short.width_pos (by norm_num)) hρ)

theorem small (K : Kinematics G) (v : Vacuum G.vacuum) (h : MixedCut G)
    (ht : Pulse.CompactTests G.net (p.F '' (i.lower ∪ tails a L)))
    (hc : q.compares p) {f : Profile} (hf : Direction f) (hh : HasCompactSupport f)
    (hi : ∀ y, f y ≠ 0 → |y| ≤ q.radius)
    (hm : ∀ y, f y ≤ q.d.height)
    (he : p.F '' (i.lower ∪ tails a L) ⊆ region (p.h + f)) :
    stepCost G.vacuum (oppositeCut G.net) (G.net.alg (p.F '' (i.lower ∪ tails a L))) p.h f ≤
      ENNReal.ofReal (q.d.rate * ∫ y, f y) := by
  have hs : ∀ y, f y ≠ 0 → y ∈ Icc (-q.radius) q.radius :=
    fun y hy => abs_le.mp (hi y hy)
  obtain ⟨ha,m,hv,⟨e⟩⟩ := hc f hf hh hi hm he
  have ht' : (spatialGain G.vacuum).test (conjugate m q.d.test) := by
    simpa only [hv] using spatial_test_conjugate m q.d.spatial
  have hb := e.bound v ht (oppositeCut_mono _ (le_add_of_nonneg_right hf.nonneg))
    ha (conjugate_mono m (oppositeCut_mono _ hf.nonneg)) ((q.d.cut_apart hs hm).conjugate m) ht'
  rw [chargeAt_fixed m v.unit hv] at hb
  exact hb.trans (q.d.bound K v h hf hh hs hm)

end Plate
end UniqueCFT.Entropy.Pressure.Budget
end
